/-
  Oda4D/Unmarked.lean
  Formalization of Proposition `unmarked` (Appendix B of `Oda_4D_Simplified.tex`):
  At any matched vertex `σ : F.ConeIdx` incident to no marked triangle (`NoMarkedTriAt P Q σ`),
  either `Split P Q z` holds or a local unimodular 4D box placement `UnmarkedBoxAt P Q z σ` exists.

  Covers all cases of Appendix B with zero `sorry`s and zero custom axioms:
  1. Equivalence of `NoMarkedTriAt` with "no 2-face through `σ` is a unit triangle on `P` or `Q`"
     via `smallcorner_int_bound` (`k = 2`) and smoothness.
  2. Automatic width-2 dichotomy (`width_two_parallel_or_narrow`): width 2 yields either parallel
     opposite facets or `NarrowSumTwo` (codim ≥ 2).
  3. Unit cube `[0, 1]^4` (`unitCube4`) when all 16 corners lie in `P` and `Q`.
  4. Appendix B.2 (missing corner `1 ∉ P` with all proper corners in `P`): either all four
     incident widths are ≥ 3 (`P = 3 Δ_4` → `TwoPlanes4D` → `two_planes_split_4d`), or one
     incident height has width ≤ 2 (`two_planes_split_4d`, `hNarrow1`, or
     `missing_middle_corner_splits` from `Oda4D.MiddleCone`).
  5. Appendix B.1 (missing corner on a 3-face `F_3`):
     - `2 Δ_3` tetrahedral facet: `b ≤ -2` (`two_planes_split_4d`), `b ∈ {-1, 0}` (`hNarrow1`),
       `b ≥ 1, H_x = 1` (first-layer/base split), `b ≥ 1, H_x ≥ 2` (`tetLen2` box via
       `one_step_common_receiver`).
     - Triangular prism: `p ≤ 0` (`two_planes_split_4d`), `b*p = 1 ∧ c = -1` (`hNarrow1`),
       `H_t = 1` (lifted end-triangle full-strip split, allowing degenerate lifted triangles),
       `H_t ≥ 2` (uncapped pure turning + capped receiver transfer/interpolation +
       `prismShearW` / `prismShearS` boxes).
-/
import Oda4D.Defs
import Oda4D.Combinatorics
import Oda4D.Geometry
import Oda4D.Criteria
import Oda4D.BoxTemplates
import Oda4D.LinkFan4D
import Oda4D.MiddleCone

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  mem_convexHull_range_iff_exists_weights)

/-! ### 1. Public Predicates (`NoMarkedTriAt`, `UnmarkedBoxAt`) and Core Equivalences -/

/-- A matched cone `σ` is incident to no marked triangle on `P` or `Q`: for every pair of
    distinct cone directions `j1 ≠ j2`, the 2D unit-square corner `v + e_{j1} + e_{j2}` belongs
    to BOTH `P` and `Q`. -/
def NoMarkedTriAt {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (σ : F.ConeIdx) : Prop :=
  ∀ (j1 j2 : Fin 4), j1 ≠ j2 →
    InP P (P.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2) ∧
    InP Q (Q.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2)

lemma NoMarkedTriAt.symm {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {σ : F.ConeIdx}
    (h : NoMarkedTriAt P Q σ) : NoMarkedTriAt Q P σ := fun j1 j2 hne =>
  ⟨(h j1 j2 hne).2, (h j1 j2 hne).1⟩

/-- A local unimodular 4D box placement exists at maximal cone `σ` for `(P, Q, z)`.
    Definitionally identical to `HasConeBox` in `Oda4D/Tetrahedron.lean`. -/
def UnmarkedBoxAt {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) (σ : F.ConeIdx) : Prop :=
  ∃ (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4),
    (∀ S : Finset (Fin 4), InP P (chartPt P σ (fun j => T.pCorner S (π.symm j)))) ∧
    (∀ S : Finset (Fin 4), InP Q (chartPt Q σ (fun j => T.qCorner S (π.symm j)))) ∧
    (∀ k : Fin 4, T.cost k ≤ D (P.add Q) (F.coneRays σ (π k)) z)

lemma UnmarkedBoxAt.symm {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (h : UnmarkedBoxAt Q P z σ) : UnmarkedBoxAt P Q z σ := by
  obtain ⟨T, π, hQ, hP, hcost⟩ := h
  refine ⟨T.swap, π, hP, hQ, fun k => ?_⟩
  have hcomm : D (Q.add P) (F.coneRays σ (π k)) z = D (P.add Q) (F.coneRays σ (π k)) z := by
    simp only [D, SmoothPolytopeD.add]; ring
  simpa [hcomm] using hcost k

/-- The 2-face of `L` at cone `σ` spanned by two distinct directions `j1 ≠ j2`. -/
def TwoFaceAt {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j1 j2 : Fin 4) :
    Set (Fin 4 → ℝ) :=
  {x ∈ L.toSet | ∀ l : Fin 4, l ≠ j1 → l ≠ j2 → DR L (F.coneRays σ l) x = 0}

/-- A 2-face of `L` at `σ` spanned by `j1 ≠ j2` is a unit triangle (`Δ_2`) iff every point of
    that 2-face satisfies `s_{j1} + s_{j2} ≤ 1`. -/
def IsUnitTriAt {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j1 j2 : Fin 4) : Prop :=
  ∀ x ∈ TwoFaceAt L σ j1 j2, DR L (F.coneRays σ j1) x + DR L (F.coneRays σ j2) x ≤ 1

/-! ### 2. Private Algebraic, Chart, and Smooth-Face Helpers -/

section PrivateHelpers

private lemma D_add_comm' {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (z : Fin d → ℤ) : D (Q.add P) r z = D (P.add Q) r z := by
  simp only [D, SmoothPolytopeD.add]; ring

private lemma inP_add_comm' {d : ℕ} {F : SmoothFanD d} {P Q : SmoothPolytopeD F} {z : Fin d → ℤ}
    (hz : InP (P.add Q) z) : InP (Q.add P) z := fun r => by
  rw [D_add_comm']; exact hz r

private lemma D_add_pt' {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (p q : Fin d → ℤ) :
    D (P.add Q) r (p + q) = D P r p + D Q r q := by
  simp only [D, SmoothPolytopeD.add, intPairing_add_right]; ring

private lemma intPairing_neg_left_u {d : ℕ} (u x : Fin d → ℤ) :
    intPairing (-u) x = -intPairing u x := by
  simp [intPairing, Finset.sum_neg_distrib]

/-- If an integer vector pairs to `0` with all `d` inward edge steps at `σ`, it is `0`. -/
private lemma eq_zero_of_intPairing_edgeStep {d : ℕ} {F : SmoothFanD d} (σ : F.ConeIdx)
    (v : Fin d → ℤ) (hv : ∀ j : Fin d, intPairing v (F.edgeStep σ j) = 0) : v = 0 := by
  let Emat : Matrix (Fin d) (Fin d) ℤ := Matrix.of (fun j k => F.edgeStep σ j k)
  have hE : |Emat.det| = 1 := F.edgeBasis_unimod σ
  have hmul := unimodInv_mul hE
  ext k
  have hrow : ∀ m : Fin d, ∑ j : Fin d, unimodInv Emat k j * Emat j m = if k = m then 1 else 0 := by
    intro m
    have hm := congrFun (congrFun hmul k) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have h0 : ∑ j : Fin d, unimodInv Emat k j * intPairing v (F.edgeStep σ j) = 0 := by simp [hv]
  have h1 : ∑ j : Fin d, unimodInv Emat k j * intPairing v (F.edgeStep σ j) = v k := by
    simp only [intPairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ m : Fin d, ∑ j : Fin d, unimodInv Emat k j * (v m * F.edgeStep σ j m)
        = ∑ m : Fin d, (∑ j : Fin d, unimodInv Emat k j * Emat j m) * v m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by simp only [Emat, Matrix.of_apply]; ring
      _ = ∑ m : Fin d, (if k = m then (1 : ℤ) else 0) * v m :=
          Finset.sum_congr rfl fun m _ => by rw [hrow m]
      _ = v k := by simp
  simp only [Pi.zero_apply]; linarith

/-- Two rays whose pairings with all `d` edge steps at `σ` agree are equal as vectors. -/
private lemma eq_of_intPairing_edgeStep {d : ℕ} {F : SmoothFanD d} (σ : F.ConeIdx)
    {u v : Fin d → ℤ} (h : ∀ j : Fin d, intPairing u (F.edgeStep σ j) = intPairing v (F.edgeStep σ j)) :
    u = v := by
  have hsub : u - v = 0 := eq_zero_of_intPairing_edgeStep σ (u - v) fun j => by
    have hdiff : intPairing (u - v) (F.edgeStep σ j)
        = intPairing u (F.edgeStep σ j) - intPairing v (F.edgeStep σ j) := by
      simp [intPairing, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff, h j, sub_self]
  exact sub_eq_zero.mp hsub

/-- `chartPt` on a 2-element subset `{j1, j2}` equals `L.vertex σ + e_{j1} + e_{j2}`. -/
private lemma chartPt_pair_eq {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {j1 j2 : Fin 4} (hne : j1 ≠ j2) :
    chartPt L σ (fun j => if j ∈ ({j1, j2} : Finset (Fin 4)) then 1 else 0) =
      L.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2 := by
  unfold chartPt
  have hsum : ∑ j : Fin 4, (if j ∈ ({j1, j2} : Finset (Fin 4)) then (1 : ℤ) else 0) • F.edgeStep σ j
      = F.edgeStep σ j1 + F.edgeStep σ j2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin 4)))]
    · rw [Finset.sum_pair hne]; simp
    · intro j _ hj; simp [hj]
  rw [hsum, add_assoc]

/-- Returning edge step from `F.adj σ j` along `oppIdx F σ j` is `-F.edgeStep σ j`. -/
private lemma edgeStep_adj_oppIdx {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (σ : F.ConeIdx) (j : Fin d) :
    F.edgeStep (F.adj σ j) (oppIdx F σ j) = -F.edgeStep σ j := by
  have hback : L.vertex σ = chartPt L (F.adj σ j)
      (fun k => if k = oppIdx F σ j then L.edgeLength σ j else 0) := by
    have hc := chartPt_coords L (F.adj σ j) (L.vertex σ)
    have hfun : (fun k => D L (F.coneRays (F.adj σ j) k) (L.vertex σ))
        = (fun k => if k = oppIdx F σ j then L.edgeLength σ j else 0) := by
      ext k
      rcases adj_coneRays_eq_opp_or_shared F σ j k with rfl | ⟨l, _, hkl⟩
      · simp only [ite_true]; exact D_oppRay_eq_edgeLength L σ j
      · have hne : k ≠ oppIdx F σ j := fun h =>
          oppRay_ne_coneRays F σ j l (by rw [← hkl, h]; rfl)
        simp [hne, hkl, D_tight]
    rw [← hfun]; exact hc.symm
  have h1 : L.vertex σ = L.vertex (F.adj σ j) + L.edgeLength σ j • F.edgeStep (F.adj σ j) (oppIdx F σ j) := by
    simpa [chartPt] using hback
  have h2 : L.vertex (F.adj σ j) = L.vertex σ + L.edgeLength σ j • F.edgeStep σ j :=
    L.vertex_adj_eq σ j
  have hlen : 1 ≤ L.edgeLength σ j := L.edgeLength_pos σ j
  ext k
  have hk1 := congrFun h1 k
  have hk2 := congrFun h2 k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hk1 hk2 ⊢
  nlinarith

/-- Convex combination of two `chartPtR` points in the same cone chart. -/
private lemma chartPtR_convex {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F} {σ : F.ConeIdx}
    {c₁ c₂ : Fin d → ℝ} {a b : ℝ}
    (h₁ : chartPtR L σ c₁ ∈ L.toSet) (h₂ : chartPtR L σ c₂ ∈ L.toSet)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    chartPtR L σ (fun j => a * c₁ j + b * c₂ j) ∈ L.toSet := by
  have hcomb : chartPtR L σ (fun j => a * c₁ j + b * c₂ j)
      = a • chartPtR L σ c₁ + b • chartPtR L σ c₂ := by
    unfold chartPtR; ext k
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hv : toReal (L.vertex σ) k = a * toReal (L.vertex σ) k + b * toReal (L.vertex σ) k := by
      rw [← add_mul, hab, one_mul]
    have hsum : ∑ j : Fin d, (a * c₁ j + b * c₂ j) * toReal (F.edgeStep σ j) k
        = a * (∑ j : Fin d, c₁ j * toReal (F.edgeStep σ j) k)
          + b * (∑ j : Fin d, c₂ j * toReal (F.edgeStep σ j) k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; linarith
  rw [hcomb]; exact L.convex_toSet h₁ h₂ ha hb hab

/-- Missing 2D unit-square corner at `σ` (`j1 ≠ j2`) is equivalent to the 2-face being a unit
    triangle (`IsUnitTriAt`), and also yields `edgeLength = 1` along both `j1, j2` and exact
    opposite-facet slack `1 - s_{j1} - s_{j2}` on the 2-face! -/
lemma missing_square_iff_unit_triangle {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ : F.ConeIdx) {j1 j2 : Fin 4} (hne : j1 ≠ j2) :
    (¬ InP L (L.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2)) ↔ IsUnitTriAt L σ j1 j2 := by
  constructor
  · intro hmiss
    let lift2 : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun y =>
      chartPtR L σ (fun l => if l = j1 then y 0 else if l = j2 then y 1 else 0)
    let proj2 : (Fin 4 → ℝ) → (Fin 2 → ℝ) := fun x =>
      ![DR L (F.coneRays σ j1) x, DR L (F.coneRays σ j2) x]
    let R : Set (Fin 2 → ℝ) := {y | lift2 y ∈ L.toSet}
    have hDR_lift : ∀ (y : Fin 2 → ℝ) (l : Fin 4),
        DR L (F.coneRays σ l) (lift2 y) = if l = j1 then y 0 else if l = j2 then y 1 else 0 :=
      fun y l => DR_chartPtR_coneRay L σ _ l
    have htwo_comp : IsCompact (TwoFaceAt L σ j1 j2) := by
      refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
      have heq : TwoFaceAt L σ j1 j2 = L.toSet ∩
          ⋂ l : Fin 4, ⋂ (_ : l ≠ j1), ⋂ (_ : l ≠ j2), {x | DR L (F.coneRays σ l) x = 0} := by
        ext x; simp [TwoFaceAt]
      rw [heq]
      exact L.isCompact_toSet.isClosed.inter <| isClosed_iInter fun l =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq (continuous_DR L (F.coneRays σ l)) continuous_const
    have hR_img : R = proj2 '' TwoFaceAt L σ j1 j2 := by
      ext y; constructor
      · intro hy
        refine ⟨lift2 y, ⟨hy, fun l hl1 hl2 => by rw [hDR_lift]; simp [hl1, hl2]⟩, ?_⟩
        ext i; fin_cases i
        · simp [proj2, hDR_lift]
        · simp [proj2, hDR_lift, hne.symm]
      · rintro ⟨x, ⟨hxL, hx0⟩, rfl⟩
        show lift2 (proj2 x) ∈ L.toSet
        have heq : lift2 (proj2 x) = x := by
          rw [← chartPtR_coords L σ x]
          dsimp only [lift2, proj2]; congr 1; ext l
          by_cases h1 : l = j1
          · subst h1; simp
          · by_cases h2 : l = j2
            · subst h2; simp [h1]
            · simp [h1, h2, hx0 l h1 h2]
        rwa [heq]
    have hR_closed : IsClosed R := by
      rw [hR_img]
      have hcont : Continuous proj2 := continuous_pi fun i => by
        fin_cases i
        · exact continuous_DR L (F.coneRays σ j1)
        · exact continuous_DR L (F.coneRays σ j2)
      exact (htwo_comp.image hcont).isClosed
    have hR_conv : Convex ℝ R := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      show lift2 (a • y₁ + b • y₂) ∈ L.toSet
      have hconv := chartPtR_convex hy₁ hy₂ ha hb hab
      convert hconv using 1
      dsimp only [lift2]; congr 1; ext l
      split_ifs <;> simp
    have hR_facets : ∀ i : Fin 2, (fun k => if k = i then (0 : ℝ) else 1) ∈ R := by
      intro i
      fin_cases i
      · show lift2 (fun k => if k = 0 then (0 : ℝ) else 1) ∈ L.toSet
        have heq : lift2 (fun k => if k = 0 then (0 : ℝ) else 1) = toReal (L.vertex σ + F.edgeStep σ j2) := by
          rw [← chartPtR_coords L σ (toReal (L.vertex σ + F.edgeStep σ j2))]
          dsimp only [lift2]; congr 1; ext l
          rw [DR_toReal, D_add, D_tight, zero_sub]
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
          by_cases h1 : l = j1
          · subst h1; simp [hne]
          · by_cases h2 : l = j2
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [heq]; exact L.first_step_mem σ j2
      · show lift2 (fun k => if k = 1 then (0 : ℝ) else 1) ∈ L.toSet
        have heq : lift2 (fun k => if k = 1 then (0 : ℝ) else 1) = toReal (L.vertex σ + F.edgeStep σ j1) := by
          rw [← chartPtR_coords L σ (toReal (L.vertex σ + F.edgeStep σ j1))]
          dsimp only [lift2]; congr 1; ext l
          rw [DR_toReal, D_add, D_tight, zero_sub]
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
          by_cases h1 : l = j1
          · subst h1; simp
          · by_cases h2 : l = j2
            · subst h2; simp [h1]
            · simp [h1, h2]
        rw [heq]; exact L.first_step_mem σ j1
    have hR_miss : (fun _ : Fin 2 => (1 : ℝ)) ∉ R := by
      intro hmem
      have heq : lift2 (fun _ : Fin 2 => (1 : ℝ)) = toReal (L.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2) := by
        rw [← chartPt_pair_eq L σ hne, toReal_chartPt]
        dsimp only [lift2]; congr 1; ext l
        by_cases h1 : l = j1
        · subst h1; simp
        · by_cases h2 : l = j2
          · subst h2; simp [h1]
          · simp [h1, h2]
      change lift2 (fun _ : Fin 2 => (1 : ℝ)) ∈ L.toSet at hmem
      rw [heq, ← inP_iff] at hmem
      exact hmiss hmem
    obtain ⟨i0, hbd⟩ := smallcorner_int_bound (k := 2) (le_refl 2) hR_conv hR_closed hR_facets hR_miss
    -- Identify `ja` (the coordinate `i0`) and `jb` (the other coordinate).
    let ja : Fin 4 := if i0 = 0 then j1 else j2
    let jb : Fin 4 := if i0 = 0 then j2 else j1
    have hab_ne : ja ≠ jb := by fin_cases i0 <;> simp [ja, jb, hne, hne.symm]
    have hbd_pt : ∀ p : Fin 4 → ℤ, InP L p → (∀ l, l ≠ ja → l ≠ jb → D L (F.coneRays σ l) p = 0) →
        D L (F.coneRays σ ja) p + (if 0 < D L (F.coneRays σ jb) p then (1 : ℤ) else 0) ≤ 1 := by
      intro p hpL hp0
      let v : Fin 2 → ℤ := ![D L (F.coneRays σ j1) p, D L (F.coneRays σ j2) p]
      have hv_R : toReal v ∈ R := by
        show lift2 (toReal v) ∈ L.toSet
        have heq : lift2 (toReal v) = toReal p := by
          rw [← chartPtR_coords L σ (toReal p)]
          dsimp only [lift2, toReal, v]; congr 1; ext l
          rw [DR_toReal]
          by_cases h1 : l = j1
          · subst h1; simp
          · by_cases h2 : l = j2
            · subst h2; simp [h1]
            · have hla : l ≠ ja := by fin_cases i0 <;> simp [ja, h1, h2]
              have hlb : l ≠ jb := by fin_cases i0 <;> simp [jb, h1, h2]
              simp [h1, h2, hp0 l hla hlb]
        rw [heq]; exact inP_iff.mp hpL
      have hv_nn : ∀ k : Fin 2, 0 ≤ v k := fun k => by fin_cases k <;> exact hpL _
      have hb := hbd v hv_nn hv_R
      have hcard : ((Finset.univ.filter fun k : Fin 2 => k ≠ i0 ∧ 0 < v k).card : ℤ)
          = if 0 < D L (F.coneRays σ jb) p then 1 else 0 := by
        fin_cases i0
        · have hfilt : (Finset.univ.filter fun k : Fin 2 => k ≠ 0 ∧ 0 < v k)
              = if 0 < v 1 then {1} else ∅ := by
            ext k; fin_cases k <;> split_ifs <;> simp_all
          change ((Finset.univ.filter fun k : Fin 2 => k ≠ 0 ∧ 0 < v k).card : ℤ)
            = if 0 < D L (F.coneRays σ j2) p then 1 else 0
          have hv1 : v 1 = D L (F.coneRays σ j2) p := rfl
          rw [hfilt, hv1]; split_ifs <;> simp
        · have hfilt : (Finset.univ.filter fun k : Fin 2 => k ≠ 1 ∧ 0 < v k)
              = if 0 < v 0 then {0} else ∅ := by
            ext k; fin_cases k <;> split_ifs <;> simp_all
          change ((Finset.univ.filter fun k : Fin 2 => k ≠ 1 ∧ 0 < v k).card : ℤ)
            = if 0 < D L (F.coneRays σ j1) p then 1 else 0
          have hv0 : v 0 = D L (F.coneRays σ j1) p := rfl
          rw [hfilt, hv0]; split_ifs <;> simp
      have hvi0 : v i0 = D L (F.coneRays σ ja) p := by fin_cases i0 <;> simp [ja, v]
      omega
    -- `L.edgeLength σ ja = 1`.
    have hlen_a : L.edgeLength σ ja = 1 := by
      have h1 := L.edgeLength_pos σ ja
      have hle := hbd_pt (L.vertex (F.adj σ ja)) (InP.vert L _) fun l hla _ => by
        obtain ⟨m, hm⟩ := F.adj_shares σ ja l hla
        rw [← hm, D_tight]
      have hDa : D L (F.coneRays σ ja) (L.vertex (F.adj σ ja)) = L.edgeLength σ ja := rfl
      omega
    -- At `τ = F.adj σ ja`, releasing `jb` drops `s_{ja}` to `0`, giving `E(oppRay, e_{jb}) = 1`.
    set τ := F.adj σ ja
    obtain ⟨mb, hmb⟩ := F.adj_shares σ ja jb hab_ne.symm
    let wb : Fin 4 → ℤ := L.vertex τ + F.edgeStep τ mb
    have hwb_inP : InP L wb := InP.step L τ mb
    have hwb_other : ∀ l : Fin 4, l ≠ ja → l ≠ jb → D L (F.coneRays σ l) wb = 0 := by
      intro l hla hlb
      obtain ⟨ml, hml⟩ := F.adj_shares σ ja l hla
      have hm_ne : ml ≠ mb := fun e => hlb (F.coneRays_injective σ (hml.symm.trans (e ▸ hmb)))
      dsimp only [wb]; rw [← hml, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; simp [hm_ne]
    have hwb_jb : D L (F.coneRays σ jb) wb = 1 := by
      dsimp only [wb]; rw [← hmb, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; simp
    have hwb_ja : D L (F.coneRays σ ja) wb = 0 := by
      have hle := hbd_pt wb hwb_inP hwb_other
      have hnn := hwb_inP (F.coneRays σ ja)
      rw [hwb_jb] at hle; omega
    have hwb_opp : D L (oppRay F σ ja) wb = 0 := by
      dsimp only [wb, oppRay]
      rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      have hne_m : oppIdx F σ ja ≠ mb := fun e =>
        oppRay_ne_coneRays F σ ja jb (by rw [← hmb, ← e]; rfl)
      simp [hne_m]
    have hE_opp_jb : E F (oppRay F σ ja) (F.edgeStep σ jb) = 1 := by
      have heq := D_oppRay_eq L σ ja wb
      rw [hwb_opp, hlen_a, hwb_ja] at heq
      have hsum : ∑ l ∈ Finset.univ.erase ja,
          (-E F (oppRay F σ ja) (F.edgeStep σ l)) * D L (F.coneRays σ l) wb
          = -E F (oppRay F σ ja) (F.edgeStep σ jb) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ jb⟩),
          hwb_jb, mul_one]
        have hrest : ∑ l ∈ (Finset.univ.erase ja).erase jb,
            (-E F (oppRay F σ ja) (F.edgeStep σ l)) * D L (F.coneRays σ l) wb = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hlb := (Finset.mem_erase.mp hl).1
            have hla := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            rw [hwb_other l hla hlb, mul_zero]
        linarith
      rw [hsum] at heq; omega
    -- Now on `TwoFaceAt L σ j1 j2`, `0 ≤ DR L (oppRay F σ ja) x = 1 - s_{ja} - s_{jb}`!
    intro x ⟨hxL, hx0⟩
    have hopp_nn : 0 ≤ DR L (oppRay F σ ja) x := mem_toSet_iff_DR.mp hxL _
    rw [DR_oppRay_eq L σ ja x, hlen_a] at hopp_nn
    have hsum : ∑ l ∈ Finset.univ.erase ja,
        (-(E F (oppRay F σ ja) (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x
        = -DR L (F.coneRays σ jb) x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ jb⟩),
        hE_opp_jb]
      have hrest : ∑ l ∈ (Finset.univ.erase ja).erase jb,
          (-(E F (oppRay F σ ja) (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have hlb := (Finset.mem_erase.mp hl).1
          have hla := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hl1 : l ≠ j1 := by fin_cases i0 <;> simp [ja, jb] at hla hlb <;> assumption
          have hl2 : l ≠ j2 := by fin_cases i0 <;> simp [ja, jb] at hla hlb <;> assumption
          rw [hx0 l hl1 hl2, mul_zero]
      push_cast; linarith
    rw [hsum] at hopp_nn
    fin_cases i0 <;> simp [ja, jb] at hopp_nn <;> linarith
  · intro htri hmem
    have hpt : toReal (L.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2) ∈ TwoFaceAt L σ j1 j2 := by
      refine ⟨inP_iff.mp hmem, fun l hl1 hl2 => ?_⟩
      rw [← chartPt_pair_eq L σ hne, DR_toReal, D_chartPt_coneRay]
      simp [hl1, hl2]
    have hle := htri _ hpt
    rw [← chartPt_pair_eq L σ hne, DR_toReal, DR_toReal, D_chartPt_coneRay, D_chartPt_coneRay] at hle
    simp at hle
    norm_num at hle

/-- Equivalence between `NoMarkedTriAt P Q σ` and "no 2-face through `σ` is a unit triangle on
    either `P` or `Q`". -/
theorem noMarkedTriAt_iff_no_unit_triangle {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {σ : F.ConeIdx} :
    NoMarkedTriAt P Q σ ↔ ∀ (j1 j2 : Fin 4), j1 ≠ j2 → ¬ IsUnitTriAt P σ j1 j2 ∧ ¬ IsUnitTriAt Q σ j1 j2 := by
  constructor
  · intro h j1 j2 hne
    exact ⟨fun ht => (missing_square_iff_unit_triangle P σ hne).mpr ht (h j1 j2 hne).1,
      fun ht => (missing_square_iff_unit_triangle Q σ hne).mpr ht (h j1 j2 hne).2⟩
  · intro h j1 j2 hne
    constructor
    · by_contra hm; exact (h j1 j2 hne).1 ((missing_square_iff_unit_triangle P σ hne).mp hm)
    · by_contra hm; exact (h j1 j2 hne).2 ((missing_square_iff_unit_triangle Q σ hne).mp hm)

/-- Exact structural consequences of a unit-triangle 2-face `IsUnitTriAt L σ j1 j2`:
    both edge lengths are `1`, `oppRay F σ j1 = oppRay F σ j2`, and that ray pairs to `1` with
    both `F.edgeStep σ j1` and `F.edgeStep σ j2`. -/
private lemma unit_triangle_data {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ : F.ConeIdx) {j1 j2 : Fin 4} (hne : j1 ≠ j2) (htri : IsUnitTriAt L σ j1 j2) :
    L.edgeLength σ j1 = 1 ∧ L.edgeLength σ j2 = 1 ∧
    oppRay F σ j1 = oppRay F σ j2 ∧
    E F (oppRay F σ j1) (F.edgeStep σ j2) = 1 := by
  have hlen1 : L.edgeLength σ j1 = 1 := by
    have h1 := L.edgeLength_pos σ j1
    have hv : toReal (L.vertex (F.adj σ j1)) ∈ TwoFaceAt L σ j1 j2 := by
      refine ⟨L.vertex_mem _, fun l hl1 _ => ?_⟩
      obtain ⟨m, hm⟩ := F.adj_shares σ j1 l hl1
      rw [← hm, DR_tight]
    have hle := htri _ hv
    rw [DR_toReal, DR_toReal] at hle
    have hd1 : D L (F.coneRays σ j1) (L.vertex (F.adj σ j1)) = L.edgeLength σ j1 := rfl
    have hd2 : D L (F.coneRays σ j2) (L.vertex (F.adj σ j1)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ j1 j2 hne.symm
      rw [← hm, D_tight]
    rw [hd1, hd2, Int.cast_zero, add_zero] at hle
    have hle_i : L.edgeLength σ j1 ≤ 1 := by exact_mod_cast hle
    omega
  have hlen2 : L.edgeLength σ j2 = 1 := by
    have h1 := L.edgeLength_pos σ j2
    have hv : toReal (L.vertex (F.adj σ j2)) ∈ TwoFaceAt L σ j1 j2 := by
      refine ⟨L.vertex_mem _, fun l _ hl2 => ?_⟩
      obtain ⟨m, hm⟩ := F.adj_shares σ j2 l hl2
      rw [← hm, DR_tight]
    have hle := htri _ hv
    rw [DR_toReal, DR_toReal] at hle
    have hd2 : D L (F.coneRays σ j2) (L.vertex (F.adj σ j2)) = L.edgeLength σ j2 := rfl
    have hd1 : D L (F.coneRays σ j1) (L.vertex (F.adj σ j2)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ j2 j1 hne
      rw [← hm, D_tight]
    rw [hd1, hd2, Int.cast_zero, zero_add] at hle
    have hle_i : L.edgeLength σ j2 ≤ 1 := by exact_mod_cast hle
    omega
  -- At `τ1 = F.adj σ j1`, releasing `j2` stays in `TwoFaceAt`, forcing `s_{j1} = 0` and hence
  -- `E F (oppRay F σ j1) (F.edgeStep σ j2) = 1`.
  set τ1 := F.adj σ j1
  obtain ⟨m2, hm2⟩ := F.adj_shares σ j1 j2 hne.symm
  let w2 := L.vertex τ1 + F.edgeStep τ1 m2
  have hw2_mem : toReal w2 ∈ TwoFaceAt L σ j1 j2 := by
    refine ⟨L.first_step_mem τ1 m2, fun l hl1 hl2 => ?_⟩
    obtain ⟨ml, hml⟩ := F.adj_shares σ j1 l hl1
    have hne_m : ml ≠ m2 := fun e => hl2 (F.coneRays_injective σ (hml.symm.trans (e ▸ hm2)))
    dsimp only [w2]; rw [DR_toReal, ← hml, D_add, D_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp [hne_m]
  have hw2_j2 : D L (F.coneRays σ j2) w2 = 1 := by
    dsimp only [w2]; rw [← hm2, D_add, D_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp
  have hw2_j1 : D L (F.coneRays σ j1) w2 = 0 := by
    have hle := htri _ hw2_mem
    rw [DR_toReal, DR_toReal, hw2_j2] at hle
    have hle_r : (D L (F.coneRays σ j1) w2 : ℝ) ≤ ((0 : ℤ) : ℝ) := by push_cast at hle ⊢; linarith
    have hle_i : D L (F.coneRays σ j1) w2 ≤ 0 := by exact_mod_cast hle_r
    have hnn : 0 ≤ D L (F.coneRays σ j1) w2 := InP.step L τ1 m2 (F.coneRays σ j1)
    omega
  have hw2_opp : D L (oppRay F σ j1) w2 = 0 := by
    dsimp only [w2, oppRay]
    rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
    have hne_m : oppIdx F σ j1 ≠ m2 := fun e =>
      oppRay_ne_coneRays F σ j1 j2 (by rw [← hm2, ← e]; rfl)
    simp [hne_m]
  have hE : E F (oppRay F σ j1) (F.edgeStep σ j2) = 1 := by
    have heq := D_oppRay_eq L σ j1 w2
    rw [hw2_opp, hlen1, hw2_j1] at heq
    have hsum : ∑ l ∈ Finset.univ.erase j1,
        (-E F (oppRay F σ j1) (F.edgeStep σ l)) * D L (F.coneRays σ l) w2
        = -E F (oppRay F σ j1) (F.edgeStep σ j2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩),
        hw2_j2, mul_one]
      have hrest : ∑ l ∈ (Finset.univ.erase j1).erase j2,
          (-E F (oppRay F σ j1) (F.edgeStep σ l)) * D L (F.coneRays σ l) w2 = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have hl2 := (Finset.mem_erase.mp hl).1
          have hl1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have h0 := hw2_mem.2 l hl1 hl2
          rw [DR_toReal] at h0
          have h0i : D L (F.coneRays σ l) w2 = 0 := by exact_mod_cast h0
          rw [h0i, mul_zero]
      linarith
    rw [hsum] at heq; omega
  have hopp_eq : oppRay F σ j1 = oppRay F σ j2 := by
    refine eq_oppRay_of_tight_adj (L := L) (σ := σ) (j := j2) ?_ ?_
    · rw [D_oppRay_eq_edgeLength, hlen1]; omega
    · rw [L.vertex_adj_eq σ j2, hlen2, one_smul, D_add, D_oppRay_eq_edgeLength, hlen1, hE]; ring
  exact ⟨hlen1, hlen2, hopp_eq, hE⟩

/-- **Width-2 dichotomy:** If facet `r0` has maximum vertex height exactly `2` on `L`, then
    EITHER `r0` has a parallel opposite facet `r1` (`F.ray r1 = -F.ray r0`, `L.h r0 + L.h r1 = 2`),
    OR `L` satisfies the narrow-sum-2 condition (`∃ M, 3 ≤ M.card ∧ ∀ x, ∑ r ∈ M, D L r x = 2`). -/
theorem width_two_parallel_or_narrow {F : SmoothFanD 4} (L : SmoothPolytopeD F) (r0 : F.RayIdx)
    (hle2 : ∀ τ : F.ConeIdx, D L r0 (L.vertex τ) ≤ 2)
    (heq2 : ∃ τ : F.ConeIdx, D L r0 (L.vertex τ) = 2) :
    (∃ r1 : F.RayIdx, F.ray r1 = -F.ray r0 ∧ L.h r0 + L.h r1 = 2) ∨
    (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D L r x = 2) := by
  obtain ⟨σ_top, htop⟩ := heq2
  have hE_01 : ∀ l : Fin 4, E F r0 (F.edgeStep σ_top l) = 0 ∨ E F r0 (F.edgeStep σ_top l) = 1 := by
    intro l
    have hadj_eq : D L r0 (L.vertex (F.adj σ_top l))
        = 2 - L.edgeLength σ_top l * E F r0 (F.edgeStep σ_top l) := by
      rw [L.vertex_adj_eq σ_top l, D_add, E_smul, htop]
    have hadj_le := hle2 (F.adj σ_top l)
    have hadj_nn := InP.vert L (F.adj σ_top l) r0
    have hlen := L.edgeLength_pos σ_top l
    have hE_nn : 0 ≤ E F r0 (F.edgeStep σ_top l) := by nlinarith
    rcases hadj_nn.eq_or_lt with h0 | hpos
    · right
      have hopp := eq_oppRay_of_tight_adj (by omega : 0 < D L r0 (L.vertex σ_top)) h0.symm
      rw [hopp]; exact E_oppRay_edgeStep F σ_top l
    · have hE_le1 : E F r0 (F.edgeStep σ_top l) ≤ 1 := by nlinarith
      omega
  let J : Finset (Fin 4) := Finset.univ.filter fun l => E F r0 (F.edgeStep σ_top l) = 1
  have hsum_eq : ∀ p : Fin 4 → ℤ, D L r0 p + ∑ l ∈ J, D L (F.coneRays σ_top l) p = 2 := by
    intro p
    have hexp := D_expand_at_cone L σ_top r0 p
    rw [htop] at hexp
    have hJ : ∑ l : Fin 4, (-E F r0 (F.edgeStep σ_top l)) * D L (F.coneRays σ_top l) p
        = -(∑ l ∈ J, D L (F.coneRays σ_top l) p) := by
      rw [← Finset.sum_subset (Finset.subset_univ J)]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [(Finset.mem_filter.mp hl).2]; ring
      · intro l _ hl
        have hne1 : E F r0 (F.edgeStep σ_top l) ≠ 1 := by simpa [J] using hl
        have h0 : E F r0 (F.edgeStep σ_top l) = 0 := (hE_01 l).resolve_right hne1
        rw [h0]; ring
    linarith
  have hJ_ne : J.Nonempty := by
    by_contra hno
    have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hno
    obtain ⟨τ0, j0, hj0⟩ := F.ray_in_cone r0
    have h := hsum_eq (L.vertex τ0)
    rw [hJ0, Finset.sum_empty, add_zero, ← hj0, D_tight] at h
    omega
  have hr0_not : r0 ∉ J.image (F.coneRays σ_top) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨l, _, hl⟩
    have ht : D L r0 (L.vertex σ_top) = 0 := by rw [← hl]; exact D_tight L σ_top l
    omega
  by_cases hJ2 : 2 ≤ J.card
  · right
    refine ⟨insert r0 (J.image (F.coneRays σ_top)), ?_, fun p => ?_⟩
    · rw [Finset.card_insert_of_notMem hr0_not,
        Finset.card_image_of_injective J (F.coneRays_injective σ_top)]
      omega
    · rw [Finset.sum_insert hr0_not,
        Finset.sum_image (fun a _ b _ h => F.coneRays_injective σ_top h)]
      exact hsum_eq p
  · left
    have hJ1 : J.card = 1 := by have := Finset.card_pos.mpr hJ_ne; omega
    obtain ⟨l0, hl0⟩ := Finset.card_eq_one.mp hJ1
    let r1 : F.RayIdx := F.coneRays σ_top l0
    have hadd2 : ∀ p : Fin 4 → ℤ, D L r0 p + D L r1 p = 2 := fun p => by
      simpa [hl0, r1] using hsum_eq p
    refine ⟨r1, ?_, ?_⟩
    · ext m
      have h0 := hadd2 0
      have h1 := hadd2 (Pi.single m 1)
      simp only [D, intPairing, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
        Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0 h1
      simp only [Pi.neg_apply]; omega
    · have h0 := hadd2 0
      simpa [D, intPairing] using h0

/-- Case 1: if all 16 corners of `[0, 1]^4` at `σ` lie in both `P` and `Q` (and `z` is interior),
    then `unitCube4` yields `UnmarkedBoxAt P Q z σ`. -/
private lemma hasBoxAt_unitCube4 {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (σ : F.ConeIdx)
    (hP : ∀ T : Finset (Fin 4), InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0)))
    (hQ : ∀ T : Finset (Fin 4), InP Q (chartPt Q σ (fun j => if j ∈ T then 1 else 0))) :
    UnmarkedBoxAt P Q z σ := by
  have hcorner : ∀ (S : Finset (Fin 4)) (j : Fin 4),
      unitCube4.pCorner S j = if j ∈ S then 1 else 0 := fun S j => by
    dsimp only [BoxTemplate4.pCorner, corner, unitCube4]
    have hsh : (![0, 0, 0, 0] : Fin 4 → ℤ) j = 0 := by fin_cases j <;> rfl
    rw [hsh, zero_add]
    have hterm : ∀ i ∈ S,
        ((![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] : Matrix (Fin 4) (Fin 4) ℤ) i j)
          = if i = j then 1 else 0 := fun i _ => by fin_cases i <;> fin_cases j <;> decide
    rw [Finset.sum_congr rfl hterm]
    simp
  refine ⟨unitCube4, Equiv.refl (Fin 4), fun S => ?_, fun S => ?_, fun k => ?_⟩
  · convert hP S using 2; ext j; exact hcorner S j
  · convert hQ S using 2; ext j; exact hcorner S j
  · have hc : unitCube4.cost k = 1 := by fin_cases k <;> rfl
    rw [hc]; exact hpos _

end PrivateHelpers

/-! ### 3. Appendix B.2: Missing Corner in the Middle (`1 ∉ P`, all proper corners in `P`) -/

section AppendixB2

/-- If all proper corners of `[0, 1]^4` at `σ` belong to `P`, `1 ∉ P`, and all four incident
    facet slacks reach `3` on `P`, then `P = 3 Δ_4`, which satisfies `TwoPlanes4D P (F.coneRays σ 0)`
    and splits `z` via `two_planes_split_4d`. -/
private theorem missing_middle_3simplex_split {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (σ : F.ConeIdx)
    (hproper : ∀ T : Finset (Fin 4), T ≠ Finset.univ →
      InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0)))
    (hmiss : ¬ InP P (chartPt P σ (fun _ => 1)))
    (hreach3 : ∀ j : Fin 4, ∃ τ : F.ConeIdx, 3 ≤ D P (F.coneRays σ j) (P.vertex τ)) :
    Split P Q z := by
  let R : Set (Fin 4 → ℝ) := {y | chartPtR P σ y ∈ P.toSet}
  let proj4 : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x j => DR P (F.coneRays σ j) x
  have hR_img : R = proj4 '' P.toSet := by
    ext y; constructor
    · intro hy; refine ⟨chartPtR P σ y, hy, ?_⟩
      ext j; exact DR_chartPtR_coneRay P σ y j
    · rintro ⟨x, hx, rfl⟩
      show chartPtR P σ (proj4 x) ∈ P.toSet
      rwa [show chartPtR P σ (proj4 x) = x from chartPtR_coords P σ x]
  have hR_closed : IsClosed R := by
    rw [hR_img]
    exact (P.isCompact_toSet.image (continuous_pi fun j => continuous_DR P (F.coneRays σ j))).isClosed
  have hR_conv : Convex ℝ R := fun y₁ hy₁ y₂ hy₂ a b ha hb hab =>
    chartPtR_convex hy₁ hy₂ ha hb hab
  have hR_nonneg : ∀ y ∈ R, ∀ j : Fin 4, 0 ≤ y j := fun y hy j => by
    have h := mem_toSet_iff_DR.mp hy (F.coneRays σ j)
    rwa [DR_chartPtR_coneRay] at h
  have hR_facets : ∀ i : Fin 4, (fun j => if j = i then (0 : ℝ) else 1) ∈ R := by
    intro i
    let T : Finset (Fin 4) := Finset.univ.erase i
    have hT : T ≠ Finset.univ := fun h =>
      (Finset.mem_erase.mp (h ▸ Finset.mem_univ i)).1 rfl
    have hmem := inP_iff.mp (hproper T hT)
    rw [toReal_chartPt] at hmem
    show chartPtR P σ (fun j => if j = i then (0 : ℝ) else 1) ∈ P.toSet
    convert hmem using 2; ext j
    simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hji : j = i <;> simp [hji]
  have hR_miss : (fun _ : Fin 4 => (1 : ℝ)) ∉ R := fun h => by
    apply hmiss; rw [inP_iff, toReal_chartPt]
    change chartPtR P σ (fun _ => (1 : ℝ)) ∈ P.toSet at h
    exact h
  have hR_reach : ∀ i : Fin 4, ∃ v : Fin 4 → ℤ, toReal v ∈ R ∧ 3 ≤ v i := by
    intro i
    obtain ⟨τ, hτ⟩ := hreach3 i
    refine ⟨fun j => D P (F.coneRays σ j) (P.vertex τ), ?_, hτ⟩
    change chartPtR P σ (fun j => (D P (F.coneRays σ j) (P.vertex τ) : ℝ)) ∈ P.toSet
    rw [← toReal_chartPt, chartPt_coords]; exact P.vertex_mem τ
  -- Apply `smallcorner_int_bound` (`k = 4`) to `R`.
  obtain ⟨i₀, hbd⟩ := smallcorner_int_bound (k := 4) (by decide) hR_conv hR_closed hR_facets hR_miss
  -- Show `P.edgeLength σ i₀ = 3` and `P.vertex (F.adj σ i₀) = chartPt P σ (3 e_{i₀})`.
  let e3 : Fin 4 → ℤ := fun j => if j = i₀ then 3 else 0
  have he3_mem : toReal e3 ∈ R := by
    obtain ⟨v, hvR, hv3⟩ := hR_reach i₀
    have hv_nn : ∀ j : Fin 4, 0 ≤ v j := fun j => by
      have : (0 : ℝ) ≤ (v j : ℝ) := by simpa [toReal] using hR_nonneg _ hvR j
      exact_mod_cast this
    have hv_bd := hbd v hv_nn hvR
    have hcard0 : (Finset.univ.filter fun j : Fin 4 => j ≠ i₀ ∧ 0 < v j).card = 0 := by omega
    have hvi₀ : v i₀ = 3 := by omega
    have hv_eq : v = e3 := by
      ext j; dsimp only [e3]
      by_cases hj : j = i₀
      · subst hj; simp [hvi₀]
      · rw [ite_eq_right hj]
        have hnot : j ∉ Finset.univ.filter fun l : Fin 4 => l ≠ i₀ ∧ 0 < v l := by
          rw [Finset.card_eq_zero.mp hcard0]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
        exact le_antisymm (hnot hj) (hv_nn j)
    rwa [← hv_eq]
  have hlen_ge : 3 ≤ P.edgeLength σ i₀ := by
    have he3_inP : InP P (chartPt P σ e3) := by rw [inP_iff, toReal_chartPt]; exact he3_mem
    have hopp := he3_inP (oppRay F σ i₀)
    rw [D_oppRay_eq P σ i₀] at hopp
    have hsum0 : ∑ l ∈ Finset.univ.erase i₀,
        (-E F (oppRay F σ i₀) (F.edgeStep σ l)) * D P (F.coneRays σ l) (chartPt P σ e3) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [D_chartPt_coneRay]; simp [e3, (Finset.mem_erase.mp hl).1]
    rw [D_chartPt_coneRay, hsum0, add_zero] at hopp
    simp only [e3, ↓reduceIte] at hopp; omega
  have hlen_le : P.edgeLength σ i₀ ≤ 3 := by
    let v : Fin 4 → ℤ := fun j => D P (F.coneRays σ j) (P.vertex (F.adj σ i₀))
    have hvR : toReal v ∈ R := by
      change chartPtR P σ (fun j => (v j : ℝ)) ∈ P.toSet
      rw [← toReal_chartPt, chartPt_coords]; exact P.vertex_mem (F.adj σ i₀)
    have hv_bd := hbd v (fun j => InP.vert P (F.adj σ i₀) _) hvR
    have hvi₀ : v i₀ = P.edgeLength σ i₀ := rfl
    omega
  have hlen_eq : P.edgeLength σ i₀ = 3 := le_antisymm hlen_le hlen_ge
  set τ₀ := F.adj σ i₀
  have hτ₀_slacks : ∀ l : Fin 4, D P (F.coneRays σ l) (P.vertex τ₀) = e3 l := by
    intro l; dsimp only [e3]
    by_cases hl : l = i₀
    · subst hl; simp only [↓reduceIte]; exact hlen_eq
    · simp only [hl, ↓reduceIte]
      obtain ⟨m, hm⟩ := F.adj_shares σ i₀ l hl
      rw [← hm, D_tight]
  -- Every first step `P.vertex τ₀ + F.edgeStep τ₀ m` has `∑_l s_l ≤ 3`.
  have hstep_sum : ∀ m : Fin 4,
      ∑ l : Fin 4, D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m) ≤ 3 := by
    intro m
    let w : Fin 4 → ℤ := fun l => D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m)
    have hwR : toReal w ∈ R := by
      change chartPtR P σ (fun l => (w l : ℝ)) ∈ P.toSet
      rw [← toReal_chartPt, chartPt_coords]; exact P.first_step_mem τ₀ m
    have hw_nn : ∀ l : Fin 4, 0 ≤ w l := fun l => InP.step P τ₀ m _
    have hw_le1 : ∀ l : Fin 4, l ≠ i₀ → w l ≤ 1 := by
      intro l hli
      obtain ⟨ml, hml⟩ := F.adj_shares σ i₀ l hli
      dsimp only [w]
      rw [← hml, D_add, D_tight, zero_sub]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      split_ifs <;> omega
    have hw_bd := hbd w hw_nn hwR
    have hsum_eq : ∑ l : Fin 4, w l
        = w i₀ + ((Finset.univ.filter fun l : Fin 4 => l ≠ i₀ ∧ 0 < w l).card : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      have hterm : ∀ l ∈ Finset.univ.erase i₀, w l = if l ≠ i₀ ∧ 0 < w l then (1 : ℤ) else 0 := by
        intro l hl
        have hne := (Finset.mem_erase.mp hl).1
        have h0 := hw_nn l; have h1 := hw_le1 l hne
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm]
      have hfilt : (Finset.univ.erase i₀).filter (fun l : Fin 4 => l ≠ i₀ ∧ 0 < w l)
          = Finset.univ.filter (fun l : Fin 4 => l ≠ i₀ ∧ 0 < w l) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        tauto
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, hfilt]
    change ∑ l : Fin 4, w l ≤ 3; omega
  -- Expand any `x ∈ P.toSet` in the tangent cone at `τ₀` to deduce `∑_l DR P (F.coneRays σ l) x ≤ 3`.
  have hsum_le3 : ∀ x ∈ P.toSet, ∑ l : Fin 4, DR P (F.coneRays σ l) x ≤ 3 := by
    intro x hxP
    have hx_exp : ∀ l : Fin 4,
        DR P (F.coneRays σ l) x = (e3 l : ℝ) +
          ∑ m : Fin 4, DR P (F.coneRays τ₀ m) x *
            ((D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ) - (e3 l : ℝ)) := by
      intro l
      rw [DR_expand_at_cone P τ₀ (F.coneRays σ l) x, hτ₀_slacks l]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [D_add, hτ₀_slacks l]
      push_cast; ring
    have he3_sum : ∑ l : Fin 4, (e3 l : ℝ) = 3 := by
      dsimp only [e3]
      have hterm : ∀ l : Fin 4, ((if l = i₀ then (3 : ℤ) else 0 : ℤ) : ℝ)
          = if l = i₀ then (3 : ℝ) else 0 := fun l => by split_ifs <;> simp
      rw [Finset.sum_congr rfl fun l _ => hterm l]; simp
    calc ∑ l : Fin 4, DR P (F.coneRays σ l) x
        = (∑ l : Fin 4, (e3 l : ℝ)) +
          ∑ m : Fin 4, DR P (F.coneRays τ₀ m) x *
            ((∑ l : Fin 4, (D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ)) -
              ∑ l : Fin 4, (e3 l : ℝ)) := by
          simp_rw [hx_exp, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 3 + ∑ m : Fin 4, DR P (F.coneRays τ₀ m) x *
            ((∑ l : Fin 4, (D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ)) - 3) := by
          rw [he3_sum]
      _ ≤ 3 := by
          have hnonpos : ∑ m : Fin 4, DR P (F.coneRays τ₀ m) x *
              ((∑ l : Fin 4, (D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ)) - 3) ≤ 0 :=
            Finset.sum_nonpos fun m _ => by
              have hle_r : ∑ l : Fin 4, (D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ) ≤ 3 := by
                have h := hstep_sum m
                have hr : ((∑ l : Fin 4, D P (F.coneRays σ l) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℤ) : ℝ) ≤ (3 : ℝ) := by
                  exact_mod_cast h
                simpa [Int.cast_sum] using hr
              exact mul_nonpos_of_nonneg_of_nonpos (mem_toSet_iff_DR.mp hxP _) (by linarith)
          linarith
  -- Deduce `chartPt P σ (3 e_k) ∈ P` for ALL `k : Fin 4`, so `P.toSet` is the convex hull of 5 points!
  have h3e_mem : ∀ k : Fin 4, InP P (chartPt P σ (fun l => if l = k then 3 else 0)) := by
    intro k
    obtain ⟨v, hvR, hv3⟩ := hR_reach k
    have hv_nn : ∀ l : Fin 4, 0 ≤ v l := fun l => by
      have : (0 : ℝ) ≤ (v l : ℝ) := by simpa [toReal] using hR_nonneg _ hvR l
      exact_mod_cast this
    have hv_sum_r := hsum_le3 _ hvR
    have hv_sum : ∑ l : Fin 4, v l ≤ 3 := by
      have h1 : ((∑ l : Fin 4, v l : ℤ) : ℝ) ≤ (3 : ℝ) := by
        simpa [Int.cast_sum, DR_chartPtR_coneRay, toReal] using hv_sum_r
      exact_mod_cast h1
    have hvk : v k = 3 := by
      have hle := Finset.single_le_sum (fun l _ => hv_nn l) (Finset.mem_univ k)
      omega
    have hv_eq : v = fun l => if l = k then 3 else 0 := by
      ext l
      by_cases hlk : l = k
      · subst hlk; simp [hvk]
      · simp only [hlk, ↓reduceIte]
        have hpair : v k + v l ≤ ∑ m : Fin 4, v m := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({k, l} : Finset (Fin 4))) fun m _ _ => hv_nn m
          rwa [Finset.sum_pair (Ne.symm hlk)] at hle
        have := hv_nn l; omega
    rw [inP_iff, toReal_chartPt]
    change chartPtR P σ (toReal v) ∈ P.toSet at hvR
    rw [hv_eq] at hvR
    exact hvR
  -- Every vertex `P.vertex ρ` of `P` is one of the 5 points `{0, 3 e_0, 3 e_1, 3 e_2, 3 e_3}`,
  -- hence has `D P (F.coneRays σ 0) (P.vertex ρ) ∈ {0, 3}` → `TwoPlanes4D P (F.coneRays σ 0)`!
  have htwo : TwoPlanes4D P (F.coneRays σ 0) := by
    refine ⟨3, by decide, fun ρ => ?_⟩
    let pts : Fin 5 → Fin 4 → ℝ := Fin.cases (toReal (P.vertex σ))
      (fun k => toReal (chartPt P σ (fun l => if l = k then 3 else 0)))
    have hpts_mem : ∀ i : Fin 5, pts i ∈ P.toSet := fun i => by
      cases i using Fin.cases with
      | zero => exact P.vertex_mem σ
      | succ k => exact inP_iff.mp (h3e_mem k)
    let x := toReal (P.vertex ρ)
    let lam : Fin 5 → ℝ := Fin.cases (1 - (∑ k : Fin 4, DR P (F.coneRays σ k) x) / 3)
      (fun k => DR P (F.coneRays σ k) x / 3)
    have hlam0 : ∀ i : Fin 5, 0 ≤ lam i := fun i => by
      cases i using Fin.cases with
      | zero =>
        simp only [lam, Fin.cases_zero]
        have := hsum_le3 x (P.vertex_mem ρ)
        linarith
      | succ k =>
        simp only [lam, Fin.cases_succ]
        have := mem_toSet_iff_DR.mp (P.vertex_mem ρ) (F.coneRays σ k)
        linarith
    have hlam1 : ∑ i : Fin 5, lam i = 1 := by
      rw [Fin.sum_univ_succ]; simp only [lam, Fin.cases_zero, Fin.cases_succ]
      rw [← Finset.sum_div]; ring
    have hx_eq : x = ∑ i : Fin 5, lam i • pts i := by
      rw [Fin.sum_univ_succ]; simp only [lam, pts, Fin.cases_zero, Fin.cases_succ]
      have hterm : ∀ k : Fin 4, (DR P (F.coneRays σ k) x / 3) •
            toReal (chartPt P σ (fun l => if l = k then 3 else 0))
          = (DR P (F.coneRays σ k) x / 3) • toReal (P.vertex σ) +
            DR P (F.coneRays σ k) x • toReal (F.edgeStep σ k) := fun k => by
        rw [toReal_chartPt]
        have hch : chartPtR P σ (fun l => ((if l = k then (3 : ℤ) else 0 : ℤ) : ℝ))
            = toReal (P.vertex σ) + (3 : ℝ) • toReal (F.edgeStep σ k) := by
          unfold chartPtR
          congr 1
          have h1 : ∀ l : Fin 4, ((if l = k then (3 : ℤ) else 0 : ℤ) : ℝ) • toReal (F.edgeStep σ l)
              = if l = k then (3 : ℝ) • toReal (F.edgeStep σ k) else 0 := fun l => by
            split_ifs with h
            · subst h; simp
            · simp
          rw [Finset.sum_congr rfl fun l _ => h1 l]; simp
        rw [hch, smul_add, smul_smul]; congr 1
        have : DR P (F.coneRays σ k) x / 3 * 3 = DR P (F.coneRays σ k) x := by ring
        rw [this]
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, ← Finset.sum_smul,
        ← add_assoc, ← add_smul]
      have hw : 1 - (∑ k : Fin 4, DR P (F.coneRays σ k) x) / 3 +
          ∑ k : Fin 4, DR P (F.coneRays σ k) x / 3 = 1 := by
        rw [← Finset.sum_div]; ring
      rw [hw, one_smul]
      exact (chartPtR_coords P σ x).symm
    -- Extreme point property at `P.vertex ρ`: some `pts i` with `0 < lam i` equals `x`!
    let w : Fin 4 → ℝ := ∑ m : Fin 4, toReal (F.ray (F.coneRays ρ m))
    have hpair_gap : ∀ y ∈ P.toSet, pairing w x - pairing w y = ∑ m : Fin 4, DR P (F.coneRays ρ m) y := by
      intro y _
      dsimp only [w]
      rw [pairing_sum_left, pairing_sum_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [x, DR]
      rw [pairing_toReal, P.vertex_tight ρ m]
    have hsum_gap0 : ∑ i : Fin 5, lam i * (pairing w x - pairing w (pts i)) = 0 := by
      have h1 : ∑ i : Fin 5, lam i * pairing w (pts i) = pairing w x := by
        conv_rhs => rw [hx_eq, pairing_sum_right]
        refine Finset.sum_congr rfl fun i _ => (pairing_smul_right _ _ _).symm
      calc ∑ i : Fin 5, lam i * (pairing w x - pairing w (pts i))
          = (∑ i : Fin 5, lam i) * pairing w x - ∑ i : Fin 5, lam i * pairing w (pts i) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 1 * pairing w x - pairing w x := by rw [hlam1, h1]
        _ = 0 := by ring
    have hex_i : ∃ i : Fin 5, 0 < lam i := by
      by_contra hno; push Not at hno
      have : ∑ i : Fin 5, lam i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (hlam0 i)
      linarith
    obtain ⟨i, hi_pos⟩ := hex_i
    have hterm0 : lam i * (pairing w x - pairing w (pts i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
        rw [hpair_gap _ (hpts_mem j)]
        exact mul_nonneg (hlam0 j) (Finset.sum_nonneg fun m _ => mem_toSet_iff_DR.mp (hpts_mem j) _)).mp
        hsum_gap0 i (Finset.mem_univ i)
    have hgap0 : ∑ m : Fin 4, DR P (F.coneRays ρ m) (pts i) = 0 := by
      rw [← hpair_gap _ (hpts_mem i)]
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hi_pos)
    have hpt_eq : pts i = x := by
      rw [← chartPtR_coords P ρ (pts i)]
      have h0 : ∀ m : Fin 4, DR P (F.coneRays ρ m) (pts i) = 0 := fun m =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mem_toSet_iff_DR.mp (hpts_mem i) _).mp
          hgap0 m (Finset.mem_univ m)
      simp only [h0, chartPtR, zero_smul, Finset.sum_const_zero, add_zero]; rfl
    have hd_real : (D P (F.coneRays σ 0) (P.vertex ρ) : ℝ) = DR P (F.coneRays σ 0) (pts i) := by
      rw [hpt_eq]; exact (DR_toReal P _ _).symm
    cases i using Fin.cases with
    | zero =>
      left
      simp only [pts, Fin.cases_zero, DR_tight] at hd_real
      exact_mod_cast hd_real
    | succ k =>
      simp only [pts, Fin.cases_succ, DR_toReal, D_chartPt_coneRay] at hd_real
      by_cases hk0 : k = 0
      · right; subst hk0
        have h3 : ((D P (F.coneRays σ 0) (P.vertex ρ) : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by
          simpa using hd_real
        exact_mod_cast h3
      · left; simp [Ne.symm hk0] at hd_real; exact_mod_cast hd_real
  exact two_planes_split_4d P Q P (F.coneRays σ 0) htwo z hz

/-- **Appendix B.2 (Full case):** If all proper corners of `[0, 1]^4` at `σ` belong to `P` while
    `1 ∉ P`, then `Split P Q z` holds (using `two_planes_split_4d`, `hNarrow1`, or
    `missing_middle_corner_splits` from `Oda4D/MiddleCone.lean`). -/
theorem missing_middle_corner_case {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (σ : F.ConeIdx)
    (hproper : ∀ T : Finset (Fin 4), T ≠ Finset.univ →
      InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0)))
    (hmiss : ¬ InP P (chartPt P σ (fun _ => 1)))
    (hNarrow1 : (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧
      ((∀ x, ∑ r ∈ M, D P r x = 2) ∨ (∀ x, ∑ r ∈ M, D Q r x = 2))) → Split P Q z) :
    Split P Q z := by
  by_cases hreach3 : ∀ j : Fin 4, ∃ τ : F.ConeIdx, 3 ≤ D P (F.coneRays σ j) (P.vertex τ)
  · exact missing_middle_3simplex_split hz σ hproper hmiss hreach3
  · push Not at hreach3
    obtain ⟨j0, hj0⟩ := hreach3
    have hle2 : ∀ τ : F.ConeIdx, D P (F.coneRays σ j0) (P.vertex τ) ≤ 2 := fun τ => by
      have := hj0 τ; omega
    by_cases hreach2 : Reaches4D P (F.coneRays σ j0)
    · obtain ⟨τ, hτ2⟩ := hreach2
      have heq2 : D P (F.coneRays σ j0) (P.vertex τ) = 2 := le_antisymm (hle2 τ) hτ2
      rcases width_two_parallel_or_narrow P (F.coneRays σ j0) hle2 ⟨τ, heq2⟩ with
        ⟨r1, hopp, hwidth⟩ | ⟨M, hMcard, hMsum⟩
      · exact missing_middle_corner_splits σ j0 ⟨F.coneRays σ j0, r1, hopp, hwidth⟩ rfl
          hproper hmiss Q z hz
      · exact hNarrow1 ⟨M, hMcard, Or.inl hMsum⟩
    · exact two_planes_split_4d P Q P (F.coneRays σ j0) (twoPlanes4D_of_thin _ hreach2) z hz

end AppendixB2

/-! ### 4. Appendix B.1 (Part 1): Tetrahedral Facet of Length Two (`2 Δ_3`) -/

section TwoTet

/-- Helper: if two points agree on `xRay` and all `yRay k` (`k ≠ 0`) of a 4D `SimplexFacet`,
    they are equal. -/
private lemma eq_of_D_sf_eq {F : SmoothFanD 4} (sf : SimplexFacet F) (L : SmoothPolytopeD F)
    {p q : Fin 4 → ℤ}
    (hx : D L sf.xRay p = D L sf.xRay q)
    (hy : ∀ k : Fin 4, k ≠ 0 → D L (sf.yRay k) p = D L (sf.yRay k) q) : p = q := by
  rw [← chartPt_coords L (sf.baseCone 0) p, ← chartPt_coords L (sf.baseCone 0) q]
  congr 1; funext idx
  set r := (sf.basePerm 0).symm idx
  have hidx : idx = sf.basePerm 0 r := ((sf.basePerm 0).apply_symm_apply idx).symm
  have hray : F.coneRays (sf.baseCone 0) idx = if r = 0 then sf.xRay else sf.yRay r := by
    conv_lhs => rw [hidx]
    exact sf.baseCone_ray 0 r
  rw [hray]
  split_ifs with hr0
  · exact hx
  · exact hy r hr0

/-- Helper: from a 3-face `F_3 = {s_{j0} = 0}` of `P` at `σ` missing `1 - e_{j0}`, containing
    all three 2D corners (from `NoMarkedTriAt`), and with all 3 incident slacks reaching `2` in
    `F_3`, build the `SimplexFacet F` with `baseCone 0 = σ`, `a P = 2`, and `2 ≤ a Q`. -/
private theorem build_two_tet_of_threeface {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {σ : F.ConeIdx} (hNoMark : NoMarkedTriAt P Q σ) (j0 : Fin 4)
    (hmiss3 : ¬ InP P (chartPt P σ (fun j => if j = j0 then 0 else 1)))
    (hreach2 : ∀ k : Fin 3, ∃ τ : F.ConeIdx,
      D P (F.coneRays σ j0) (P.vertex τ) = 0 ∧
      2 ≤ D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ)) :
    ∃ sf : SimplexFacet F, sf.baseCone 0 = σ ∧ sf.xRay = F.coneRays σ j0 ∧
      sf.a P = 2 ∧ 2 ≤ sf.a Q := by
  classical
  let lift3 : (Fin 3 → ℝ) → (Fin 4 → ℝ) := fun y => liftReal4D P σ j0 0 y
  let proj3 : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun x k => DR P (F.coneRays σ (otherThree j0 k)) x
  let F3 : Set (Fin 4 → ℝ) := {x ∈ P.toSet | DR P (F.coneRays σ j0) x = 0}
  let R : Set (Fin 3 → ℝ) := {y | lift3 y ∈ P.toSet}
  have hDR_lift : ∀ (y : Fin 3 → ℝ),
      DR P (F.coneRays σ j0) (lift3 y) = 0 ∧
      ∀ k : Fin 3, DR P (F.coneRays σ (otherThree j0 k)) (lift3 y) = y k := by
    intro y; constructor
    · unfold lift3 liftReal4D DR
      rw [pairing_add_right, pairing_add_right, pairing_smul_right, pairing_sum_right,
        pairing_toReal, P.vertex_tight σ j0]
      simp only [Int.cast_zero, zero_mul, add_zero]
      have h0 : ∑ m : Fin 3, pairing (toReal (F.ray (F.coneRays σ j0)))
          (y m • toReal (F.edgeStep σ (otherThree j0 m))) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep,
            ite_eq_right (otherThree_ne j0 m).symm]; simp
      rw [h0]; ring
    · intro k
      unfold lift3 liftReal4D DR
      rw [pairing_add_right, pairing_add_right, pairing_smul_right, pairing_sum_right,
        pairing_toReal, P.vertex_tight σ (otherThree j0 k)]
      simp only [Int.cast_zero, zero_mul, add_zero]
      have hsum : ∑ m : Fin 3, pairing (toReal (F.ray (F.coneRays σ (otherThree j0 k))))
          (y m • toReal (F.edgeStep σ (otherThree j0 m))) = -y k := by
        have hterm : ∀ m : Fin 3,
            pairing (toReal (F.ray (F.coneRays σ (otherThree j0 k))))
              (y m • toReal (F.edgeStep σ (otherThree j0 m))) = if m = k then -y k else 0 := by
          intro m
          rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep]
          by_cases hmk : m = k
          · subst hmk; simp
          · have hne : otherThree j0 k ≠ otherThree j0 m :=
              fun h => hmk (otherThree_injective j0 h.symm)
            simp [hmk, hne]
        rw [Finset.sum_congr rfl fun m _ => hterm m]; simp
      rw [hsum]; ring
  have hlift_proj : ∀ x ∈ F3, lift3 (proj3 x) = x := by
    intro x ⟨_, hx0⟩
    have hcoords : ∀ l : Fin 4, DR P (F.coneRays σ l) (lift3 (proj3 x)) = DR P (F.coneRays σ l) x := by
      intro l
      rcases otherThree_exhaust j0 l with rfl | ⟨k, rfl⟩
      · rw [(hDR_lift _).1, hx0]
      · rw [(hDR_lift _).2 k]
    rw [← chartPtR_coords P σ (lift3 (proj3 x))]
    conv_rhs => rw [← chartPtR_coords P σ x]
    congr 1; funext l; exact hcoords l
  have hF3_comp : IsCompact F3 :=
    P.isCompact_toSet.of_isClosed_subset
      (P.isCompact_toSet.isClosed.inter (isClosed_eq (continuous_DR P _) continuous_const))
      (fun _ h => h.1)
  have hR_img : R = proj3 '' F3 := by
    ext y; constructor
    · intro hy; refine ⟨lift3 y, ⟨hy, (hDR_lift y).1⟩, ?_⟩
      ext k; exact (hDR_lift y).2 k
    · rintro ⟨x, hxF, rfl⟩
      show lift3 (proj3 x) ∈ P.toSet
      rw [hlift_proj x hxF]; exact hxF.1
  have hR_closed : IsClosed R := by
    rw [hR_img]
    exact (hF3_comp.image (continuous_pi fun k => continuous_DR P (F.coneRays σ (otherThree j0 k)))).isClosed
  have hR_conv : Convex ℝ R := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    show lift3 (a • y₁ + b • y₂) ∈ P.toSet
    have hcomb : lift3 (a • y₁ + b • y₂) = a • lift3 y₁ + b • lift3 y₂ := by
      unfold lift3 liftReal4D; ext idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Int.cast_zero, zero_mul, add_zero]
      have hv : toReal (P.vertex σ) idx = a * toReal (P.vertex σ) idx + b * toReal (P.vertex σ) idx := by
        rw [← add_mul, hab, one_mul]
      have hsum : ∑ m : Fin 3, (a * y₁ m + b * y₂ m) * toReal (F.edgeStep σ (otherThree j0 m)) idx
          = a * (∑ m : Fin 3, y₁ m * toReal (F.edgeStep σ (otherThree j0 m)) idx)
            + b * (∑ m : Fin 3, y₂ m * toReal (F.edgeStep σ (otherThree j0 m)) idx) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsum]; linarith
    rw [hcomb]; exact P.convex_toSet hy₁ hy₂ ha hb hab
  have hR_nonneg : ∀ y ∈ R, ∀ k : Fin 3, 0 ≤ y k := fun y hy k => by
    have h := mem_toSet_iff_DR.mp hy (F.coneRays σ (otherThree j0 k))
    rwa [(hDR_lift y).2 k] at h
  have hlift_eq_chart : ∀ (v : Fin 3 → ℤ) (c : Fin 4 → ℤ),
      c j0 = 0 → (∀ k : Fin 3, c (otherThree j0 k) = v k) →
      lift3 (toReal v) = toReal (chartPt P σ c) := by
    intro v c hc0 hck
    rw [← chartPtR_coords P σ (lift3 (toReal v)), toReal_chartPt]
    congr 1; funext l
    rcases otherThree_exhaust j0 l with rfl | ⟨k, rfl⟩
    · rw [(hDR_lift _).1, hc0, Int.cast_zero]
    · rw [(hDR_lift _).2 k, hck k]; rfl
  have hR_facets : ∀ i : Fin 3, (fun k => if k = i then (0 : ℝ) else 1) ∈ R := by
    intro i
    -- Pick the two indices in `Fin 3` other than `i`.
    let a : Fin 3 := i.succAbove 0
    let b : Fin 3 := i.succAbove 1
    have hai : a ≠ i := Fin.succAbove_ne i 0
    have hbi : b ≠ i := Fin.succAbove_ne i 1
    have hab : a ≠ b := fun h => by have := Fin.succAbove_right_injective h; contradiction
    have hja_ne : otherThree j0 a ≠ otherThree j0 b := fun h => hab (otherThree_injective j0 h)
    have hmem := (hNoMark (otherThree j0 a) (otherThree j0 b) hja_ne).1
    rw [← chartPt_pair_eq P σ hja_ne, inP_iff] at hmem
    have heq : lift3 (fun k => if k = i then (0 : ℝ) else 1)
        = toReal (chartPt P σ (fun j => if j ∈ ({otherThree j0 a, otherThree j0 b} : Finset (Fin 4)) then 1 else 0)) := by
      have hv_eq : (fun k : Fin 3 => if k = i then (0 : ℝ) else 1)
          = toReal (fun k : Fin 3 => if k = i then (0 : ℤ) else 1) := by
        ext k; dsimp [toReal]; split_ifs <;> simp
      rw [hv_eq]
      refine hlift_eq_chart _ _ ?_ ?_
      · simp [(otherThree_ne j0 a).symm, (otherThree_ne j0 b).symm]
      · intro k
        by_cases hki : k = i
        · subst hki
          have ha' : otherThree j0 k ≠ otherThree j0 a := fun h => hai (otherThree_injective j0 h.symm)
          have hb' : otherThree j0 k ≠ otherThree j0 b := fun h => hbi (otherThree_injective j0 h.symm)
          simp [ha', hb']
        · have hkab : k = a ∨ k = b := by
            obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
            fin_cases m
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hkab with rfl | rfl <;> simp [hai, hbi]
    show lift3 (fun k => if k = i then (0 : ℝ) else 1) ∈ P.toSet
    rwa [heq]
  have hR_miss : (fun _ : Fin 3 => (1 : ℝ)) ∉ R := fun h => by
    apply hmiss3; rw [inP_iff]
    have hv_eq : (fun _ : Fin 3 => (1 : ℝ)) = toReal (fun _ : Fin 3 => (1 : ℤ)) := by
      ext k; simp [toReal]
    rw [hv_eq] at h
    have heq := hlift_eq_chart (fun _ => 1) (fun j => if j = j0 then 0 else 1)
      (by simp) (fun k => by simp [otherThree_ne j0 k])
    rwa [← heq]
  have hR_reach : ∀ k : Fin 3, ∃ v : Fin 3 → ℤ, toReal v ∈ R ∧ 2 ≤ v k := by
    intro k
    obtain ⟨τ, hτ0, hτ2⟩ := hreach2 k
    refine ⟨fun m => D P (F.coneRays σ (otherThree j0 m)) (P.vertex τ), ?_, hτ2⟩
    show lift3 (toReal fun m => D P (F.coneRays σ (otherThree j0 m)) (P.vertex τ)) ∈ P.toSet
    have heq : lift3 (toReal fun m => D P (F.coneRays σ (otherThree j0 m)) (P.vertex τ))
        = toReal (P.vertex τ) := by
      rw [hlift_eq_chart _ (fun j => D P (F.coneRays σ j) (P.vertex τ)) hτ0 (fun _ => rfl),
        chartPt_coords]
    rw [heq]; exact P.vertex_mem τ
  -- Apply `smallcorner_int_bound` (`k = 3`) to `R`.
  obtain ⟨i₀, hbd⟩ := smallcorner_int_bound (k := 3) (by decide) hR_conv hR_closed hR_facets hR_miss
  let e2 : Fin 3 → ℤ := fun m => if m = i₀ then 2 else 0
  have he2_mem : toReal e2 ∈ R := by
    obtain ⟨v, hvR, hv2⟩ := hR_reach i₀
    have hv_nn : ∀ m : Fin 3, 0 ≤ v m := fun m => by
      have : (0 : ℝ) ≤ (v m : ℝ) := by simpa [toReal] using hR_nonneg _ hvR m
      exact_mod_cast this
    have hv_bd := hbd v hv_nn hvR
    have hcard0 : (Finset.univ.filter fun m : Fin 3 => m ≠ i₀ ∧ 0 < v m).card = 0 := by omega
    have hvi₀ : v i₀ = 2 := by omega
    have hv_eq : v = e2 := by
      ext m; dsimp only [e2]
      by_cases hm : m = i₀
      · subst hm; simp [hvi₀]
      · rw [ite_eq_right hm]
        have hnot : m ∉ Finset.univ.filter fun l : Fin 3 => l ≠ i₀ ∧ 0 < v l := by
          rw [Finset.card_eq_zero.mp hcard0]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
        exact le_antisymm (hnot hm) (hv_nn m)
    rwa [← hv_eq]
  set ji₀ := otherThree j0 i₀
  have hlen_i₀ : P.edgeLength σ ji₀ = 2 := by
    have hge : 2 ≤ P.edgeLength σ ji₀ := by
      have he2_inP : InP P (chartPt P σ (fun j => if j = ji₀ then 2 else 0)) := by
        rw [inP_iff, ← hlift_eq_chart e2 _ (by simp [ji₀, (otherThree_ne j0 i₀).symm])
          (fun m => by
            by_cases hm : m = i₀
            · subst hm; simp [e2, ji₀]
            · have hne : otherThree j0 m ≠ ji₀ := fun h => hm (otherThree_injective j0 h)
              simp [e2, hm, hne])]
        exact he2_mem
      have hopp := he2_inP (oppRay F σ ji₀)
      rw [D_oppRay_eq P σ ji₀] at hopp
      have hsum0 : ∑ l ∈ Finset.univ.erase ji₀,
          (-E F (oppRay F σ ji₀) (F.edgeStep σ l)) *
            D P (F.coneRays σ l) (chartPt P σ (fun j => if j = ji₀ then 2 else 0)) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          rw [D_chartPt_coneRay]; simp [(Finset.mem_erase.mp hl).1]
      rw [D_chartPt_coneRay, hsum0, add_zero] at hopp; simp at hopp; omega
    have hle : P.edgeLength σ ji₀ ≤ 2 := by
      obtain ⟨m0, hm0⟩ := F.adj_shares σ ji₀ j0 (otherThree_ne j0 i₀).symm
      have hτ0 : D P (F.coneRays σ j0) (P.vertex (F.adj σ ji₀)) = 0 := by rw [← hm0, D_tight]
      let v : Fin 3 → ℤ := fun m => D P (F.coneRays σ (otherThree j0 m)) (P.vertex (F.adj σ ji₀))
      have hvR : toReal v ∈ R := by
        show lift3 (toReal v) ∈ P.toSet
        rw [hlift_eq_chart v (fun j => D P (F.coneRays σ j) (P.vertex (F.adj σ ji₀))) hτ0 (fun _ => rfl),
          chartPt_coords]
        exact P.vertex_mem (F.adj σ ji₀)
      have hv_bd := hbd v (fun m => InP.vert P (F.adj σ ji₀) _) hvR
      have hvi : v i₀ = P.edgeLength σ ji₀ := rfl
      omega
    exact le_antisymm hle hge
  -- Use the tangent cone at `τ_i₀ = F.adj σ ji₀` inside `F3` to prove `∑_m y m ≤ 2` for all `y ∈ R`.
  set τ₀ := F.adj σ ji₀
  obtain ⟨m_base, hm_base⟩ := F.adj_shares σ ji₀ j0 (otherThree_ne j0 i₀).symm
  have hτ₀_slacks : ∀ m : Fin 3, D P (F.coneRays σ (otherThree j0 m)) (P.vertex τ₀) = e2 m := by
    intro m; dsimp only [e2]
    by_cases hm : m = i₀
    · subst hm; simp only [↓reduceIte]; exact hlen_i₀
    · simp only [hm, ↓reduceIte]
      have hne : otherThree j0 m ≠ ji₀ := fun h => hm (otherThree_injective j0 h)
      obtain ⟨mm, hmm⟩ := F.adj_shares σ ji₀ (otherThree j0 m) hne
      rw [← hmm, D_tight]
  have hstep_sum : ∀ m : Fin 4, m ≠ m_base →
      ∑ k : Fin 3, D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m) ≤ 2 := by
    intro m hm_ne
    have h0_base : D P (F.coneRays σ j0) (P.vertex τ₀ + F.edgeStep τ₀ m) = 0 := by
      rw [← hm_base, D_add, D_tight, zero_sub]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; simp [hm_ne.symm]
    let w : Fin 3 → ℤ := fun k => D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m)
    have hwR : toReal w ∈ R := by
      show lift3 (toReal w) ∈ P.toSet
      rw [hlift_eq_chart w (fun j => D P (F.coneRays σ j) (P.vertex τ₀ + F.edgeStep τ₀ m)) h0_base (fun _ => rfl),
        chartPt_coords]
      exact P.first_step_mem τ₀ m
    have hw_nn : ∀ k : Fin 3, 0 ≤ w k := fun k => InP.step P τ₀ m _
    have hw_le1 : ∀ k : Fin 3, k ≠ i₀ → w k ≤ 1 := by
      intro k hki
      have hne : otherThree j0 k ≠ ji₀ := fun h => hki (otherThree_injective j0 h)
      obtain ⟨mk, hmk⟩ := F.adj_shares σ ji₀ (otherThree j0 k) hne
      dsimp only [w]; rw [← hmk, D_add, D_tight, zero_sub]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> omega
    have hw_bd := hbd w hw_nn hwR
    have hsum_eq : ∑ k : Fin 3, w k
        = w i₀ + ((Finset.univ.filter fun k : Fin 3 => k ≠ i₀ ∧ 0 < w k).card : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      have hterm : ∀ k ∈ Finset.univ.erase i₀, w k = if k ≠ i₀ ∧ 0 < w k then (1 : ℤ) else 0 := by
        intro k hk
        have hne := (Finset.mem_erase.mp hk).1
        have h0 := hw_nn k; have h1 := hw_le1 k hne
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm]
      have hfilt : (Finset.univ.erase i₀).filter (fun k : Fin 3 => k ≠ i₀ ∧ 0 < w k)
          = Finset.univ.filter (fun k : Fin 3 => k ≠ i₀ ∧ 0 < w k) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        tauto
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, hfilt]
    change ∑ k : Fin 3, w k ≤ 2; omega
  have hR_sum_le2 : ∀ y ∈ R, ∑ k : Fin 3, y k ≤ 2 := by
    intro y hyR
    set x := lift3 y
    have hx_base : DR P (F.coneRays τ₀ m_base) x = 0 := by rw [hm_base]; exact (hDR_lift y).1
    have hx_exp : ∀ k : Fin 3,
        y k = (e2 k : ℝ) + ∑ m ∈ Finset.univ.erase m_base, DR P (F.coneRays τ₀ m) x *
          ((D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ) - (e2 k : ℝ)) := by
      intro k
      rw [← (hDR_lift y).2 k, DR_expand_at_cone P τ₀ (F.coneRays σ (otherThree j0 k)) x,
        hτ₀_slacks k, ← Finset.add_sum_erase _ _ (Finset.mem_univ m_base), hx_base, mul_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [D_add, hτ₀_slacks k]; push_cast; ring
    have he2_sum : ∑ k : Fin 3, (e2 k : ℝ) = 2 := by
      dsimp only [e2]
      have hterm : ∀ k : Fin 3, ((if k = i₀ then (2 : ℤ) else 0 : ℤ) : ℝ)
          = if k = i₀ then (2 : ℝ) else 0 := fun k => by split_ifs <;> simp
      rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
    calc ∑ k : Fin 3, y k
        = (∑ k : Fin 3, (e2 k : ℝ)) +
          ∑ m ∈ Finset.univ.erase m_base, DR P (F.coneRays τ₀ m) x *
            ((∑ k : Fin 3, (D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ)) -
              ∑ k : Fin 3, (e2 k : ℝ)) := by
          simp_rw [hx_exp, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 2 + ∑ m ∈ Finset.univ.erase m_base, DR P (F.coneRays τ₀ m) x *
            ((∑ k : Fin 3, (D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ)) - 2) := by
          rw [he2_sum]
      _ ≤ 2 := by
          have hnonpos : ∑ m ∈ Finset.univ.erase m_base, DR P (F.coneRays τ₀ m) x *
              ((∑ k : Fin 3, (D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ)) - 2) ≤ 0 :=
            Finset.sum_nonpos fun m hm => by
              have hle_r : ∑ k : Fin 3,
                  (D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℝ) ≤ 2 := by
                have h := hstep_sum m (Finset.mem_erase.mp hm).1
                have hr : ((∑ k : Fin 3, D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ₀ + F.edgeStep τ₀ m) : ℤ) : ℝ) ≤ (2 : ℝ) := by
                  exact_mod_cast h
                simpa [Int.cast_sum] using hr
              exact mul_nonpos_of_nonneg_of_nonpos (mem_toSet_iff_DR.mp hyR _) (by linarith)
          linarith
  -- Deduce `P.edgeLength σ (otherThree j0 k) = 2` for ALL `k : Fin 3`!
  have hlen_all : ∀ k : Fin 3, P.edgeLength σ (otherThree j0 k) = 2 := by
    intro k
    obtain ⟨v, hvR, hv2⟩ := hR_reach k
    have hv_nn : ∀ m : Fin 3, 0 ≤ v m := fun m => by
      have : (0 : ℝ) ≤ (v m : ℝ) := by simpa [toReal] using hR_nonneg _ hvR m
      exact_mod_cast this
    have hv_sum : ∑ m : Fin 3, v m ≤ 2 := by
      have h := hR_sum_le2 (toReal v) hvR
      have : ((∑ m : Fin 3, v m : ℤ) : ℝ) ≤ (2 : ℝ) := by simpa [Int.cast_sum, toReal] using h
      exact_mod_cast this
    have hvk : v k = 2 := by
      have hle := Finset.single_le_sum (fun m _ => hv_nn m) (Finset.mem_univ k)
      omega
    have hv_eq : v = fun m => if m = k then 2 else 0 := by
      ext m
      by_cases hmk : m = k
      · subst hmk; simp [hvk]
      · simp only [hmk, ↓reduceIte]
        have hpair : v k + v m ≤ ∑ l : Fin 3, v l := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({k, m} : Finset (Fin 3))) fun l _ _ => hv_nn l
          rwa [Finset.sum_pair (Ne.symm hmk)] at hle
        have := hv_nn m; omega
    have hge : 2 ≤ P.edgeLength σ (otherThree j0 k) := by
      have hmem : InP P (chartPt P σ (fun j => if j = otherThree j0 k then 2 else 0)) := by
        rw [inP_iff, ← hlift_eq_chart v _ (by simp [(otherThree_ne j0 k).symm])
          (fun m => by
            rw [hv_eq]
            by_cases hm : m = k
            · subst hm; simp
            · have hne : otherThree j0 m ≠ otherThree j0 k := fun h => hm (otherThree_injective j0 h)
              simp [hm, hne])]
        exact hvR
      have hopp := hmem (oppRay F σ (otherThree j0 k))
      rw [D_oppRay_eq P σ (otherThree j0 k)] at hopp
      have hsum0 : ∑ l ∈ Finset.univ.erase (otherThree j0 k),
          (-E F (oppRay F σ (otherThree j0 k)) (F.edgeStep σ l)) *
            D P (F.coneRays σ l) (chartPt P σ (fun j => if j = otherThree j0 k then 2 else 0)) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          rw [D_chartPt_coneRay]; simp [(Finset.mem_erase.mp hl).1]
      rw [D_chartPt_coneRay, hsum0, add_zero] at hopp; simp at hopp; omega
    have hle : P.edgeLength σ (otherThree j0 k) ≤ 2 := by
      obtain ⟨m0, hm0⟩ := F.adj_shares σ (otherThree j0 k) j0 (otherThree_ne j0 k).symm
      have h0 : D P (F.coneRays σ j0) (P.vertex (F.adj σ (otherThree j0 k))) = 0 := by rw [← hm0, D_tight]
      let u : Fin 3 → ℤ := fun m => D P (F.coneRays σ (otherThree j0 m)) (P.vertex (F.adj σ (otherThree j0 k)))
      have huR : toReal u ∈ R := by
        show lift3 (toReal u) ∈ P.toSet
        rw [hlift_eq_chart u (fun j => D P (F.coneRays σ j) (P.vertex (F.adj σ (otherThree j0 k)))) h0 (fun _ => rfl),
          chartPt_coords]
        exact P.vertex_mem _
      have hu_sum : ∑ m : Fin 3, u m ≤ 2 := by
        have h := hR_sum_le2 (toReal u) huR
        have : ((∑ m : Fin 3, u m : ℤ) : ℝ) ≤ (2 : ℝ) := by simpa [Int.cast_sum, toReal] using h
        exact_mod_cast this
      have huk : u k = P.edgeLength σ (otherThree j0 k) := rfl
      have hle' := Finset.single_le_sum (fun m _ => InP.vert P (F.adj σ (otherThree j0 k)) (F.coneRays σ (otherThree j0 m))) (Finset.mem_univ k)
      change u k ≤ ∑ m : Fin 3, u m at hle'
      omega
    exact le_antisymm hle hge
  -- Identify the opposite facet ray `r_opp = oppRay F σ (otherThree j0 0)` and prove
  -- `E F r_opp (F.edgeStep σ (otherThree j0 k)) = 1` for ALL `k : Fin 3`!
  set r_opp := oppRay F σ (otherThree j0 0)
  have hE_opp_all : ∀ k : Fin 3, E F r_opp (F.edgeStep σ (otherThree j0 k)) = 1 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; exact E_oppRay_edgeStep F σ (otherThree j0 0)
    · -- Upper bound `E ≤ 1`: evaluate `0 ≤ D P r_opp` at `P.vertex (F.adj σ (otherThree j0 k))`.
      have hle1 : E F r_opp (F.edgeStep σ (otherThree j0 k)) ≤ 1 := by
        have hnn := InP.vert P (F.adj σ (otherThree j0 k)) r_opp
        rw [P.vertex_adj_eq, hlen_all k, D_add, E_smul, D_oppRay_eq_edgeLength, hlen_all 0] at hnn
        omega
      -- Lower bound `1 ≤ E`: at `τ = F.adj σ (otherThree j0 0)`, release `otherThree j0 k` by 1!
      have hge1 : 1 ≤ E F r_opp (F.edgeStep σ (otherThree j0 k)) := by
        set τ := F.adj σ (otherThree j0 0)
        have hne : otherThree j0 k ≠ otherThree j0 0 := fun h => hk0 (otherThree_injective j0 h)
        obtain ⟨mk, hmk⟩ := F.adj_shares σ (otherThree j0 0) (otherThree j0 k) hne
        obtain ⟨mb, hmb⟩ := F.adj_shares σ (otherThree j0 0) j0 (otherThree_ne j0 0).symm
        let wk := P.vertex τ + F.edgeStep τ mk
        have hmk_ne_mb : mk ≠ mb := fun e =>
          otherThree_ne j0 k (F.coneRays_injective σ (hmk.symm.trans (e ▸ hmb)))
        have hmk_ne_opp : mk ≠ oppIdx F σ (otherThree j0 0) := fun e =>
          oppRay_ne_coneRays F σ (otherThree j0 0) (otherThree j0 k) (by rw [← hmk, e]; rfl)
        have hwk_base : D P (F.coneRays σ j0) wk = 0 := by
          dsimp only [wk]; rw [← hmb, D_add, D_tight, zero_sub]; dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]; simp [hmk_ne_mb.symm]
        have hwk_opp : D P r_opp wk = 0 := by
          dsimp only [wk, r_opp, oppRay]; rw [D_add, D_tight, zero_sub]; dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]; simp [hmk_ne_opp.symm]
        have hwk_k : D P (F.coneRays σ (otherThree j0 k)) wk = 1 := by
          dsimp only [wk]; rw [← hmk, D_add, D_tight, zero_sub]; dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]; simp
        have hwk_other : ∀ m : Fin 3, m ≠ 0 → m ≠ k →
            D P (F.coneRays σ (otherThree j0 m)) wk = 0 := by
          intro m hm0 hmk'
          have hne0 : otherThree j0 m ≠ otherThree j0 0 := fun h => hm0 (otherThree_injective j0 h)
          obtain ⟨mm, hmm⟩ := F.adj_shares σ (otherThree j0 0) (otherThree j0 m) hne0
          have hne_mk : mm ≠ mk := fun e =>
            hmk' (otherThree_injective j0 (F.coneRays_injective σ (hmm.symm.trans (e ▸ hmk))))
          dsimp only [wk]; rw [← hmm, D_add, D_tight, zero_sub]; dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]; simp [hne_mk]
        -- Since `wk ∈ F3`, `s_0(wk) + s_k(wk) ≤ 2`, so `s_0(wk) ≤ 1`!
        let u : Fin 3 → ℤ := fun m => D P (F.coneRays σ (otherThree j0 m)) wk
        have huR : toReal u ∈ R := by
          show lift3 (toReal u) ∈ P.toSet
          rw [hlift_eq_chart u (fun j => D P (F.coneRays σ j) wk) hwk_base (fun _ => rfl), chartPt_coords]
          exact P.first_step_mem τ mk
        have hu_sum : ∑ m : Fin 3, u m ≤ 2 := by
          have h := hR_sum_le2 (toReal u) huR
          have : ((∑ m : Fin 3, u m : ℤ) : ℝ) ≤ (2 : ℝ) := by simpa [Int.cast_sum, toReal] using h
          exact_mod_cast this
        have hu0_le1 : u 0 ≤ 1 := by
          have hpair : u 0 + u k ≤ ∑ m : Fin 3, u m := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := u)
              (Finset.subset_univ ({0, k} : Finset (Fin 3)))
              (fun m _ _ => InP.step P τ mk (F.coneRays σ (otherThree j0 m)))
            rwa [Finset.sum_pair (Ne.symm hk0)] at hle
          have : u k = 1 := hwk_k
          omega
        have heq := D_oppRay_eq P σ (otherThree j0 0) wk
        rw [hwk_opp, hlen_all 0] at heq
        have hsum : ∑ l ∈ Finset.univ.erase (otherThree j0 0),
            (-E F r_opp (F.edgeStep σ l)) * D P (F.coneRays σ l) wk
            = -E F r_opp (F.edgeStep σ (otherThree j0 k)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
            hwk_k, mul_one]
          have hrest : ∑ l ∈ (Finset.univ.erase (otherThree j0 0)).erase (otherThree j0 k),
              (-E F r_opp (F.edgeStep σ l)) * D P (F.coneRays σ l) wk = 0 :=
            Finset.sum_eq_zero fun l hl => by
              have hlk := (Finset.mem_erase.mp hl).1
              have hl0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              rcases otherThree_exhaust j0 l with rfl | ⟨m, rfl⟩
              · rw [hwk_base, mul_zero]
              · have hm0 : m ≠ 0 := fun e => hl0 (congrArg _ e)
                have hmk' : m ≠ k := fun e => hlk (congrArg _ e)
                rw [hwk_other m hm0 hmk', mul_zero]
          linarith
        rw [hsum] at heq
        change (0 : ℤ) = 2 - u 0 + -E F r_opp (F.edgeStep σ (otherThree j0 k)) at heq
        omega
      exact le_antisymm hle1 hge1
  have hopp_all : ∀ k : Fin 3, r_opp = oppRay F σ (otherThree j0 k) := fun k => by
    refine eq_oppRay_of_tight_adj (L := P) (σ := σ) (j := otherThree j0 k) ?_ ?_
    · rw [D_oppRay_eq_edgeLength, hlen_all 0]; omega
    · rw [P.vertex_adj_eq, hlen_all k, D_add, E_smul, D_oppRay_eq_edgeLength, hlen_all 0,
        hE_opp_all k]; ring
  -- Now construct `SimplexFacet F`!
  let xRay : F.RayIdx := F.coneRays σ j0
  let yRay : Fin 4 → F.RayIdx := Fin.cases r_opp (fun k => F.coneRays σ (otherThree j0 k))
  let b : ℤ := -E F r_opp (F.edgeStep σ j0)
  have hray_sum : ∑ i : Fin 4, F.ray (yRay i) = b • F.ray xRay := by
    refine eq_of_intPairing_edgeStep σ fun l => ?_
    have hsum_pair : intPairing (∑ i : Fin 4, F.ray (yRay i)) (F.edgeStep σ l)
        = ∑ i : Fin 4, intPairing (F.ray (yRay i)) (F.edgeStep σ l) := by
      unfold intPairing; simp only [Finset.sum_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    have hsmul_pair : intPairing (b • F.ray xRay) (F.edgeStep σ l)
        = b * intPairing (F.ray xRay) (F.edgeStep σ l) := by
      unfold intPairing; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [hsum_pair, hsmul_pair, Fin.sum_univ_succ]
    simp only [yRay, Fin.cases_zero, Fin.cases_succ]
    rcases otherThree_exhaust j0 l with hl | ⟨k, rfl⟩
    · rw [hl]
      have h0 : ∑ m : Fin 3, intPairing (F.ray (F.coneRays σ (otherThree j0 m))) (F.edgeStep σ j0) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          rw [F.intPairing_coneRay_edgeStep, ite_eq_right (otherThree_ne j0 m)]
      rw [h0, add_zero]
      have hx := F.intPairing_coneRay_edgeStep σ j0 j0
      simp only [↓reduceIte] at hx
      change E F r_opp (F.edgeStep σ j0) = b * intPairing (F.ray (F.coneRays σ j0)) (F.edgeStep σ j0)
      rw [hx]; dsimp only [b]; ring
    · have h1 : ∑ m : Fin 3, intPairing (F.ray (F.coneRays σ (otherThree j0 m))) (F.edgeStep σ (otherThree j0 k)) = -1 := by
        have hterm : ∀ m : Fin 3,
            intPairing (F.ray (F.coneRays σ (otherThree j0 m))) (F.edgeStep σ (otherThree j0 k))
              = if m = k then -1 else 0 := fun m => by
          rw [F.intPairing_coneRay_edgeStep]
          by_cases hmk : m = k
          · subst hmk; simp
          · have hne : otherThree j0 m ≠ otherThree j0 k := fun h => hmk (otherThree_injective j0 h)
            simp [hmk, hne]
        rw [Finset.sum_congr rfl fun m _ => hterm m]; simp
      rw [h1]
      have hx : intPairing (F.ray xRay) (F.edgeStep σ (otherThree j0 k)) = 0 := by
        dsimp only [xRay]; rw [F.intPairing_coneRay_edgeStep, ite_eq_right (otherThree_ne j0 k).symm]
      rw [hx, mul_zero]
      have hE := hE_opp_all k
      unfold E at hE; omega
  let baseCone : Fin 4 → F.ConeIdx := Fin.cases σ (fun k => F.adj σ (otherThree j0 k))
  -- Build `basePerm j : Equiv.Perm (Fin 4)` sending `i ↦ slot of (if i = j then xRay else yRay i)`.
  have hslot_ex : ∀ j i : Fin 4, ∃ idx : Fin 4,
      F.coneRays (baseCone j) idx = if i = j then xRay else yRay i := by
    intro j i
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => exact ⟨j0, rfl⟩
      | succ k => exact ⟨otherThree j0 k, by simp [baseCone, yRay]⟩
    | succ k =>
      cases i using Fin.cases with
      | zero =>
        refine ⟨oppIdx F σ (otherThree j0 k), ?_⟩
        simp only [baseCone, Fin.cases_succ, (Fin.succ_ne_zero k).symm, ↓reduceIte, yRay, Fin.cases_zero]
        exact (hopp_all k).symm
      | succ m =>
        by_cases hmk : m = k
        · subst hmk
          obtain ⟨idx, hidx⟩ := F.adj_shares σ (otherThree j0 m) j0 (otherThree_ne j0 m).symm
          exact ⟨idx, by simp [baseCone, xRay, hidx]⟩
        · have hne : otherThree j0 m ≠ otherThree j0 k := fun h => hmk (otherThree_injective j0 h)
          obtain ⟨idx, hidx⟩ := F.adj_shares σ (otherThree j0 k) (otherThree j0 m) hne
          exact ⟨idx, by simp [baseCone, yRay, hmk, hidx]⟩
  choose slotFn hslotFn using hslot_ex
  have hslot_inj : ∀ j : Fin 4, Function.Injective (slotFn j) := by
    intro j a b hab
    have heq := (hslotFn j a).symm.trans ((congrArg (F.coneRays (baseCone j)) hab).trans (hslotFn j b))
    -- Note that `xRay, yRay 0, yRay 1, yRay 2, yRay 3` are pairwise distinct!
    have hy_ne_x : ∀ i : Fin 4, yRay i ≠ xRay := by
      intro i
      cases i using Fin.cases with
      | zero => exact (oppRay_ne_coneRays F σ (otherThree j0 0) j0).symm
      | succ k => exact fun h => otherThree_ne j0 k (F.coneRays_injective σ h)
    have hy_inj : Function.Injective yRay := by
      intro i1 i2 hi
      cases i1 using Fin.cases with
      | zero =>
        cases i2 using Fin.cases with
        | zero => rfl
        | succ k => exact absurd hi.symm (oppRay_ne_coneRays F σ (otherThree j0 0) (otherThree j0 k))
      | succ k1 =>
        cases i2 using Fin.cases with
        | zero => exact absurd hi (oppRay_ne_coneRays F σ (otherThree j0 0) (otherThree j0 k1))
        | succ k2 => exact congrArg Fin.succ (otherThree_injective j0 (F.coneRays_injective σ hi))
    by_cases haj : a = j <;> by_cases hbj : b = j
    · exact haj.trans hbj.symm
    · simp only [haj, hbj, ↓reduceIte] at heq; exact absurd heq.symm (hy_ne_x b)
    · simp only [haj, hbj, ↓reduceIte] at heq; exact absurd heq (hy_ne_x a)
    · simp only [haj, hbj, ↓reduceIte] at heq; exact hy_inj heq
  let basePerm : Fin 4 → Equiv.Perm (Fin 4) := fun j =>
    Equiv.ofBijective (slotFn j) (Finite.injective_iff_bijective.mp (hslot_inj j))
  have hy_not_mem : ∀ j (l : Fin 4), F.coneRays (baseCone j) l ≠ yRay j := by
    intro j l
    cases j using Fin.cases with
    | zero => exact oppRay_ne_coneRays F σ (otherThree j0 0) l
    | succ k => exact F.adj_not_mem σ (otherThree j0 k) l
  let sf : SimplexFacet F :=
    { xRay := xRay
      yRay := yRay
      b := b
      ray_sum := hray_sum
      baseCone := baseCone
      basePerm := basePerm
      baseCone_ray := fun j i => hslotFn j i
      yRay_not_mem := hy_not_mem }
  have haP : sf.a P = 2 := by
    have hms := sf.mass_sum P (P.vertex σ)
    have hx0 : D P sf.xRay (P.vertex σ) = 0 := D_tight P σ j0
    rw [hx0, mul_zero, add_zero, Fin.sum_univ_succ] at hms
    have hrest : ∑ k : Fin 3, D P (sf.yRay k.succ) (P.vertex σ) = 0 :=
      Finset.sum_eq_zero fun k _ => D_tight P σ (otherThree j0 k)
    rw [hrest, add_zero] at hms
    have h0 : D P (sf.yRay 0) (P.vertex σ) = 2 := by
      change D P r_opp (P.vertex σ) = 2
      rw [D_oppRay_eq_edgeLength, hlen_all 0]
    omega
  have haQ : 2 ≤ sf.a Q := by
    have hne01 : otherThree j0 0 ≠ otherThree j0 1 := fun h => by
      have := otherThree_injective j0 h; contradiction
    let q := Q.vertex σ + F.edgeStep σ (otherThree j0 0) + F.edgeStep σ (otherThree j0 1)
    have hqQ : InP Q q := (hNoMark (otherThree j0 0) (otherThree j0 1) hne01).2
    have hms := sf.mass_sum Q q
    have hqx : D Q sf.xRay q = 0 := by
      dsimp only [q]; rw [← chartPt_pair_eq Q σ hne01, D_chartPt_coneRay]
      simp [(otherThree_ne j0 0).symm, (otherThree_ne j0 1).symm]
    have hq1 : D Q (sf.yRay 1) q = 1 := by
      dsimp only [q]; rw [← chartPt_pair_eq Q σ hne01]
      change D Q (F.coneRays σ (otherThree j0 0)) _ = 1
      rw [D_chartPt_coneRay]; simp
    have hq2 : D Q (sf.yRay 2) q = 1 := by
      dsimp only [q]; rw [← chartPt_pair_eq Q σ hne01]
      change D Q (F.coneRays σ (otherThree j0 1)) _ = 1
      rw [D_chartPt_coneRay]; simp
    rw [hqx, mul_zero, add_zero, Fin.sum_univ_four] at hms
    have h0 := hqQ (sf.yRay 0)
    have h3 := hqQ (sf.yRay 3)
    omega
  exact ⟨sf, rfl, rfl, haP, haQ⟩

/-- **Appendix B.1 (Part 1, `2 Δ_3` tetrahedral facet):**
    Given `sf : SimplexFacet F` with `sf.baseCone 0 = σ`, `sf.a P = 2`, and `2 ≤ sf.a Q`,
    prove `Split P Q z ∨ UnmarkedBoxAt P Q z σ` using `two_planes_split_4d`, `hNarrow1`, full-layer
    splitting (`H_x = 1`), and `tetLen2` (`H_x ≥ 2`, via `one_step_common_receiver`). -/
theorem two_tet_box_or_split {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (σ : F.ConeIdx) (sf : SimplexFacet F) (hσ : sf.baseCone 0 = σ)
    (haP : sf.a P = 2) (haQ : 2 ≤ sf.a Q)
    (hNarrow1 : (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧
      ((∀ x, ∑ r ∈ M, D P r x = 2) ∨ (∀ x, ∑ r ∈ M, D Q r x = 2))) → Split P Q z) :
    Split P Q z ∨ UnmarkedBoxAt P Q z σ := by
  by_cases hb_neg2 : sf.b ≤ -2
  · -- Width 1 on `P`: `0 ≤ 2 + b * x` with `b ≤ -2` forces `x ≤ 1`.
    left
    refine two_planes_split_4d P Q P sf.xRay (twoPlanes4D_of_thin sf.xRay ?_) z hz
    rintro ⟨τ, hτ2⟩
    have hms := sf.mass_sum P (P.vertex τ)
    have hnn : 0 ≤ ∑ i : Fin 4, D P (sf.yRay i) (P.vertex τ) :=
      Finset.sum_nonneg fun i _ => InP.vert P τ (sf.yRay i)
    rw [haP] at hms; nlinarith
  · by_cases hb_neg1 : sf.b = -1
    · -- `x + ∑ y_i = 2` on `P` → `hNarrow1`!
      left
      let M : Finset F.RayIdx := insert sf.xRay (Finset.univ.image sf.yRay)
      have hx_not : sf.xRay ∉ Finset.univ.image sf.yRay := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact sf.yRay_ne_xRay i hi
      refine hNarrow1 ⟨M, ?_, Or.inl fun p => ?_⟩
      · rw [Finset.card_insert_of_notMem hx_not,
          Finset.card_image_of_injective _ sf.yRay_injective]
        simp
      · rw [Finset.sum_insert hx_not,
          Finset.sum_image (fun a _ b _ h => sf.yRay_injective h),
          sf.mass_sum P p, haP, hb_neg1]
        ring
    · by_cases hb_0 : sf.b = 0
      · -- `∑ y_i = 2` on `P` → `hNarrow1`!
        left
        refine hNarrow1 ⟨Finset.univ.image sf.yRay, ?_, Or.inl fun p => ?_⟩
        · rw [Finset.card_image_of_injective _ sf.yRay_injective]; simp
        · rw [Finset.sum_image (fun a _ b _ h => sf.yRay_injective h),
            sf.mass_sum P p, haP, hb_0]
          ring
      · -- Now `1 ≤ sf.b`!
        have hb : 1 ≤ sf.b := by omega
        by_cases hHx1 : D (P.add Q) sf.xRay z = 1
        · -- `H_x = 1`: split `(x_P, x_Q) = (1, 0)` using full first layer on `P` and base on `Q`.
          left
          have hmass_PQ : ∑ k : Fin 4, D (P.add Q) (sf.yRay k) z = sf.a P + sf.a Q + sf.b := by
            have hm := sf.mass_sum (P.add Q) z
            have ha_add : sf.a (P.add Q) = sf.a P + sf.a Q := by
              simp only [SimplexFacet.a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring
            rw [ha_add, hHx1, mul_one] at hm; exact hm
          obtain ⟨YP, hYP_bd, hYP_sum⟩ := greedy_int_alloc Finset.univ
            (fun k => D (P.add Q) (sf.yRay k) z) (fun k _ => hz (sf.yRay k))
            (sf.a P + sf.b) (by omega) (by omega)
          let YQ : Fin 4 → ℤ := fun k => D (P.add Q) (sf.yRay k) z - YP k
          have hYQ_sum : ∑ k : Fin 4, YQ k = sf.a Q := by
            dsimp only [YQ]; rw [Finset.sum_sub_distrib, hmass_PQ, hYP_sum]; ring
          have hreal : ∀ (L : SmoothPolytopeD F) (xL : ℤ) (YL : Fin 4 → ℤ),
              0 ≤ xL → xL ≤ 1 → (∀ k, 0 ≤ YL k) → ∑ k : Fin 4, YL k = sf.a L + sf.b * xL →
              ∃ p : Fin 4 → ℤ, InP L p ∧ D L sf.xRay p = xL ∧ ∀ k : Fin 4, D L (sf.yRay k) p = YL k := by
            intro L xL YL hx0 hx1 hY0 hYs
            refine sf.exists_int_of_real_slice L ?_
            have haL := sf.a_pos L 0
            have hYs_r : ∑ k : Fin 4, (YL k : ℝ) = (sf.a L : ℝ) + (sf.b : ℝ) * (xL : ℝ) := by
              have : ((∑ k : Fin 4, YL k : ℤ) : ℝ) = ((sf.a L + sf.b * xL : ℤ) : ℝ) := by exact_mod_cast hYs
              simpa [Int.cast_sum] using this
            have htot_r : (0 : ℝ) < (sf.a L : ℝ) + (sf.b : ℝ) * (xL : ℝ) := by
              have : (1 : ℤ) ≤ sf.a L + sf.b * xL := by nlinarith
              have : (1 : ℝ) ≤ (sf.a L : ℝ) + (sf.b : ℝ) * (xL : ℝ) := by exact_mod_cast this
              linarith
            exact sf.mem_full_layer L (by exact_mod_cast hx0)
              (fun k => by have := sf.axisLen_pos L k; exact_mod_cast (by omega : xL ≤ sf.axisLen L k))
              htot_r (fun k => (YL k : ℝ)) (fun k => by exact_mod_cast hY0 k) hYs_r
          obtain ⟨p, hpP, hpx, hpy⟩ := hreal P 1 YP zero_le_one le_rfl
            (fun k => (hYP_bd k (Finset.mem_univ k)).1) (by simpa using hYP_sum)
          obtain ⟨q, hqQ, hqx, hqy⟩ := hreal Q 0 YQ le_rfl zero_le_one
            (fun k => by dsimp only [YQ]; have := (hYP_bd k (Finset.mem_univ k)).2; omega)
            (by simpa using hYQ_sum)
          exact ⟨p, q, hpP, hqQ, eq_of_D_sf_eq sf (P.add Q)
            (by rw [D_add_pt', hpx, hqx, hHx1]; ring)
            (fun k _ => by rw [D_add_pt', hpy k, hqy k]; dsimp only [YQ]; ring)⟩
        · -- `H_x ≥ 2`: pick a common receiver `s ≠ 0` (or split if `xRay` has width 1 on `P` or `Q`)
          -- and place `tetLen2` at `σ = sf.baseCone 0`!
          have hHx2 : 2 ≤ D (P.add Q) sf.xRay z := by have := hpos sf.xRay; omega
          have hex_s : Split P Q z ∨
              ∃ s : Fin 4, s ≠ 0 ∧ ¬ sf.sameStopGroup P 1 0 s ∧ ¬ sf.sameStopGroup Q 1 0 s := by
            by_cases hPstop : sf.axisLen P 0 = 1
            · by_cases hP2 : Reaches4D P sf.xRay
              · obtain ⟨τ, hτ2⟩ := hP2
                obtain ⟨s, hs0, _, hcomm⟩ := sf.one_step_common_receiver P 0
                  (fun k => by rw [hPstop]; exact sf.axisLen_pos P k)
                  (by rw [hPstop, haP]; omega)
                  ⟨toReal (P.vertex τ), P.vertex_mem τ, by
                    rw [DR_toReal, hPstop]; exact_mod_cast (by omega : (1 : ℤ) < D P sf.xRay (P.vertex τ))⟩
                exact Or.inr ⟨s, hs0,
                  (hcomm P 1 zero_le_one (fun k => sf.axisLen_pos P k) (by omega)).1,
                  (hcomm Q 1 zero_le_one (fun k => sf.axisLen_pos Q k) (by omega)).1⟩
              · exact Or.inl (two_planes_split_4d P Q P sf.xRay (twoPlanes4D_of_thin _ hP2) z hz)
            · by_cases hQstop : sf.axisLen Q 0 = 1
              · by_cases hQ2 : Reaches4D Q sf.xRay
                · obtain ⟨τ, hτ2⟩ := hQ2
                  obtain ⟨s, hs0, _, hcomm⟩ := sf.one_step_common_receiver Q 0
                    (fun k => by rw [hQstop]; exact sf.axisLen_pos Q k)
                    (by rw [hQstop]; omega)
                    ⟨toReal (Q.vertex τ), Q.vertex_mem τ, by
                      rw [DR_toReal, hQstop]; exact_mod_cast (by omega : (1 : ℤ) < D Q sf.xRay (Q.vertex τ))⟩
                  exact Or.inr ⟨s, hs0,
                    (hcomm P 1 zero_le_one (fun k => sf.axisLen_pos P k) (by omega)).1,
                    (hcomm Q 1 zero_le_one (fun k => sf.axisLen_pos Q k) (by omega)).1⟩
                · exact Or.inl (two_planes_split_4d P Q Q sf.xRay (twoPlanes4D_of_thin _ hQ2) z hz)
              · refine Or.inr ⟨1, by decide, ?_, ?_⟩
                · rintro (h | ⟨h1, _, _⟩)
                  · exact absurd h (by decide)
                  · exact hPstop h1
                · rintro (h | ⟨h1, _, _⟩)
                  · exact absurd h (by decide)
                  · exact hQstop h1
          rcases hex_s with hsp | ⟨s, hs0, hdiffP, hdiffQ⟩
          · exact Or.inl hsp
          · right
            -- Pick the other two nonzero labels `i, j` in `{1, 2, 3} \ {s}`.
            have hex_ij : ∃ i j : Fin 4,
                i ≠ 0 ∧ j ≠ 0 ∧ s ≠ i ∧ s ≠ j ∧ i ≠ j := by
              fin_cases s
              · exact (hs0 rfl).elim
              · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
            obtain ⟨i, j, hi0, hj0, hsi, hsj, hij⟩ := hex_ij
            subst hσ
            let π : Fin 4 ≃ Fin 4 := equivOfFour (sf.xIdx 0) (sf.basePerm 0 s)
              (sf.basePerm 0 i) (sf.basePerm 0 j)
              (fun e => hs0.symm ((sf.basePerm 0).injective e))
              (fun e => hi0.symm ((sf.basePerm 0).injective e))
              (fun e => hj0.symm ((sf.basePerm 0).injective e))
              (fun e => hsi ((sf.basePerm 0).injective e))
              (fun e => hsj ((sf.basePerm 0).injective e))
              (fun e => hij ((sf.basePerm 0).injective e))
            have hπ0 : F.coneRays (sf.baseCone 0) (π 0) = sf.xRay := by simp [π]
            have hπ1 : F.coneRays (sf.baseCone 0) (π 1) = sf.yRay s := by
              simpa [π] using sf.coneRays_yIdx 0 s hs0
            have hπ2 : F.coneRays (sf.baseCone 0) (π 2) = sf.yRay i := by
              simpa [π] using sf.coneRays_yIdx 0 i hi0
            have hπ3 : F.coneRays (sf.baseCone 0) (π 3) = sf.yRay j := by
              simpa [π] using sf.coneRays_yIdx 0 j hj0
            have hside : ∀ (L : SmoothPolytopeD F), 2 ≤ sf.a L → ¬ sf.sameStopGroup L 1 0 s →
                ∀ S : Finset (Fin 4),
                  InP L (chartPt L (sf.baseCone 0) (fun m => tetLen2.pCorner S (π.symm m))) := by
              intro L haL hdiffL S
              set c := tetLen2.pCorner S
              have htc := tetLen2_corners S
              change 0 ≤ c 0 ∧ c 0 ≤ 2 ∧ (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧
                (c 3 = 0 ∨ c 3 = 1) ∧ c 1 ≤ c 0 ∧ c 0 ≤ c 1 + 1 at htc
              obtain ⟨hx0, hx2, hc1, hc2, hc3, h1le, hle1⟩ := htc
              let Y : Fin 4 → ℤ := fun r =>
                if r = s then c 1 else if r = i then c 2 else if r = j then c 3
                else sf.a L + sf.b * c 0 - c 1 - c 2 - c 3
              have hY_sum : ∑ r : Fin 4, Y r = sf.a L + sf.b * c 0 := by
                have hcard : ({0, s, i, j} : Finset (Fin 4)).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [hs0.symm, hi0.symm, hj0.symm]),
                    Finset.card_insert_of_notMem (by simp [hsi, hsj]),
                    Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton]
                have huniv : (Finset.univ : Finset (Fin 4)) = {0, s, i, j} :=
                  (Finset.eq_univ_of_card _ (by simpa using hcard)).symm
                rw [huniv, Finset.sum_insert (by simp [hs0.symm, hi0.symm, hj0.symm]),
                  Finset.sum_insert (by simp [hsi, hsj]),
                  Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
                dsimp only [Y]
                simp [hs0.symm, hi0.symm, hj0.symm, hsi.symm, hsj.symm, hij.symm]
                ring
              have hY0 : ∀ r : Fin 4, 0 ≤ Y r := fun r => by
                dsimp only [Y]; split_ifs
                · omega
                · omega
                · omega
                · rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with h | h | h <;> rw [h] <;> omega
              have hreal : ∃ pt ∈ L.toSet, DR L sf.xRay pt = (c 0 : ℝ) ∧
                  ∀ r : Fin 4, DR L (sf.yRay r) pt = (Y r : ℝ) := by
                have hY_sum_r : ∑ r : Fin 4, (Y r : ℝ) = (sf.a L : ℝ) + (sf.b : ℝ) * (c 0 : ℝ) := by
                  have : ((∑ r : Fin 4, Y r : ℤ) : ℝ) = ((sf.a L + sf.b * c 0 : ℤ) : ℝ) := by
                    exact_mod_cast hY_sum
                  simpa [Int.cast_sum] using this
                rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with hc0 | hc0 | hc0
                · rw [hc0] at hY_sum_r ⊢; simp only [Int.cast_zero] at hY_sum_r ⊢
                  exact sf.mem_full_layer L le_rfl
                    (fun k => by have := sf.axisLen_pos L k; exact_mod_cast (by omega : (0 : ℤ) ≤ sf.axisLen L k))
                    (by have : (2 : ℝ) ≤ (sf.a L : ℝ) := (by exact_mod_cast haL)
                        linarith)
                    (fun r => (Y r : ℝ)) (fun r => by exact_mod_cast hY0 r) hY_sum_r
                · rw [hc0] at hY_sum_r ⊢; simp only [Int.cast_one] at hY_sum_r ⊢
                  exact sf.mem_full_layer L zero_le_one
                    (fun k => by exact_mod_cast sf.axisLen_pos L k)
                    (by have : (3 : ℤ) ≤ sf.a L + sf.b := by omega
                        have : (3 : ℝ) ≤ (sf.a L : ℝ) + (sf.b : ℝ) := by exact_mod_cast this
                        linarith)
                    (fun r => (Y r : ℝ)) (fun r => by exact_mod_cast hY0 r) hY_sum_r
                · have hY0_ge1 : (1 : ℝ) ≤ (Y 0 : ℝ) := by
                    have : 1 ≤ Y 0 := by
                      dsimp only [Y]; simp only [hs0.symm, hi0.symm, hj0.symm, ↓reduceIte]; rw [hc0]; omega
                    exact_mod_cast this
                  have hYs_ge1 : (1 : ℝ) ≤ (Y s : ℝ) := by
                    have : 1 ≤ Y s := by dsimp only [Y]; simp only [↓reduceIte]; omega
                    exact_mod_cast this
                  obtain ⟨pt, hptL, hptx, hpty⟩ := sf.one_step_transfer L 1 zero_le_one
                    (fun k => sf.axisLen_pos L k) (by omega)
                    (fun r => (Y r : ℝ)) (fun r => by exact_mod_cast hY0 r)
                    (by rw [hc0] at hY_sum_r; norm_num at hY_sum_r ⊢; linarith)
                    hY0_ge1 hYs_ge1 hdiffL
                  exact ⟨pt, hptL, by rw [hc0]; norm_num at hptx ⊢; linarith, hpty⟩
              obtain ⟨pt, hptL, hptx, hpty⟩ := hreal
              have hcoords : ∀ m : Fin 4, DR L (F.coneRays (sf.baseCone 0) m) pt = (c (π.symm m) : ℝ) := by
                intro m
                obtain ⟨k, rfl⟩ := π.surjective m
                simp only [Equiv.symm_apply_apply]
                match k with
                | 0 => rw [hπ0]; exact hptx
                | 1 => rw [hπ1, hpty s]; simp [Y]
                | 2 => rw [hπ2, hpty i]; simp [Y, hsi.symm]
                | 3 => rw [hπ3, hpty j]; simp [Y, hsj.symm, hij.symm]
              exact (inP_of_mem_toSet_int_slacks hptL (fun m => c (π.symm m)) hcoords).2
            refine ⟨tetLen2, π, hside P (by omega) hdiffP, fun S => ?_, fun k => ?_⟩
            · simpa [BoxTemplate4.qCorner, BoxTemplate4.pCorner, tetLen2] using hside Q haQ hdiffQ S
            · fin_cases k
              · change 2 ≤ D (P.add Q) (F.coneRays (sf.baseCone 0) (π 0)) z
                rw [hπ0]; exact hHx2
              · change 1 ≤ D (P.add Q) (F.coneRays (sf.baseCone 0) (π 1)) z; exact hpos _
              · change 1 ≤ D (P.add Q) (F.coneRays (sf.baseCone 0) (π 2)) z; exact hpos _
              · change 1 ≤ D (P.add Q) (F.coneRays (sf.baseCone 0) (π 3)) z; exact hpos _

end TwoTet

/-! ### 5. Appendix B.1 (Part 2): Triangular Prism Facet -/

section TriangularPrism

/-- A 4D triangular-prism facet `t = 0` with marked end `x = 0` (`nearCone 0..2`), far end
    `w = 0` (`farCone 0..2`), three mass rays `yRay 0..2`, and common-fan ray identities
    `w + x = p t` and `∑ y_i = b x + c t`. -/
structure TriangularPrism4 (F : SmoothFanD 4) where
  tRay : F.RayIdx
  xRay : F.RayIdx
  wRay : F.RayIdx
  yRay : Fin 3 → F.RayIdx
  p : ℤ
  b : ℤ
  c : ℤ
  wx_ray_sum : F.ray wRay + F.ray xRay = p • F.ray tRay
  y_ray_sum : ∑ i : Fin 3, F.ray (yRay i) = b • F.ray xRay + c • F.ray tRay
  nearCone : Fin 3 → F.ConeIdx
  nearTSlot : Fin 3 → Fin 4
  nearXSlot : Fin 3 → Fin 4
  nearYSlot : Fin 3 → Fin 3 → Fin 4
  near_t : ∀ i : Fin 3, F.coneRays (nearCone i) (nearTSlot i) = tRay
  near_x : ∀ i : Fin 3, F.coneRays (nearCone i) (nearXSlot i) = xRay
  near_y : ∀ i k : Fin 3, k ≠ i → F.coneRays (nearCone i) (nearYSlot i k) = yRay k
  near_y_not : ∀ i : Fin 3, ∀ l : Fin 4, F.coneRays (nearCone i) l ≠ yRay i
  farCone : Fin 3 → F.ConeIdx
  farTSlot : Fin 3 → Fin 4
  farWSlot : Fin 3 → Fin 4
  farYSlot : Fin 3 → Fin 3 → Fin 4
  far_t : ∀ i : Fin 3, F.coneRays (farCone i) (farTSlot i) = tRay
  far_w : ∀ i : Fin 3, F.coneRays (farCone i) (farWSlot i) = wRay
  far_y : ∀ i k : Fin 3, k ≠ i → F.coneRays (farCone i) (farYSlot i k) = yRay k
  far_y_not : ∀ i : Fin 3, ∀ l : Fin 4, F.coneRays (farCone i) l ≠ yRay i
  w_ne_x : wRay ≠ xRay
  w_ne_t : wRay ≠ tRay
  x_ne_t : xRay ≠ tRay

namespace TriangularPrism4

variable {F : SmoothFanD 4}

lemma yRay_injective (tp : TriangularPrism4 F) : Function.Injective tp.yRay := by
  intro i j hij
  by_contra hne
  exact tp.far_y_not j (tp.farYSlot j i) (by rw [tp.far_y j i hne, hij])

lemma yRay_ne_t (tp : TriangularPrism4 F) (i : Fin 3) : tp.yRay i ≠ tp.tRay :=
  fun h => tp.far_y_not i (tp.farTSlot i) (by rw [tp.far_t i, h])

lemma yRay_ne_w (tp : TriangularPrism4 F) (i : Fin 3) : tp.yRay i ≠ tp.wRay :=
  fun h => tp.far_y_not i (tp.farWSlot i) (by rw [tp.far_w i, h])

lemma yRay_ne_x (tp : TriangularPrism4 F) (i : Fin 3) : tp.yRay i ≠ tp.xRay :=
  fun h => tp.near_y_not i (tp.nearXSlot i) (by rw [tp.near_x i, h])

lemma farTSlot_ne_farWSlot (tp : TriangularPrism4 F) (i : Fin 3) :
    tp.farTSlot i ≠ tp.farWSlot i := fun h =>
  tp.w_ne_t ((tp.far_w i).symm.trans ((congrArg _ h.symm).trans (tp.far_t i)))

lemma farTSlot_ne_farYSlot (tp : TriangularPrism4 F) {i k : Fin 3} (hki : k ≠ i) :
    tp.farTSlot i ≠ tp.farYSlot i k := fun h =>
  tp.yRay_ne_t k ((tp.far_y i k hki).symm.trans ((congrArg _ h.symm).trans (tp.far_t i)))

lemma farWSlot_ne_farYSlot (tp : TriangularPrism4 F) {i k : Fin 3} (hki : k ≠ i) :
    tp.farWSlot i ≠ tp.farYSlot i k := fun h =>
  tp.yRay_ne_w k ((tp.far_y i k hki).symm.trans ((congrArg _ h.symm).trans (tp.far_w i)))

lemma farYSlot_ne_farYSlot (tp : TriangularPrism4 F) {i k1 k2 : Fin 3}
    (hk1 : k1 ≠ i) (hk2 : k2 ≠ i) (h12 : k1 ≠ k2) :
    tp.farYSlot i k1 ≠ tp.farYSlot i k2 := fun h =>
  h12 (tp.yRay_injective ((tp.far_y i k1 hk1).symm.trans ((congrArg _ h).trans (tp.far_y i k2 hk2))))

lemma nearTSlot_ne_nearXSlot (tp : TriangularPrism4 F) (i : Fin 3) :
    tp.nearTSlot i ≠ tp.nearXSlot i := fun h =>
  tp.x_ne_t ((tp.near_x i).symm.trans ((congrArg _ h.symm).trans (tp.near_t i)))

lemma nearTSlot_ne_nearYSlot (tp : TriangularPrism4 F) {i k : Fin 3} (hki : k ≠ i) :
    tp.nearTSlot i ≠ tp.nearYSlot i k := fun h =>
  tp.yRay_ne_t k ((tp.near_y i k hki).symm.trans ((congrArg _ h.symm).trans (tp.near_t i)))

lemma nearXSlot_ne_nearYSlot (tp : TriangularPrism4 F) {i k : Fin 3} (hki : k ≠ i) :
    tp.nearXSlot i ≠ tp.nearYSlot i k := fun h =>
  tp.yRay_ne_x k ((tp.near_y i k hki).symm.trans ((congrArg _ h.symm).trans (tp.near_x i)))

lemma nearYSlot_ne_nearYSlot (tp : TriangularPrism4 F) {i k1 k2 : Fin 3}
    (hk1 : k1 ≠ i) (hk2 : k2 ≠ i) (h12 : k1 ≠ k2) :
    tp.nearYSlot i k1 ≠ tp.nearYSlot i k2 := fun h =>
  h12 (tp.yRay_injective ((tp.near_y i k1 hk1).symm.trans ((congrArg _ h).trans (tp.near_y i k2 hk2))))

/-- Prism length `A_L = h_L(w) + h_L(x) - p * h_L(t)` on `L`. -/
def A (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) : ℤ :=
  L.h tp.wRay + L.h tp.xRay - tp.p * L.h tp.tRay

/-- Marked end-triangle length `a_L = ∑ h_L(y_i) - b * h_L(x) - c * h_L(t)` on `L`. -/
def a (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) : ℤ :=
  (∑ i : Fin 3, L.h (tp.yRay i)) - tp.b * L.h tp.xRay - tp.c * L.h tp.tRay

lemma A_add (tp : TriangularPrism4 F) (P Q : SmoothPolytopeD F) :
    tp.A (P.add Q) = tp.A P + tp.A Q := by
  simp only [A, SmoothPolytopeD.add]; ring

lemma a_add (tp : TriangularPrism4 F) (P Q : SmoothPolytopeD F) :
    tp.a (P.add Q) = tp.a P + tp.a Q := by
  simp only [a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring

lemma wx_sum (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (q : Fin 4 → ℤ) :
    D L tp.wRay q + D L tp.xRay q = tp.A L + tp.p * D L tp.tRay q := by
  unfold D A
  have hpair : intPairing (F.ray tp.wRay) q + intPairing (F.ray tp.xRay) q
      = tp.p * intPairing (F.ray tp.tRay) q := by
    unfold intPairing
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrFun tp.wx_ray_sum k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [← add_mul, hk, mul_assoc]
  linarith

lemma wx_sum_real (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (q : Fin 4 → ℝ) :
    DR L tp.wRay q + DR L tp.xRay q = (tp.A L : ℝ) + (tp.p : ℝ) * DR L tp.tRay q := by
  unfold DR A
  have hpair : pairing (toReal (F.ray tp.wRay)) q + pairing (toReal (F.ray tp.xRay)) q
      = (tp.p : ℝ) * pairing (toReal (F.ray tp.tRay)) q := by
    rw [← pairing_add_left, ← toReal_add, tp.wx_ray_sum, toReal_smul, pairing_smul_left]
  push_cast; linarith

lemma y_sum (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (q : Fin 4 → ℤ) :
    ∑ i : Fin 3, D L (tp.yRay i) q = tp.a L + tp.b * D L tp.xRay q + tp.c * D L tp.tRay q := by
  unfold D a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin 3, intPairing (F.ray (tp.yRay i)) q
      = tp.b * intPairing (F.ray tp.xRay) q + tp.c * intPairing (F.ray tp.tRay) q := by
    unfold intPairing
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    have hk := congrFun tp.y_ray_sum k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk]; ring
  linarith

lemma y_sum_real (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (q : Fin 4 → ℝ) :
    ∑ i : Fin 3, DR L (tp.yRay i) q =
      (tp.a L : ℝ) + (tp.b : ℝ) * DR L tp.xRay q + (tp.c : ℝ) * DR L tp.tRay q := by
  unfold DR a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin 3, pairing (toReal (F.ray (tp.yRay i))) q
      = (tp.b : ℝ) * pairing (toReal (F.ray tp.xRay)) q +
        (tp.c : ℝ) * pairing (toReal (F.ray tp.tRay)) q := by
    rw [← pairing_sum_left, ← toReal_sum, tp.y_ray_sum, toReal_add, toReal_smul, toReal_smul,
      pairing_add_left, pairing_smul_left, pairing_smul_left]
  push_cast; linarith

/-- Exhaust the 4 slots of `farCone i` as `{farTSlot i, farWSlot i, farYSlot i k1, farYSlot i k2}`. -/
lemma farCone_slot_exhaust (tp : TriangularPrism4 F) (hi : Fin 3) (l : Fin 4) :
    l = tp.farTSlot hi ∨ l = tp.farWSlot hi ∨ ∃ k : Fin 3, k ≠ hi ∧ l = tp.farYSlot hi k := by
  let k1 : Fin 3 := hi.succAbove 0
  let k2 : Fin 3 := hi.succAbove 1
  have hk1 : k1 ≠ hi := Fin.succAbove_ne hi 0
  have hk2 : k2 ≠ hi := Fin.succAbove_ne hi 1
  have h12 : k1 ≠ k2 := fun h => by have := Fin.succAbove_right_injective h; contradiction
  let S : Finset (Fin 4) := {tp.farTSlot hi, tp.farWSlot hi, tp.farYSlot hi k1, tp.farYSlot hi k2}
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [tp.farYSlot_ne_farYSlot hk1 hk2 h12]
    · simp [tp.farWSlot_ne_farYSlot hk1, tp.farWSlot_ne_farYSlot hk2]
    · simp [tp.farTSlot_ne_farWSlot hi, tp.farTSlot_ne_farYSlot hk1, tp.farTSlot_ne_farYSlot hk2]
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  have hmem : l ∈ S := by rw [huniv]; exact Finset.mem_univ l
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨k1, hk1, rfl⟩)
  · exact Or.inr (Or.inr ⟨k2, hk2, rfl⟩)

/-- Exhaust the 4 slots of `nearCone i` as `{nearTSlot i, nearXSlot i, nearYSlot i k1, nearYSlot i k2}`. -/
lemma nearCone_slot_exhaust (tp : TriangularPrism4 F) (hi : Fin 3) (l : Fin 4) :
    l = tp.nearTSlot hi ∨ l = tp.nearXSlot hi ∨ ∃ k : Fin 3, k ≠ hi ∧ l = tp.nearYSlot hi k := by
  let k1 : Fin 3 := hi.succAbove 0
  let k2 : Fin 3 := hi.succAbove 1
  have hk1 : k1 ≠ hi := Fin.succAbove_ne hi 0
  have hk2 : k2 ≠ hi := Fin.succAbove_ne hi 1
  have h12 : k1 ≠ k2 := fun h => by have := Fin.succAbove_right_injective h; contradiction
  let S : Finset (Fin 4) := {tp.nearTSlot hi, tp.nearXSlot hi, tp.nearYSlot hi k1, tp.nearYSlot hi k2}
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [tp.nearYSlot_ne_nearYSlot hk1 hk2 h12]
    · simp [tp.nearXSlot_ne_nearYSlot hk1, tp.nearXSlot_ne_nearYSlot hk2]
    · simp [tp.nearTSlot_ne_nearXSlot hi, tp.nearTSlot_ne_nearYSlot hk1, tp.nearTSlot_ne_nearYSlot hk2]
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  have hmem : l ∈ S := by rw [huniv]; exact Finset.mem_univ l
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨k1, hk1, rfl⟩)
  · exact Or.inr (Or.inr ⟨k2, hk2, rfl⟩)

lemma A_pos (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) : 1 ≤ tp.A L := by
  have hx_not : ∀ l : Fin 4, F.coneRays (tp.farCone 0) l ≠ tp.xRay := by
    intro l
    rcases tp.farCone_slot_exhaust 0 l with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [tp.far_t 0]; exact tp.x_ne_t.symm
    · rw [tp.far_w 0]; exact tp.w_ne_x
    · rw [tp.far_y 0 k hk]; exact tp.yRay_ne_x k
  have hlt := L.vertex_strict (tp.farCone 0) tp.xRay hx_not
  have hwx := tp.wx_sum L (L.vertex (tp.farCone 0))
  have hw0 : D L tp.wRay (L.vertex (tp.farCone 0)) = 0 := by rw [← tp.far_w 0, D_tight]
  have ht0 : D L tp.tRay (L.vertex (tp.farCone 0)) = 0 := by rw [← tp.far_t 0, D_tight]
  rw [hw0, ht0, zero_add, mul_zero, add_zero] at hwx
  unfold D at hwx; omega

lemma a_pos (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) : 1 ≤ tp.a L := by
  have hlt := L.vertex_strict (tp.nearCone 0) (tp.yRay 0) (tp.near_y_not 0)
  have hy := tp.y_sum L (L.vertex (tp.nearCone 0))
  have hx0 : D L tp.xRay (L.vertex (tp.nearCone 0)) = 0 := by rw [← tp.near_x 0, D_tight]
  have ht0 : D L tp.tRay (L.vertex (tp.nearCone 0)) = 0 := by rw [← tp.near_t 0, D_tight]
  have hy1 : D L (tp.yRay 1) (L.vertex (tp.nearCone 0)) = 0 := by
    rw [← tp.near_y 0 1 (by decide), D_tight]
  have hy2 : D L (tp.yRay 2) (L.vertex (tp.nearCone 0)) = 0 := by
    rw [← tp.near_y 0 2 (by decide), D_tight]
  rw [Fin.sum_univ_three, hy1, hy2, hx0, ht0] at hy
  unfold D at hy; omega

/-- Matching integer slacks on `(tRay, wRay, yRay 1, yRay 2)` uniquely identifies a point in `ℤ^4`. -/
lemma eq_of_D_prism_eq (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) {p q : Fin 4 → ℤ}
    (ht : D L tp.tRay p = D L tp.tRay q) (hw : D L tp.wRay p = D L tp.wRay q)
    (hy1 : D L (tp.yRay 1) p = D L (tp.yRay 1) q) (hy2 : D L (tp.yRay 2) p = D L (tp.yRay 2) q) :
    p = q := by
  rw [← chartPt_coords L (tp.farCone 0) p, ← chartPt_coords L (tp.farCone 0) q]
  congr 1; funext l
  rcases tp.farCone_slot_exhaust 0 l with rfl | rfl | ⟨k, hk, rfl⟩
  · rw [tp.far_t 0]; exact ht
  · rw [tp.far_w 0]; exact hw
  · rw [tp.far_y 0 k hk]
    match k with
    | 0 => exact (hk rfl).elim
    | 1 => exact hy1
    | 2 => exact hy2

/-- Lift a real point in `L.toSet` with integer `(w, t, y_1, y_2)` slacks to `InP L`! -/
lemma exists_int_of_prism_slice (tp : TriangularPrism4 F) (L : SmoothPolytopeD F)
    {w t y1 y2 : ℤ}
    (hreal : ∃ pt ∈ L.toSet, DR L tp.wRay pt = (w : ℝ) ∧ DR L tp.tRay pt = (t : ℝ) ∧
      DR L (tp.yRay 1) pt = (y1 : ℝ) ∧ DR L (tp.yRay 2) pt = (y2 : ℝ)) :
    ∃ p : Fin 4 → ℤ, InP L p ∧ D L tp.wRay p = w ∧ D L tp.tRay p = t ∧
      D L (tp.yRay 1) p = y1 ∧ D L (tp.yRay 2) p = y2 := by
  obtain ⟨pt, hptL, hptw, hptt, hpty1, hpty2⟩ := hreal
  let coords : Fin 4 → ℤ := fun l =>
    if l = tp.farWSlot 0 then w else if l = tp.farTSlot 0 then t
    else if l = tp.farYSlot 0 1 then y1 else y2
  have hcoords : ∀ l : Fin 4, DR L (F.coneRays (tp.farCone 0) l) pt = (coords l : ℝ) := by
    intro l
    rcases tp.farCone_slot_exhaust 0 l with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [tp.far_t 0, hptt]
      dsimp only [coords]; rw [ite_eq_right (tp.farTSlot_ne_farWSlot 0), ite_eq_left rfl]
    · rw [tp.far_w 0, hptw]; dsimp only [coords]; rw [ite_eq_left rfl]
    · rw [tp.far_y 0 k hk]
      match k with
      | 0 => exact (hk rfl).elim
      | 1 =>
        rw [hpty1]; dsimp only [coords]
        rw [ite_eq_right (tp.farWSlot_ne_farYSlot (by decide)).symm,
          ite_eq_right (tp.farTSlot_ne_farYSlot (by decide)).symm, ite_eq_left rfl]
      | 2 =>
        rw [hpty2]; dsimp only [coords]
        rw [ite_eq_right (tp.farWSlot_ne_farYSlot (by decide)).symm,
          ite_eq_right (tp.farTSlot_ne_farYSlot (by decide)).symm,
          ite_eq_right (tp.farYSlot_ne_farYSlot (by decide) (by decide) (by decide)).symm]
  obtain ⟨heq, hinP⟩ := inP_of_mem_toSet_int_slacks hptL coords hcoords
  refine ⟨chartPt L (tp.farCone 0) coords, hinP, ?_, ?_, ?_, ?_⟩
  · have h : (D L tp.wRay (chartPt L (tp.farCone 0) coords) : ℝ) = (w : ℝ) := by
      rw [← DR_toReal, heq, hptw]
    exact_mod_cast h
  · have h : (D L tp.tRay (chartPt L (tp.farCone 0) coords) : ℝ) = (t : ℝ) := by
      rw [← DR_toReal, heq, hptt]
    exact_mod_cast h
  · have h : (D L (tp.yRay 1) (chartPt L (tp.farCone 0) coords) : ℝ) = (y1 : ℝ) := by
      rw [← DR_toReal, heq, hpty1]
    exact_mod_cast h
  · have h : (D L (tp.yRay 2) (chartPt L (tp.farCone 0) coords) : ℝ) = (y2 : ℝ) := by
      rw [← DR_toReal, heq, hpty2]
    exact_mod_cast h

/-- **Full prism strip at `t ∈ {0, 1}`** (allowing the degenerate lifted triangle `a_L + c = 0`
    at `x = 0, t = 1`!): for `t ∈ {0, 1}`, every `0 ≤ x ≤ A_L + p*t` and nonnegative `y : Fin 3 → ℝ`
    summing to `a_L + b*x + c*t` occurs in `L.toSet`! -/
lemma strip_mem (tp : TriangularPrism4 F) (L : SmoothPolytopeD F)
    (hp : 1 ≤ tp.p) (_hb : 1 ≤ tp.b) (_hc : -1 ≤ tp.c)
    {t : ℤ} (ht01 : t = 0 ∨ t = 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hxle : x ≤ (tp.A L : ℝ) + (tp.p : ℝ) * (t : ℝ))
    (y : Fin 3 → ℝ) (hy0 : ∀ i : Fin 3, 0 ≤ y i)
    (hysum : ∑ i : Fin 3, y i = (tp.a L : ℝ) + (tp.b : ℝ) * x + (tp.c : ℝ) * (t : ℝ)) :
    ∃ pt ∈ L.toSet, DR L tp.xRay pt = x ∧ DR L tp.tRay pt = (t : ℝ) ∧
      ∀ i : Fin 3, DR L (tp.yRay i) pt = y i := by
  have hAL := tp.A_pos L
  have haL := tp.a_pos L
  -- Lifted near vertex `p_near i` at `(x = 0, t)` and lifted far vertex `p_far i` at `(x = A_L + p*t, t)`.
  let pNear : Fin 3 → Fin 4 → ℝ := fun i =>
    toReal (L.vertex (tp.nearCone i) + t • F.edgeStep (tp.nearCone i) (tp.nearTSlot i))
  let pFar : Fin 3 → Fin 4 → ℝ := fun i =>
    toReal (L.vertex (tp.farCone i) + t • F.edgeStep (tp.farCone i) (tp.farTSlot i))
  have hpNear_mem : ∀ i : Fin 3, pNear i ∈ L.toSet := fun i => by
    dsimp only [pNear]; rcases ht01 with rfl | rfl
    · simpa using L.vertex_mem (tp.nearCone i)
    · simpa using L.first_step_mem (tp.nearCone i) (tp.nearTSlot i)
  have hpFar_mem : ∀ i : Fin 3, pFar i ∈ L.toSet := fun i => by
    dsimp only [pFar]; rcases ht01 with rfl | rfl
    · simpa using L.vertex_mem (tp.farCone i)
    · simpa using L.first_step_mem (tp.farCone i) (tp.farTSlot i)
  have hpNear_t : ∀ i : Fin 3, DR L tp.tRay (pNear i) = (t : ℝ) := fun i => by
    dsimp only [pNear]; rw [DR_toReal, ← tp.near_t i, D_add, D_tight, E_smul]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
  have hpNear_x : ∀ i : Fin 3, DR L tp.xRay (pNear i) = 0 := fun i => by
    dsimp only [pNear]; rw [DR_toReal, ← tp.near_x i, D_add, D_tight, E_smul]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.nearTSlot_ne_nearXSlot i).symm]; simp
  have hpNear_y_ne : ∀ i k : Fin 3, k ≠ i → DR L (tp.yRay k) (pNear i) = 0 := fun i k hki => by
    dsimp only [pNear]; rw [DR_toReal, ← tp.near_y i k hki, D_add, D_tight, E_smul]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.nearTSlot_ne_nearYSlot hki).symm]; simp
  have hpNear_y_self : ∀ i : Fin 3, DR L (tp.yRay i) (pNear i) = (tp.a L : ℝ) + (tp.c : ℝ) * (t : ℝ) := fun i => by
    have hms := tp.y_sum_real L (pNear i)
    rw [hpNear_x i, hpNear_t i, mul_zero, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hms
    have hrest : ∑ k ∈ Finset.univ.erase i, DR L (tp.yRay k) (pNear i) = 0 :=
      Finset.sum_eq_zero fun k hk => hpNear_y_ne i k (Finset.mem_erase.mp hk).1
    linarith
  have hpFar_t : ∀ i : Fin 3, DR L tp.tRay (pFar i) = (t : ℝ) := fun i => by
    dsimp only [pFar]; rw [DR_toReal, ← tp.far_t i, D_add, D_tight, E_smul]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
  have hpFar_w : ∀ i : Fin 3, DR L tp.wRay (pFar i) = 0 := fun i => by
    dsimp only [pFar]; rw [DR_toReal, ← tp.far_w i, D_add, D_tight, E_smul]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farWSlot i).symm]; simp
  have hpFar_x : ∀ i : Fin 3, DR L tp.xRay (pFar i) = (tp.A L : ℝ) + (tp.p : ℝ) * (t : ℝ) := fun i => by
    have hwx := tp.wx_sum_real L (pFar i); rw [hpFar_w i, hpFar_t i, zero_add] at hwx; exact hwx
  have hpFar_y_ne : ∀ i k : Fin 3, k ≠ i → DR L (tp.yRay k) (pFar i) = 0 := fun i k hki => by
    dsimp only [pFar]; rw [DR_toReal, ← tp.far_y i k hki, D_add, D_tight, E_smul]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farYSlot hki).symm]; simp
  have hpFar_y_self : ∀ i : Fin 3,
      DR L (tp.yRay i) (pFar i) = (tp.a L : ℝ) + (tp.b : ℝ) * ((tp.A L : ℝ) + (tp.p : ℝ) * (t : ℝ)) + (tp.c : ℝ) * (t : ℝ) := fun i => by
    have hms := tp.y_sum_real L (pFar i)
    rw [hpFar_x i, hpFar_t i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hms
    have hrest : ∑ k ∈ Finset.univ.erase i, DR L (tp.yRay k) (pFar i) = 0 :=
      Finset.sum_eq_zero fun k hk => hpFar_y_ne i k (Finset.mem_erase.mp hk).1
    linarith
  -- Interpolate `pNear i` and `pFar i` along `x ∈ [0, A_L + p*t]`.
  set Xmax : ℝ := (tp.A L : ℝ) + (tp.p : ℝ) * (t : ℝ)
  have hXmax_pos : 0 < Xmax := by
    have h1 : (1 : ℤ) ≤ tp.A L + tp.p * t := by rcases ht01 with rfl | rfl <;> omega
    have h1r : (1 : ℝ) ≤ (tp.A L : ℝ) + (tp.p : ℝ) * (t : ℝ) := by exact_mod_cast h1
    dsimp only [Xmax]; linarith
  have hXmax_ne : Xmax ≠ 0 := ne_of_gt hXmax_pos
  let lam : ℝ := x / Xmax
  have hlam0 : 0 ≤ lam := div_nonneg hx0 (le_of_lt hXmax_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hXmax_pos).mpr hxle
  let q : Fin 3 → Fin 4 → ℝ := fun i => (1 - lam) • pNear i + lam • pFar i
  have hq_mem : ∀ i : Fin 3, q i ∈ L.toSet := fun i =>
    L.convex_toSet (hpNear_mem i) (hpFar_mem i) (by linarith) hlam0 (by ring)
  have hq_t : ∀ i : Fin 3, DR L tp.tRay (q i) = (t : ℝ) := fun i => by
    dsimp only [q]; rw [DR_convex_comb L _ (by ring), hpNear_t i, hpFar_t i]; ring
  have hq_x : ∀ i : Fin 3, DR L tp.xRay (q i) = x := fun i => by
    dsimp only [q]; rw [DR_convex_comb L _ (by ring), hpNear_x i, hpFar_x i]
    dsimp only [lam, Xmax]; rw [mul_zero, zero_add]; exact div_mul_cancel₀ _ hXmax_ne
  have hq_y_ne : ∀ i k : Fin 3, k ≠ i → DR L (tp.yRay k) (q i) = 0 := fun i k hki => by
    dsimp only [q]; rw [DR_convex_comb L _ (by ring), hpNear_y_ne i k hki, hpFar_y_ne i k hki]; ring
  set M : ℝ := (tp.a L : ℝ) + (tp.b : ℝ) * x + (tp.c : ℝ) * (t : ℝ)
  have hq_y_self : ∀ i : Fin 3, DR L (tp.yRay i) (q i) = M := fun i => by
    have hms := tp.y_sum_real L (q i)
    rw [hq_x i, hq_t i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hms
    have hrest : ∑ k ∈ Finset.univ.erase i, DR L (tp.yRay k) (q i) = 0 :=
      Finset.sum_eq_zero fun k hk => hq_y_ne i k (Finset.mem_erase.mp hk).1
    dsimp only [M]; linarith
  have hM_nn : 0 ≤ M := by rw [← hysum]; exact Finset.sum_nonneg fun i _ => hy0 i
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · -- Degenerate lifted triangle (`M = 0`): all `y i = 0`, so `q 0` matches everything!
    have hy_all0 : ∀ i : Fin 3, y i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hy0 k).mp (hysum.trans hM0.symm) i (Finset.mem_univ i)
    refine ⟨q 0, hq_mem 0, hq_x 0, hq_t 0, fun i => ?_⟩
    rw [hy_all0 i]
    by_cases hi : i = 0
    · subst hi; rw [hq_y_self 0, ← hM0]
    · exact hq_y_ne 0 i hi
  · -- Positive mass total `M > 0`: convex combination of `q i` with weights `y i / M`.
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    let w : Fin 3 → ℝ := fun i => y i / M
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ =>
      div_nonneg (hy0 i) (le_of_lt hM_pos)
    have hw1 : ∑ i : Fin 3, w i = 1 := by
      dsimp only [w]; rw [← Finset.sum_div, hysum, div_self hM_ne]
    let pt : Fin 4 → ℝ := ∑ i : Fin 3, w i • q i
    refine ⟨pt, L.convex_toSet.sum_mem hw0 hw1 (fun i _ => hq_mem i), ?_, ?_, ?_⟩
    · dsimp only [pt]; rw [DR_sum_convex Finset.univ L tp.xRay w hw1]
      simp only [hq_x]; rw [← Finset.sum_mul, hw1, one_mul]
    · dsimp only [pt]; rw [DR_sum_convex Finset.univ L tp.tRay w hw1]
      simp only [hq_t]; rw [← Finset.sum_mul, hw1, one_mul]
    · intro k; dsimp only [pt]; rw [DR_sum_convex Finset.univ L (tp.yRay k) w hw1]
      have hterm : ∀ i : Fin 3, w i * DR L (tp.yRay k) (q i) = if i = k then y k else 0 := fun i => by
        by_cases hik : i = k
        · subst hik; rw [ite_eq_left rfl, hq_y_self i]; dsimp only [w]; exact div_mul_cancel₀ _ hM_ne
        · rw [ite_eq_right hik, hq_y_ne i k (Ne.symm hik), mul_zero]
      rw [Finset.sum_congr rfl fun i _ => hterm i]; simp

/-- **`H_t = 1` split on a triangular prism** (Sec. B.1, line 952): split `(t_P, t_Q) = (1, 0)`,
    then `x`, then masses via `greedy_int_alloc` + `strip_mem`. -/
lemma split_of_Ht_eq_one (tp : TriangularPrism4 F) {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z)
    (hp : 1 ≤ tp.p) (hb : 1 ≤ tp.b) (hc : -1 ≤ tp.c)
    (hHt1 : D (P.add Q) tp.tRay z = 1) : Split P Q z := by
  have hAP := tp.A_pos P; have hAQ := tp.A_pos Q
  have haP := tp.a_pos P; have haQ := tp.a_pos Q
  set Hx := D (P.add Q) tp.xRay z
  have hHx0 : 0 ≤ Hx := hz tp.xRay
  have hwx_z := tp.wx_sum (P.add Q) z
  rw [tp.A_add, hHt1, mul_one] at hwx_z
  have hHw0 : 0 ≤ D (P.add Q) tp.wRay z := hz tp.wRay
  have hHx_le : Hx ≤ (tp.A P + tp.p) + tp.A Q := by dsimp only [Hx]; omega
  let xP : ℤ := min Hx (tp.A P + tp.p)
  let xQ : ℤ := Hx - xP
  have hxP0 : 0 ≤ xP := le_min hHx0 (by omega)
  have hxPle : xP ≤ tp.A P + tp.p := min_le_right _ _
  have hxQ0 : 0 ≤ xQ := by dsimp only [xQ, xP]; omega
  have hxQle : xQ ≤ tp.A Q := by dsimp only [xQ, xP]; omega
  have hx_sum : xP + xQ = Hx := by dsimp only [xQ]; ring
  have hMP0 : 0 ≤ tp.a P + tp.b * xP + tp.c := by nlinarith
  have hMQ0 : 0 ≤ tp.a Q + tp.b * xQ := by nlinarith
  have hHy_sum : ∑ i : Fin 3, D (P.add Q) (tp.yRay i) z = (tp.a P + tp.b * xP + tp.c) + (tp.a Q + tp.b * xQ) := by
    have hm := tp.y_sum (P.add Q) z
    rw [tp.a_add, hHt1, mul_one] at hm
    dsimp only [Hx] at hx_sum; linarith
  obtain ⟨yP, hyP_bd, hyP_sum⟩ := greedy_int_alloc Finset.univ
    (fun i => D (P.add Q) (tp.yRay i) z) (fun i _ => hz (tp.yRay i))
    (tp.a P + tp.b * xP + tp.c) hMP0 (by omega)
  let yQ : Fin 3 → ℤ := fun i => D (P.add Q) (tp.yRay i) z - yP i
  have hyQ_sum : ∑ i : Fin 3, yQ i = tp.a Q + tp.b * xQ := by
    dsimp only [yQ]; rw [Finset.sum_sub_distrib, hHy_sum, hyP_sum]; ring
  -- Realize `p ∈ P` at `(xP, 1, yP)` and `q ∈ Q` at `(xQ, 0, yQ)`.
  have hrealP : ∃ p : Fin 4 → ℤ, InP P p ∧ D P tp.wRay p = tp.A P + tp.p - xP ∧
      D P tp.tRay p = 1 ∧ D P (tp.yRay 1) p = yP 1 ∧ D P (tp.yRay 2) p = yP 2 := by
    obtain ⟨pt, hptP, hptx, hptt, hpty⟩ := tp.strip_mem P hp hb hc (Or.inr rfl) (x := (xP : ℝ))
      (by exact_mod_cast hxP0)
      (by have : (xP : ℝ) ≤ ((tp.A P + tp.p : ℤ) : ℝ) := (by exact_mod_cast hxPle)
          push_cast at this ⊢; linarith)
      (fun i => (yP i : ℝ)) (fun i => by exact_mod_cast (hyP_bd i (Finset.mem_univ i)).1)
      (by have : ((∑ i : Fin 3, yP i : ℤ) : ℝ) = ((tp.a P + tp.b * xP + tp.c : ℤ) : ℝ) := (by exact_mod_cast hyP_sum)
          push_cast at this ⊢; linarith)
    refine tp.exists_int_of_prism_slice P ⟨pt, hptP, ?_, hptt, hpty 1, hpty 2⟩
    have hwx := tp.wx_sum_real P pt; rw [hptx, hptt] at hwx; push_cast at hwx ⊢; linarith
  have hrealQ : ∃ q : Fin 4 → ℤ, InP Q q ∧ D Q tp.wRay q = tp.A Q - xQ ∧
      D Q tp.tRay q = 0 ∧ D Q (tp.yRay 1) q = yQ 1 ∧ D Q (tp.yRay 2) q = yQ 2 := by
    obtain ⟨pt, hptQ, hptx, hptt, hpty⟩ := tp.strip_mem Q hp hb hc (Or.inl rfl) (x := (xQ : ℝ))
      (by exact_mod_cast hxQ0)
      (by have : (xQ : ℝ) ≤ (tp.A Q : ℝ) := (by exact_mod_cast hxQle)
          push_cast at this ⊢; linarith)
      (fun i => (yQ i : ℝ))
      (fun i => by
        dsimp only [yQ]
        have h1 := (hyP_bd i (Finset.mem_univ i)).2
        have h0 : (0 : ℤ) ≤ D (P.add Q) (tp.yRay i) z - yP i := by omega
        exact_mod_cast h0)
      (by have : ((∑ i : Fin 3, yQ i : ℤ) : ℝ) = ((tp.a Q + tp.b * xQ : ℤ) : ℝ) := (by exact_mod_cast hyQ_sum)
          push_cast at this ⊢; linarith)
    refine tp.exists_int_of_prism_slice Q ⟨pt, hptQ, ?_, hptt, hpty 1, hpty 2⟩
    have hwx := tp.wx_sum_real Q pt; rw [hptx, hptt] at hwx; push_cast at hwx ⊢; linarith
  obtain ⟨p, hpP, hpw, hpt, hpy1, hpy2⟩ := hrealP
  obtain ⟨q, hqQ, hqw, hqt, hqy1, hqy2⟩ := hrealQ
  refine ⟨p, q, hpP, hqQ, tp.eq_of_D_prism_eq (P.add Q) ?_ ?_ ?_ ?_⟩
  · rw [D_add_pt', hpt, hqt, hHt1]; ring
  · rw [D_add_pt', hpw, hqw]; dsimp only [Hx] at hx_sum; linarith
  · rw [D_add_pt', hpy1, hqy1]; dsimp only [yQ]; ring
  · rw [D_add_pt', hpy2, hqy2]; dsimp only [yQ]; ring

/-! #### Far Stops, Caps, Uncapped Turning, and Transfer at `t = 2` -/

/-- Lattice length of the pure far `t`-edge leaving `farCone j` on `L`. -/
def lenFar (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j : Fin 3) : ℤ :=
  L.edgeLength (tp.farCone j) (tp.farTSlot j)

/-- Far endpoint cone of the pure far `t`-edge of label `j`. -/
def farTop (tp : TriangularPrism4 F) (j : Fin 3) : F.ConeIdx :=
  F.adj (tp.farCone j) (tp.farTSlot j)

/-- Opposite facet ray at the far stop of label `j`. -/
def farTermRay (tp : TriangularPrism4 F) (j : Fin 3) : F.RayIdx :=
  oppRay F (tp.farCone j) (tp.farTSlot j)

/-- Coefficient `α^j` of `w` in the far-stop facet `farTermRay j`. -/
def α (tp : TriangularPrism4 F) (j : Fin 3) : ℤ :=
  -E F (tp.farTermRay j) (F.edgeStep (tp.farCone j) (tp.farWSlot j))

/-- Coefficient `β_i^j` of `y_i` in the far-stop facet `farTermRay j` (`β_j^j = 0`). -/
def β (tp : TriangularPrism4 F) (j i : Fin 3) : ℤ :=
  if i = j then 0
  else -E F (tp.farTermRay j) (F.edgeStep (tp.farCone j) (tp.farYSlot j i))

@[simp] lemma β_self (tp : TriangularPrism4 F) (j : Fin 3) : tp.β j j = 0 := by simp [β]

/-- Pure polygon `D_j(L)` is capped iff its far `t`-edge stops at `t = 1` with `α^j = 0`. -/
def IsCapped (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  tp.lenFar L j = 1 ∧ tp.α j = 0

/-- Exact affine formula for `farTermRay j` on any polytope `L`:
    `DR L (farTermRay j) x = lenFar L j - t + α^j * w + ∑_i β_i^j * y_i`. -/
lemma DR_farTermRay_eq (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j : Fin 3) (x : Fin 4 → ℝ) :
    DR L (tp.farTermRay j) x = (tp.lenFar L j : ℝ) - DR L tp.tRay x +
      (tp.α j : ℝ) * DR L tp.wRay x +
      ∑ i : Fin 3, (tp.β j i : ℝ) * DR L (tp.yRay i) x := by
  unfold farTermRay lenFar
  rw [DR_oppRay_eq L (tp.farCone j) (tp.farTSlot j) x, tp.far_t j]
  let k1 : Fin 3 := j.succAbove 0
  let k2 : Fin 3 := j.succAbove 1
  have hk1 : k1 ≠ j := Fin.succAbove_ne j 0
  have hk2 : k2 ≠ j := Fin.succAbove_ne j 1
  have h12 : k1 ≠ k2 := fun h => by have := Fin.succAbove_right_injective h; contradiction
  have herase : Finset.univ.erase (tp.farTSlot j) = {tp.farWSlot j, tp.farYSlot j k1, tp.farYSlot j k2} := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      rcases tp.farCone_slot_exhaust j l with rfl | rfl | ⟨k, hk, rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
        fin_cases m
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact (tp.farTSlot_ne_farWSlot j).symm
      · exact (tp.farTSlot_ne_farYSlot hk1).symm
      · exact (tp.farTSlot_ne_farYSlot hk2).symm
  rw [herase,
    Finset.sum_insert (by simp [tp.farWSlot_ne_farYSlot hk1, tp.farWSlot_ne_farYSlot hk2]),
    Finset.sum_insert (by simp [tp.farYSlot_ne_farYSlot hk1 hk2 h12]),
    Finset.sum_singleton, tp.far_w j, tp.far_y j k1 hk1, tp.far_y j k2 hk2]
  have h3 : (Finset.univ : Finset (Fin 3)) = {j, k1, k2} := by
    ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hmj : m = j
    · exact Or.inl hmj
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hmj
      fin_cases a
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rw [h3, Finset.sum_insert (by simp [hk1.symm, hk2.symm]),
    Finset.sum_insert (by simp [h12]), Finset.sum_singleton, tp.β_self j]
  unfold α β farTermRay
  simp only [hk1, hk2, ↓reduceIte, Int.cast_zero, zero_mul, zero_add]
  push_cast; ring

lemma D_farTermRay_eq (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j : Fin 3) (q : Fin 4 → ℤ) :
    D L (tp.farTermRay j) q = tp.lenFar L j - D L tp.tRay q +
      tp.α j * D L tp.wRay q + ∑ i : Fin 3, tp.β j i * D L (tp.yRay i) q := by
  have h := tp.DR_farTermRay_eq L j (toReal q)
  simp only [DR_toReal] at h
  have hcast : ((D L (tp.farTermRay j) q : ℤ) : ℝ) =
      ((tp.lenFar L j - D L tp.tRay q + tp.α j * D L tp.wRay q +
        ∑ i : Fin 3, tp.β j i * D L (tp.yRay i) q : ℤ) : ℝ) := by
    simpa [Int.cast_sum] using h
  exact_mod_cast hcast

/-- At any far stop `lenFar L j = 1`, we have `0 ≤ α^j` and `0 ≤ β_i^j` for all `i : Fin 3`. -/
lemma far_stop_nonneg (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j : Fin 3)
    (hp : 1 ≤ tp.p) (hb : 1 ≤ tp.b) (hc : -1 ≤ tp.c) (hstop : tp.lenFar L j = 1) :
    0 ≤ tp.α j ∧ ∀ i : Fin 3, 0 ≤ tp.β j i := by
  have hAL := tp.A_pos L; have haL := tp.a_pos L
  constructor
  · -- Evaluate `0 ≤ D L (farTermRay j)` at `L.vertex (nearCone j) + F.edgeStep (nearCone j) (nearTSlot j)`.
    let q := L.vertex (tp.nearCone j) + F.edgeStep (tp.nearCone j) (tp.nearTSlot j)
    have hnn := InP.step L (tp.nearCone j) (tp.nearTSlot j) (tp.farTermRay j)
    rw [tp.D_farTermRay_eq L j q, hstop] at hnn
    have hqt : D L tp.tRay q = 1 := by
      dsimp only [q]; rw [← tp.near_t j, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; simp
    have hqx : D L tp.xRay q = 0 := by
      dsimp only [q]; rw [← tp.near_x j, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.nearTSlot_ne_nearXSlot j).symm]; simp
    have hqw : D L tp.wRay q = tp.A L + tp.p := by
      have hwx := tp.wx_sum L q; rw [hqx, hqt, mul_one, add_zero] at hwx; exact hwx
    have hqy0 : ∑ i : Fin 3, tp.β j i * D L (tp.yRay i) q = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i = j
      · subst hij; rw [tp.β_self, zero_mul]
      · have h0 : D L (tp.yRay i) q = 0 := by
          dsimp only [q]; rw [← tp.near_y j i hij, D_add, D_tight]; dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.nearTSlot_ne_nearYSlot hij).symm]; simp
        rw [h0, mul_zero]
    rw [hqt, hqw, hqy0] at hnn
    nlinarith
  · intro i
    by_cases hij : i = j
    · subst hij; rw [tp.β_self]
    · -- Evaluate `0 ≤ D L (farTermRay j)` at `L.vertex (farCone i) + F.edgeStep (farCone i) (farTSlot i)`.
      let q := L.vertex (tp.farCone i) + F.edgeStep (tp.farCone i) (tp.farTSlot i)
      have hnn := InP.step L (tp.farCone i) (tp.farTSlot i) (tp.farTermRay j)
      rw [tp.D_farTermRay_eq L j q, hstop] at hnn
      have hqt : D L tp.tRay q = 1 := by
        dsimp only [q]; rw [← tp.far_t i, D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp
      have hqw : D L tp.wRay q = 0 := by
        dsimp only [q]; rw [← tp.far_w i, D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farWSlot i).symm]; simp
      have hqy_ne : ∀ k : Fin 3, k ≠ i → D L (tp.yRay k) q = 0 := fun k hki => by
        dsimp only [q]; rw [← tp.far_y i k hki, D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farYSlot hki).symm]; simp
      have hqy_i : D L (tp.yRay i) q = tp.a L + tp.b * (tp.A L + tp.p) + tp.c := by
        have hwx := tp.wx_sum L q; rw [hqw, hqt, zero_add, mul_one] at hwx
        have hms := tp.y_sum L q; rw [hwx, hqt, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hms
        have hrest : ∑ k ∈ Finset.univ.erase i, D L (tp.yRay k) q = 0 :=
          Finset.sum_eq_zero fun k hk => hqy_ne k (Finset.mem_erase.mp hk).1
        linarith
      have hsum : ∑ k : Fin 3, tp.β j k * D L (tp.yRay k) q = tp.β j i * D L (tp.yRay i) q := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i, tp.β j k * D L (tp.yRay k) q = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hqy_ne k (Finset.mem_erase.mp hk).1, mul_zero]
        linarith
      rw [hqt, hqw, mul_zero, hsum, hqy_i] at hnn
      have hy_pos : 1 ≤ tp.a L + tp.b * (tp.A L + tp.p) + tp.c := by nlinarith
      nlinarith

/-- Releasing a positive receiver `y_i` (`1 ≤ β_i^j`) at a far stop (`lenFar L j = 1`) by
    `1 / β_i^j` reaches `(w = 0, t = 2)` with `y_i = 1 / β_i^j ≤ 1` and the third label `0`. -/
lemma far_stop_release (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j i : Fin 3)
    (hstop : tp.lenFar L j = 1) (hβ : 1 ≤ tp.β j i) :
    ∃ pt ∈ L.toSet, DR L tp.wRay pt = 0 ∧ DR L tp.tRay pt = 2 ∧
      DR L (tp.yRay i) pt = 1 / (tp.β j i : ℝ) ∧
      ∀ k : Fin 3, k ≠ j → k ≠ i → DR L (tp.yRay k) pt = 0 := by
  have hij : i ≠ j := fun h => by subst h; rw [tp.β_self] at hβ; omega
  obtain ⟨mi, hmi⟩ := F.adj_shares (tp.farCone j) (tp.farTSlot j) (tp.farYSlot j i)
    (tp.farTSlot_ne_farYSlot hij).symm
  rw [tp.far_y j i hij] at hmi
  obtain ⟨mw, hmw⟩ := F.adj_shares (tp.farCone j) (tp.farTSlot j) (tp.farWSlot j)
    (tp.farTSlot_ne_farWSlot j).symm
  rw [tp.far_w j] at hmw
  have hβ_r : (1 : ℝ) ≤ (tp.β j i : ℝ) := by exact_mod_cast hβ
  have hβ_pos : (0 : ℝ) < (tp.β j i : ℝ) := by linarith
  let lam : ℝ := 1 / (tp.β j i : ℝ)
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hβ_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hβ_pos).mpr hβ_r
  let pt : Fin 4 → ℝ := toReal (L.vertex (tp.farTop j)) + lam • toReal (F.edgeStep (tp.farTop j) mi)
  have hptL : pt ∈ L.toSet := by
    have hlen1 : (1 : ℝ) ≤ (L.edgeLength (tp.farTop j) mi : ℝ) := by
      exact_mod_cast L.edgeLength_pos (tp.farTop j) mi
    exact edge_point_mem L (tp.farTop j) mi hlam0 (hlam1.trans hlen1)
  have hpt_yi : DR L (tp.yRay i) pt = lam := by
    dsimp only [pt, farTop]; rw [DR_add_smul_int, ← hmi, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp
  have hpt_w : DR L tp.wRay pt = 0 := by
    have hne : mw ≠ mi := fun e => tp.yRay_ne_w i (hmi.symm.trans (e ▸ hmw))
    dsimp only [pt, farTop]; rw [DR_add_smul_int, ← hmw, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp [hne]
  have hpt_term : DR L (tp.farTermRay j) pt = 0 := by
    have hne : oppIdx F (tp.farCone j) (tp.farTSlot j) ≠ mi := fun e =>
      oppRay_ne_coneRays F (tp.farCone j) (tp.farTSlot j) (tp.farYSlot j i)
        (by rw [tp.far_y j i hij, ← hmi, ← e]; rfl)
    dsimp only [pt, farTop, farTermRay, oppRay]; rw [DR_add_smul_int, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp [hne]
  have hpt_yk : ∀ k : Fin 3, k ≠ j → k ≠ i → DR L (tp.yRay k) pt = 0 := by
    intro k hkj hki
    obtain ⟨mk, hmk⟩ := F.adj_shares (tp.farCone j) (tp.farTSlot j) (tp.farYSlot j k)
      (tp.farTSlot_ne_farYSlot hkj).symm
    rw [tp.far_y j k hkj] at hmk
    have hne : mk ≠ mi := fun e => hki (tp.yRay_injective (hmk.symm.trans (e ▸ hmi)))
    dsimp only [pt, farTop]; rw [DR_add_smul_int, ← hmk, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp [hne]
  have hpt_t : DR L tp.tRay pt = 2 := by
    have hF := tp.DR_farTermRay_eq L j pt
    rw [hpt_term, hstop, hpt_w, mul_zero, add_zero] at hF
    have hsum : ∑ k : Fin 3, (tp.β j k : ℝ) * DR L (tp.yRay k) pt = 1 := by
      have hterm : ∀ k : Fin 3, (tp.β j k : ℝ) * DR L (tp.yRay k) pt = if k = i then 1 else 0 := fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [ite_eq_right (Ne.symm hij), tp.β_self, Int.cast_zero, zero_mul]
        · by_cases hki : k = i
          · subst hki; rw [ite_eq_left rfl, hpt_yi]; dsimp only [lam]
            exact mul_one_div_cancel (ne_of_gt hβ_pos)
          · rw [ite_eq_right hki, hpt_yk k hkj hki, mul_zero]
      rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
    rw [hsum] at hF; push_cast at hF; linarith
  exact ⟨pt, hptL, hpt_w, hpt_t, hpt_yi, hpt_yk⟩

/-- **Cap transfer & interpolation at `(w = 1, t = 2)`** (Sec. B.1, line 964):
    If `D_j(L)` is capped (`lenFar L j = 1 ∧ α^j = 0`) and `1 ≤ β_i^j`, then releasing `y_i`
    at the near top vertex `ν_j = F.adj (nearCone j) (nearTSlot j)` reaches `(w = A_L + 2p, t = 2)`,
    and interpolating with `far_stop_release` at `(w = 0, t = 2)` yields `(w = 1, t = 2)` with
    `y_i = 1 / β_i^j ≤ 1` and the third label `0`. -/
lemma cap_interp_transfer (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j i : Fin 3)
    (hp : 1 ≤ tp.p) (hcap : tp.IsCapped L j) (hβ : 1 ≤ tp.β j i) :
    ∃ pt ∈ L.toSet, DR L tp.wRay pt = 1 ∧ DR L tp.tRay pt = 2 ∧
      DR L (tp.yRay i) pt = 1 / (tp.β j i : ℝ) ∧
      ∀ k : Fin 3, k ≠ j → k ≠ i → DR L (tp.yRay k) pt = 0 := by
  have hij : i ≠ j := fun h => by subst h; rw [tp.β_self] at hβ; omega
  obtain ⟨hstop, hα0⟩ := hcap
  -- Far point at `(w = 0, t = 2)`.
  obtain ⟨ptF, hptFL, hptFw, hptFt, hptFyi, hptFyk⟩ := tp.far_stop_release L j i hstop hβ
  -- Near top vertex `ν = F.adj (nearCone j) (nearTSlot j)` has `t = 1` and `farTermRay j` tight!
  set ν := F.adj (tp.nearCone j) (tp.nearTSlot j)
  have hν_t : D L tp.tRay (L.vertex ν) = L.edgeLength (tp.nearCone j) (tp.nearTSlot j) := by
    unfold SmoothPolytopeD.edgeLength D; rw [tp.near_t j]
  have hν_y_ne : ∀ k : Fin 3, k ≠ j → D L (tp.yRay k) (L.vertex ν) = 0 := fun k hkj => by
    obtain ⟨mk, hmk⟩ := F.adj_shares (tp.nearCone j) (tp.nearTSlot j) (tp.nearYSlot j k)
      (tp.nearTSlot_ne_nearYSlot hkj).symm
    rw [tp.near_y j k hkj] at hmk; rw [← hmk, D_tight]
  have hν_term : D L (tp.farTermRay j) (L.vertex ν) = 1 - L.edgeLength (tp.nearCone j) (tp.nearTSlot j) := by
    rw [tp.D_farTermRay_eq L j (L.vertex ν), hstop, hν_t, hα0, zero_mul, add_zero]
    have hsum0 : ∑ k : Fin 3, tp.β j k * D L (tp.yRay k) (L.vertex ν) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_cases hkj : k = j
        · subst hkj; rw [tp.β_self, zero_mul]
        · rw [hν_y_ne k hkj, mul_zero]
    rw [hsum0, add_zero]
  have hlen_near : L.edgeLength (tp.nearCone j) (tp.nearTSlot j) = 1 := by
    have h1 := L.edgeLength_pos (tp.nearCone j) (tp.nearTSlot j)
    have hnn := InP.vert L ν (tp.farTermRay j)
    omega
  have hν_term0 : D L (tp.farTermRay j) (L.vertex ν) = 0 := by rw [hν_term, hlen_near]; ring
  have hnear_term_pos : 0 < D L (tp.farTermRay j) (L.vertex (tp.nearCone j)) := by
    rw [tp.D_farTermRay_eq L j (L.vertex (tp.nearCone j)), hstop, hα0, zero_mul, add_zero]
    have ht0 : D L tp.tRay (L.vertex (tp.nearCone j)) = 0 := by rw [← tp.near_t j, D_tight]
    have hsum0 : ∑ k : Fin 3, tp.β j k * D L (tp.yRay k) (L.vertex (tp.nearCone j)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_cases hkj : k = j
        · subst hkj; rw [tp.β_self, zero_mul]
        · rw [← tp.near_y j k hkj, D_tight, mul_zero]
    rw [ht0, sub_zero, hsum0, add_zero]; omega
  have hopp_near : tp.farTermRay j = oppRay F (tp.nearCone j) (tp.nearTSlot j) :=
    eq_oppRay_of_tight_adj hnear_term_pos hν_term0
  -- Release `y_i` at `ν` by `1 / β_i^j` keeping `x = 0`, `farTermRay j = 0`, and third label `0`.
  obtain ⟨mi, hmi⟩ := F.adj_shares (tp.nearCone j) (tp.nearTSlot j) (tp.nearYSlot j i)
    (tp.nearTSlot_ne_nearYSlot hij).symm
  rw [tp.near_y j i hij] at hmi
  obtain ⟨mx, hmx⟩ := F.adj_shares (tp.nearCone j) (tp.nearTSlot j) (tp.nearXSlot j)
    (tp.nearTSlot_ne_nearXSlot j).symm
  rw [tp.near_x j] at hmx
  have hβ_r : (1 : ℝ) ≤ (tp.β j i : ℝ) := by exact_mod_cast hβ
  have hβ_pos : (0 : ℝ) < (tp.β j i : ℝ) := by linarith
  let lam : ℝ := 1 / (tp.β j i : ℝ)
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hβ_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hβ_pos).mpr hβ_r
  let ptN : Fin 4 → ℝ := toReal (L.vertex ν) + lam • toReal (F.edgeStep ν mi)
  have hptNL : ptN ∈ L.toSet := by
    have hlen1 : (1 : ℝ) ≤ (L.edgeLength ν mi : ℝ) := by exact_mod_cast L.edgeLength_pos ν mi
    exact edge_point_mem L ν mi hlam0 (hlam1.trans hlen1)
  have hptN_yi : DR L (tp.yRay i) ptN = lam := by
    dsimp only [ptN]; rw [DR_add_smul_int, ← hmi, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp
  have hptN_x : DR L tp.xRay ptN = 0 := by
    have hne : mx ≠ mi := fun e => tp.yRay_ne_x i (hmi.symm.trans (e ▸ hmx))
    dsimp only [ptN]; rw [DR_add_smul_int, ← hmx, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp [hne]
  have hptN_term : DR L (tp.farTermRay j) ptN = 0 := by
    have hne : oppIdx F (tp.nearCone j) (tp.nearTSlot j) ≠ mi := fun e =>
      oppRay_ne_coneRays F (tp.nearCone j) (tp.nearTSlot j) (tp.nearYSlot j i)
        (by rw [tp.near_y j i hij, ← hmi, ← e]; rfl)
    dsimp only [ptN]; rw [hopp_near]; unfold oppRay
    rw [DR_add_smul_int, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp [hne]
  have hptN_yk : ∀ k : Fin 3, k ≠ j → k ≠ i → DR L (tp.yRay k) ptN = 0 := by
    intro k hkj hki
    obtain ⟨mk, hmk⟩ := F.adj_shares (tp.nearCone j) (tp.nearTSlot j) (tp.nearYSlot j k)
      (tp.nearTSlot_ne_nearYSlot hkj).symm
    rw [tp.near_y j k hkj] at hmk
    have hne : mk ≠ mi := fun e => hki (tp.yRay_injective (hmk.symm.trans (e ▸ hmi)))
    dsimp only [ptN]; rw [DR_add_smul_int, ← hmk, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; simp [hne]
  have hptN_t : DR L tp.tRay ptN = 2 := by
    have hF := tp.DR_farTermRay_eq L j ptN
    rw [hptN_term, hstop, hα0, Int.cast_zero, zero_mul, add_zero] at hF
    have hsum : ∑ k : Fin 3, (tp.β j k : ℝ) * DR L (tp.yRay k) ptN = 1 := by
      have hterm : ∀ k : Fin 3, (tp.β j k : ℝ) * DR L (tp.yRay k) ptN = if k = i then 1 else 0 := fun k => by
        by_cases hkj : k = j
        · subst hkj; rw [ite_eq_right (Ne.symm hij), tp.β_self, Int.cast_zero, zero_mul]
        · by_cases hki : k = i
          · subst hki; rw [ite_eq_left rfl, hptN_yi]; dsimp only [lam]
            exact mul_one_div_cancel (ne_of_gt hβ_pos)
          · rw [ite_eq_right hki, hptN_yk k hkj hki, mul_zero]
      rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
    rw [hsum] at hF; push_cast at hF; linarith
  have hptN_w : DR L tp.wRay ptN = (tp.A L : ℝ) + 2 * (tp.p : ℝ) := by
    have hwx := tp.wx_sum_real L ptN; rw [hptN_x, hptN_t, add_zero] at hwx; linarith
  -- Interpolate `ptF` (`w = 0`) and `ptN` (`w = A_L + 2p ≥ 3`) to `w = 1`!
  set W : ℝ := (tp.A L : ℝ) + 2 * (tp.p : ℝ)
  have hW_ge3 : 3 ≤ W := by
    have hAL := tp.A_pos L
    have h3 : (3 : ℤ) ≤ tp.A L + 2 * tp.p := by omega
    have h3r : (3 : ℝ) ≤ (tp.A L : ℝ) + 2 * (tp.p : ℝ) := by exact_mod_cast h3
    dsimp only [W]; linarith
  have hW_pos : 0 < W := by linarith
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  let μ : ℝ := 1 / W
  have hμ0 : 0 ≤ μ := div_nonneg zero_le_one (le_of_lt hW_pos)
  have hμ1 : μ ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
  let pt : Fin 4 → ℝ := (1 - μ) • ptF + μ • ptN
  refine ⟨pt, L.convex_toSet hptFL hptNL (by linarith) hμ0 (by ring), ?_, ?_, ?_, ?_⟩
  · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptFw, hptN_w]
    dsimp only [μ, W]; rw [mul_zero, zero_add]; exact one_div_mul_cancel hW_ne
  · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptFt, hptN_t]; ring
  · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptFyi, hptN_yi]; dsimp only [lam]; ring
  · intro k hkj hki
    dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptFyk k hkj hki, hptN_yk k hkj hki]; ring

/-- **Uncapped pure polygon reaches `(w = 1, t = 2)`** (Sec. B.1, line 964):
    If `¬ tp.IsCapped L j`, then `D_j(L)` contains a point at `(w = 1, t = 2)` (with `y_k = 0`
    for all `k ≠ j`). -/
lemma uncapped_pure_at_w1 (tp : TriangularPrism4 F) (L : SmoothPolytopeD F) (j : Fin 3)
    (hp : 1 ≤ tp.p) (hb : 1 ≤ tp.b) (hc : -1 ≤ tp.c) (huncap : ¬ tp.IsCapped L j) :
    ∃ pt ∈ L.toSet, DR L tp.wRay pt = 1 ∧ DR L tp.tRay pt = 2 ∧
      ∀ k : Fin 3, k ≠ j → DR L (tp.yRay k) pt = 0 := by
  have hAL := tp.A_pos L
  -- Step 1: Build `ptR ∈ D_j(L)` at `t = 2` with `0 ≤ w_R ≤ 1`.
  have hR_ex : ∃ ptR ∈ L.toSet, 0 ≤ DR L tp.wRay ptR ∧ DR L tp.wRay ptR ≤ 1 ∧
      DR L tp.tRay ptR = 2 ∧ ∀ k : Fin 3, k ≠ j → DR L (tp.yRay k) ptR = 0 := by
    by_cases hfar2 : 2 ≤ tp.lenFar L j
    · let ptR : Fin 4 → ℝ := toReal (L.vertex (tp.farCone j)) + (2 : ℝ) • toReal (F.edgeStep (tp.farCone j) (tp.farTSlot j))
      refine ⟨ptR, edge_point_mem L (tp.farCone j) (tp.farTSlot j) (by norm_num) (by exact_mod_cast hfar2),
        ?_, ?_, ?_, ?_⟩
      · dsimp only [ptR]; rw [DR_add_smul_int, ← tp.far_w j, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farWSlot j).symm]; simp
      · dsimp only [ptR]; rw [DR_add_smul_int, ← tp.far_w j, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farWSlot j).symm]; simp
      · dsimp only [ptR]; rw [DR_add_smul_int, ← tp.far_t j, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp
      · intro k hkj
        dsimp only [ptR]; rw [DR_add_smul_int, ← tp.far_y j k hkj, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farYSlot hkj).symm]; simp
    · have hstop : tp.lenFar L j = 1 := by have := L.edgeLength_pos (tp.farCone j) (tp.farTSlot j); unfold lenFar at *; omega
      have hα_nn := (tp.far_stop_nonneg L j hp hb hc hstop).1
      have hα_ne0 : tp.α j ≠ 0 := fun h0 => huncap ⟨hstop, h0⟩
      have hα_pos_i : 1 ≤ tp.α j := by omega
      have hα_r : (1 : ℝ) ≤ (tp.α j : ℝ) := by exact_mod_cast hα_pos_i
      have hα_pos : (0 : ℝ) < (tp.α j : ℝ) := by linarith
      obtain ⟨mw, hmw⟩ := F.adj_shares (tp.farCone j) (tp.farTSlot j) (tp.farWSlot j)
        (tp.farTSlot_ne_farWSlot j).symm
      rw [tp.far_w j] at hmw
      let lam : ℝ := 1 / (tp.α j : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hα_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hα_pos).mpr hα_r
      let ptR : Fin 4 → ℝ := toReal (L.vertex (tp.farTop j)) + lam • toReal (F.edgeStep (tp.farTop j) mw)
      have hptRL : ptR ∈ L.toSet := by
        have hlen1 : (1 : ℝ) ≤ (L.edgeLength (tp.farTop j) mw : ℝ) := by exact_mod_cast L.edgeLength_pos _ _
        exact edge_point_mem L (tp.farTop j) mw hlam0 (hlam1.trans hlen1)
      have hptR_w : DR L tp.wRay ptR = lam := by
        dsimp only [ptR, farTop]; rw [DR_add_smul_int, ← hmw, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp
      have hptR_term : DR L (tp.farTermRay j) ptR = 0 := by
        have hne : oppIdx F (tp.farCone j) (tp.farTSlot j) ≠ mw := fun e =>
          oppRay_ne_coneRays F (tp.farCone j) (tp.farTSlot j) (tp.farWSlot j)
            (by rw [tp.far_w j, ← hmw, ← e]; rfl)
        dsimp only [ptR, farTop, farTermRay, oppRay]; rw [DR_add_smul_int, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp [hne]
      have hptR_yk : ∀ k : Fin 3, k ≠ j → DR L (tp.yRay k) ptR = 0 := fun k hkj => by
        obtain ⟨mk, hmk⟩ := F.adj_shares (tp.farCone j) (tp.farTSlot j) (tp.farYSlot j k)
          (tp.farTSlot_ne_farYSlot hkj).symm
        rw [tp.far_y j k hkj] at hmk
        have hne : mk ≠ mw := fun e => tp.yRay_ne_w k (hmk.symm.trans (e ▸ hmw))
        dsimp only [ptR, farTop]; rw [DR_add_smul_int, ← hmk, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp [hne]
      have hptR_t : DR L tp.tRay ptR = 2 := by
        have hF := tp.DR_farTermRay_eq L j ptR
        rw [hptR_term, hstop, hptR_w] at hF
        have hsum0 : ∑ k : Fin 3, (tp.β j k : ℝ) * DR L (tp.yRay k) ptR = 0 :=
          Finset.sum_eq_zero fun k _ => by
            by_cases hkj : k = j
            · subst hkj; rw [tp.β_self, Int.cast_zero, zero_mul]
            · rw [hptR_yk k hkj, mul_zero]
        rw [hsum0, add_zero] at hF
        have hmul : (tp.α j : ℝ) * lam = 1 := mul_one_div_cancel (ne_of_gt hα_pos)
        rw [hmul] at hF; push_cast at hF; linarith
      exact ⟨ptR, hptRL, hptR_w ▸ hlam0, hptR_w ▸ hlam1, hptR_t, hptR_yk⟩
  obtain ⟨ptR, hptRL, hptRw0, hptRw1, hptRt, hptRyk⟩ := hR_ex
  -- Step 2: Build `ptL ∈ D_j(L)` at `t = 2` with `1 ≤ w_L`.
  have hL_ex : ∃ ptL ∈ L.toSet, 1 ≤ DR L tp.wRay ptL ∧
      DR L tp.tRay ptL = 2 ∧ ∀ k : Fin 3, k ≠ j → DR L (tp.yRay k) ptL = 0 := by
    by_cases hnear2 : 2 ≤ L.edgeLength (tp.nearCone j) (tp.nearTSlot j)
    · let ptL : Fin 4 → ℝ := toReal (L.vertex (tp.nearCone j)) + (2 : ℝ) • toReal (F.edgeStep (tp.nearCone j) (tp.nearTSlot j))
      have hptL_x : DR L tp.xRay ptL = 0 := by
        dsimp only [ptL]; rw [DR_add_smul_int, ← tp.near_x j, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.nearTSlot_ne_nearXSlot j).symm]; simp
      have hptL_t : DR L tp.tRay ptL = 2 := by
        dsimp only [ptL]; rw [DR_add_smul_int, ← tp.near_t j, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp
      refine ⟨ptL, edge_point_mem L (tp.nearCone j) (tp.nearTSlot j) (by norm_num) (by exact_mod_cast hnear2),
        ?_, hptL_t, ?_⟩
      · have hwx := tp.wx_sum_real L ptL; rw [hptL_x, hptL_t, add_zero] at hwx
        have h3 : (3 : ℤ) ≤ tp.A L + tp.p * 2 := by omega
        have h3r : (3 : ℝ) ≤ (tp.A L : ℝ) + (tp.p : ℝ) * 2 := by exact_mod_cast h3
        linarith
      · intro k hkj
        dsimp only [ptL]; rw [DR_add_smul_int, ← tp.near_y j k hkj, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.nearTSlot_ne_nearYSlot hkj).symm]; simp
    · have hlen_near : L.edgeLength (tp.nearCone j) (tp.nearTSlot j) = 1 := by
        have := L.edgeLength_pos (tp.nearCone j) (tp.nearTSlot j); omega
      set G := oppRay F (tp.nearCone j) (tp.nearTSlot j)
      set ν := F.adj (tp.nearCone j) (tp.nearTSlot j)
      set γ : ℤ := -E F G (F.edgeStep (tp.nearCone j) (tp.nearXSlot j))
      -- On `D_j(L)` (`y_k = 0` for `k ≠ j`), `DR L G x = 1 - t + γ * x`!
      have hG_Dj : ∀ q : Fin 4 → ℝ, (∀ k : Fin 3, k ≠ j → DR L (tp.yRay k) q = 0) →
          DR L G q = 1 - DR L tp.tRay q + (γ : ℝ) * DR L tp.xRay q := by
        intro q hq0
        rw [DR_oppRay_eq L (tp.nearCone j) (tp.nearTSlot j) q, hlen_near, tp.near_t j]
        have hx_mem : tp.nearXSlot j ∈ Finset.univ.erase (tp.nearTSlot j) :=
          Finset.mem_erase.mpr ⟨(tp.nearTSlot_ne_nearXSlot j).symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hx_mem, tp.near_x j]
        have hrest : ∑ l ∈ (Finset.univ.erase (tp.nearTSlot j)).erase (tp.nearXSlot j),
            (-(E F G (F.edgeStep (tp.nearCone j) l)) : ℝ) * DR L (F.coneRays (tp.nearCone j) l) q = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hlx := (Finset.mem_erase.mp hl).1
            have hlt := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            rcases tp.nearCone_slot_exhaust j l with rfl | rfl | ⟨k, hkj, rfl⟩
            · exact (hlt rfl).elim
            · exact (hlx rfl).elim
            · rw [tp.near_y j k hkj, hq0 k hkj, mul_zero]
        rw [hrest, add_zero]; dsimp only [γ]; push_cast; ring
      -- Test `ptR ∈ D_j(L)` (`t = 2`, `x = A_L + 2p - w_R > 0`) to force `1 ≤ γ`!
      have hγ_pos_i : 1 ≤ γ := by
        have hGnn : 0 ≤ DR L G ptR := mem_toSet_iff_DR.mp hptRL G
        rw [hG_Dj ptR hptRyk, hptRt] at hGnn
        have hptRx_pos : 0 < DR L tp.xRay ptR := by
          have hwx := tp.wx_sum_real L ptR; rw [hptRt] at hwx
          have h3 : (3 : ℤ) ≤ tp.A L + tp.p * 2 := by omega
          have h3r : (3 : ℝ) ≤ (tp.A L : ℝ) + (tp.p : ℝ) * 2 := by exact_mod_cast h3
          linarith
        have hγ_r : (0 : ℝ) < (γ : ℝ) := by nlinarith
        have hγ_i : (0 : ℤ) < γ := by exact_mod_cast hγ_r
        omega
      have hγ_r : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ_pos_i
      have hγ_pos : (0 : ℝ) < (γ : ℝ) := by linarith
      obtain ⟨mx, hmx⟩ := F.adj_shares (tp.nearCone j) (tp.nearTSlot j) (tp.nearXSlot j)
        (tp.nearTSlot_ne_nearXSlot j).symm
      rw [tp.near_x j] at hmx
      let lam : ℝ := 1 / (γ : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hγ_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hγ_pos).mpr hγ_r
      let ptL : Fin 4 → ℝ := toReal (L.vertex ν) + lam • toReal (F.edgeStep ν mx)
      have hptLL : ptL ∈ L.toSet := by
        have hlen1 : (1 : ℝ) ≤ (L.edgeLength ν mx : ℝ) := by exact_mod_cast L.edgeLength_pos ν mx
        exact edge_point_mem L ν mx hlam0 (hlam1.trans hlen1)
      have hptL_x : DR L tp.xRay ptL = lam := by
        dsimp only [ptL]; rw [DR_add_smul_int, ← hmx, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp
      have hptL_G : DR L G ptL = 0 := by
        have hne : oppIdx F (tp.nearCone j) (tp.nearTSlot j) ≠ mx := fun e =>
          oppRay_ne_coneRays F (tp.nearCone j) (tp.nearTSlot j) (tp.nearXSlot j)
            (by rw [tp.near_x j, ← hmx, ← e]; rfl)
        dsimp only [ptL, G, oppRay]; rw [DR_add_smul_int, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp [hne]
      have hptL_yk : ∀ k : Fin 3, k ≠ j → DR L (tp.yRay k) ptL = 0 := fun k hkj => by
        obtain ⟨mk, hmk⟩ := F.adj_shares (tp.nearCone j) (tp.nearTSlot j) (tp.nearYSlot j k)
          (tp.nearTSlot_ne_nearYSlot hkj).symm
        rw [tp.near_y j k hkj] at hmk
        have hne : mk ≠ mx := fun e => tp.yRay_ne_x k (hmk.symm.trans (e ▸ hmx))
        dsimp only [ptL]; rw [DR_add_smul_int, ← hmk, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; simp [hne]
      have hptL_t : DR L tp.tRay ptL = 2 := by
        have hG := hG_Dj ptL hptL_yk
        rw [hptL_G, hptL_x] at hG
        have hmul : (γ : ℝ) * lam = 1 := mul_one_div_cancel (ne_of_gt hγ_pos)
        rw [hmul] at hG; linarith
      have hptL_w : 1 ≤ DR L tp.wRay ptL := by
        have hwx := tp.wx_sum_real L ptL; rw [hptL_x, hptL_t] at hwx
        have h3 : (3 : ℤ) ≤ tp.A L + tp.p * 2 := by omega
        have h3r : (3 : ℝ) ≤ (tp.A L : ℝ) + (tp.p : ℝ) * 2 := by exact_mod_cast h3
        linarith
      exact ⟨ptL, hptLL, hptL_w, hptL_t, hptL_yk⟩
  obtain ⟨ptL, hptLL, hptLw1, hptLt, hptLyk⟩ := hL_ex
  -- Step 3: Interpolate `ptR` (`w_R ≤ 1`) and `ptL` (`1 ≤ w_L`) to `w = 1`!
  rcases hptRw1.eq_or_lt with hR1 | hRlt
  · exact ⟨ptR, hptRL, hR1, hptRt, hptRyk⟩
  · have hdiff_pos : 0 < DR L tp.wRay ptL - DR L tp.wRay ptR := by linarith
    have hdiff_ne : DR L tp.wRay ptL - DR L tp.wRay ptR ≠ 0 := ne_of_gt hdiff_pos
    let μ : ℝ := (1 - DR L tp.wRay ptR) / (DR L tp.wRay ptL - DR L tp.wRay ptR)
    have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (le_of_lt hdiff_pos)
    have hμ1 : μ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
    let pt : Fin 4 → ℝ := (1 - μ) • ptR + μ • ptL
    refine ⟨pt, L.convex_toSet hptRL hptLL (by linarith) hμ0 (by ring), ?_, ?_, ?_⟩
    · dsimp only [pt]; rw [DR_convex_comb L _ (by ring)]
      dsimp only [μ]; field_simp [hdiff_ne]; ring
    · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptRt, hptLt]; ring
    · intro k hkj
      dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptRyk k hkj, hptLyk k hkj]; ring

/-- Helper wrapping `transfer_test` (`Lemma pay`) for the 3-mass simplex at fixed `(w, t)`. -/
lemma prism_section_of_transfer (tp : TriangularPrism4 F) (L : SmoothPolytopeD F)
    (w t : ℤ) (Y : Fin 3 → ℤ) (hY0 : ∀ i : Fin 3, 0 ≤ Y i)
    (hYsum : ∑ i : Fin 3, Y i = tp.a L + tp.b * (tp.A L + tp.p * t - w) + tp.c * t)
    (hpos_tot : 0 < tp.a L + tp.b * (tp.A L + tp.p * t - w) + tp.c * t)
    (htransfer : ∀ j : Fin 3, 0 < Y j →
      ∃ pt ∈ L.toSet, DR L tp.wRay pt = (w : ℝ) ∧ DR L tp.tRay pt = (t : ℝ) ∧
        ∀ i : Fin 3, i ≠ j → DR L (tp.yRay i) pt ≤ (Y i : ℝ)) :
    ∃ pt ∈ L.toSet, DR L tp.wRay pt = (w : ℝ) ∧ DR L tp.tRay pt = (t : ℝ) ∧
      ∀ i : Fin 3, DR L (tp.yRay i) pt = (Y i : ℝ) := by
  let Φ : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun pt i => DR L (tp.yRay i) pt
  let sliceWT : Set (Fin 4 → ℝ) := {pt ∈ L.toSet | DR L tp.wRay pt = (w : ℝ) ∧ DR L tp.tRay pt = (t : ℝ)}
  let S_img : Set (Fin 3 → ℝ) := Φ '' sliceWT
  have hslice_comp : IsCompact sliceWT := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
    exact L.isCompact_toSet.isClosed.inter
      ((isClosed_eq (continuous_DR L tp.wRay) continuous_const).inter
        (isClosed_eq (continuous_DR L tp.tRay) continuous_const))
  have hS_closed : IsClosed S_img :=
    (hslice_comp.image (continuous_pi fun i => continuous_DR L (tp.yRay i))).isClosed
  have hS_conv : Convex ℝ S_img := by
    rintro _ ⟨x, ⟨hxL, hxw, hxt⟩, rfl⟩ _ ⟨y, ⟨hyL, hyw, hyt⟩, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, ⟨L.convex_toSet hxL hyL ha hb hab, ?_, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, hxw, hyw, ← add_mul, hab, one_mul]
    · rw [DR_convex_comb L _ hab, hxt, hyt, ← add_mul, hab, one_mul]
    · ext i; simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact DR_convex_comb L (tp.yRay i) hab x y
  set M_r : ℝ := (tp.a L : ℝ) + (tp.b : ℝ) * ((tp.A L : ℝ) + (tp.p : ℝ) * (t : ℝ) - (w : ℝ)) + (tp.c : ℝ) * (t : ℝ)
  have hS_sim : ∀ u ∈ S_img, (∀ i : Fin 3, 0 ≤ u i) ∧ ∑ i : Fin 3, u i = M_r := by
    rintro _ ⟨pt, ⟨hptL, hptw, hptt⟩, rfl⟩
    refine ⟨fun i => mem_toSet_iff_DR.mp hptL _, ?_⟩
    have hwx := tp.wx_sum_real L pt; rw [hptw, hptt] at hwx
    have hx : DR L tp.xRay pt = (tp.A L : ℝ) + (tp.p : ℝ) * (t : ℝ) - (w : ℝ) := by linarith
    have hms := tp.y_sum_real L pt; rw [hptt, hx] at hms
    exact hms
  have hYsum_r : ∑ i : Fin 3, (Y i : ℝ) = M_r := by
    have hcast : ((∑ i : Fin 3, Y i : ℤ) : ℝ)
        = ((tp.a L + tp.b * (tp.A L + tp.p * t - w) + tp.c * t : ℤ) : ℝ) := by exact_mod_cast hYsum
    simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_sub] at hcast
    exact hcast
  have hY_nz : ∃ j : Fin 3, (0 : ℝ) < (Y j : ℝ) := by
    by_contra h; push Not at h
    have hsum0 : ∑ i : Fin 3, (Y i : ℝ) ≤ 0 := Finset.sum_nonpos fun i _ => h i
    have hpos_r : (0 : ℝ) < M_r := by
      have : ((0 : ℤ) : ℝ) < ((tp.a L + tp.b * (tp.A L + tp.p * t - w) + tp.c * t : ℤ) : ℝ) := by
        exact_mod_cast hpos_tot
      simpa [M_r] using this
    linarith
  have hmem : (fun i => (Y i : ℝ)) ∈ S_img := by
    refine transfer_test hS_conv hS_closed hS_sim (fun i => (Y i : ℝ))
      (fun i => by exact_mod_cast hY0 i) hYsum_r hY_nz ?_
    intro j hj_r
    have hj : 0 < Y j := by exact_mod_cast hj_r
    obtain ⟨pt, hptL, hptw, hptt, hptle⟩ := htransfer j hj
    exact ⟨Φ pt, ⟨pt, ⟨hptL, hptw, hptt⟩, rfl⟩, hptle⟩
  rcases hmem with ⟨pt, ⟨hptL, hptw, hptt⟩, hpty⟩
  exact ⟨pt, hptL, hptw, hptt, fun i => congrFun hpty i⟩

/-- Key fan-invariance lemma for Bullet 2 of Sec. B.1 (line 969):
    Suppose `α^0 = 0` and `1 ≤ β_s^0`. Then on ANY polytope `L` on `F`, any far stop of `j`
    (`lenFar L j = 1`) with `β_0^j = 0` forces `j ≠ s` and `1 ≤ β_s^j`! -/
lemma far_stop_beta0_uses_s (tp : TriangularPrism4 F) (L : SmoothPolytopeD F)
    (hp : 1 ≤ tp.p) (hb : 1 ≤ tp.b) (hc : -1 ≤ tp.c)
    (_hα0 : tp.α 0 = 0) {s : Fin 3} (hβs0 : 1 ≤ tp.β 0 s)
    {j : Fin 3} (hstop : tp.lenFar L j = 1) (hβ0j : tp.β j 0 = 0) :
    j ≠ s ∧ 1 ≤ tp.β j s := by
  have hs0 : s ≠ 0 := fun h => by subst h; rw [tp.β_self] at hβs0; omega
  by_cases hj0 : j = 0
  · subst hj0; exact ⟨hs0.symm, hβs0⟩
  · -- Plug `L.vertex (farTop 0)` into `0 ≤ D L (farTermRay j)` to force `lenFar L 0 = 1` and `F_j = F_0`!
    have hAL := tp.A_pos L; have haL := tp.a_pos L
    have h0_t : D L tp.tRay (L.vertex (tp.farTop 0)) = tp.lenFar L 0 := by
      unfold lenFar farTop SmoothPolytopeD.edgeLength D; rw [tp.far_t 0]
    have h0_w : D L tp.wRay (L.vertex (tp.farTop 0)) = 0 := by
      obtain ⟨mw, hmw⟩ := F.adj_shares (tp.farCone 0) (tp.farTSlot 0) (tp.farWSlot 0)
        (tp.farTSlot_ne_farWSlot 0).symm
      rw [tp.far_w 0] at hmw; unfold farTop; rw [← hmw, D_tight]
    have h0_y_ne : ∀ k : Fin 3, k ≠ 0 → D L (tp.yRay k) (L.vertex (tp.farTop 0)) = 0 := fun k hk => by
      obtain ⟨mk, hmk⟩ := F.adj_shares (tp.farCone 0) (tp.farTSlot 0) (tp.farYSlot 0 k)
        (tp.farTSlot_ne_farYSlot hk).symm
      rw [tp.far_y 0 k hk] at hmk; unfold farTop; rw [← hmk, D_tight]
    have hFj_top0 : D L (tp.farTermRay j) (L.vertex (tp.farTop 0)) = 1 - tp.lenFar L 0 := by
      rw [tp.D_farTermRay_eq L j (L.vertex (tp.farTop 0)), hstop, h0_t, h0_w, mul_zero, add_zero]
      have hsum0 : ∑ k : Fin 3, tp.β j k * D L (tp.yRay k) (L.vertex (tp.farTop 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hk0 : k = 0
          · subst hk0; rw [hβ0j, zero_mul]
          · rw [h0_y_ne k hk0, mul_zero]
      rw [hsum0, add_zero]
    have hlen0 : tp.lenFar L 0 = 1 := by
      have h1 : 1 ≤ tp.lenFar L 0 := L.edgeLength_pos _ _
      have hnn := InP.vert L (tp.farTop 0) (tp.farTermRay j)
      omega
    have hFj_top0_eq0 : D L (tp.farTermRay j) (L.vertex (tp.farTop 0)) = 0 := by rw [hFj_top0, hlen0]; ring
    have hFj_far0_pos : 0 < D L (tp.farTermRay j) (L.vertex (tp.farCone 0)) := by
      rw [tp.D_farTermRay_eq L j (L.vertex (tp.farCone 0)), hstop]
      have ht0 : D L tp.tRay (L.vertex (tp.farCone 0)) = 0 := by rw [← tp.far_t 0, D_tight]
      have hw0 : D L tp.wRay (L.vertex (tp.farCone 0)) = 0 := by rw [← tp.far_w 0, D_tight]
      have hsum0 : ∑ k : Fin 3, tp.β j k * D L (tp.yRay k) (L.vertex (tp.farCone 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hk0 : k = 0
          · subst hk0; rw [hβ0j, zero_mul]
          · rw [← tp.far_y 0 k hk0, D_tight, mul_zero]
      rw [ht0, hw0, sub_zero, mul_zero, add_zero, hsum0, add_zero]; omega
    have hF_eq : tp.farTermRay j = tp.farTermRay 0 :=
      eq_oppRay_of_tight_adj hFj_far0_pos hFj_top0_eq0
    -- Evaluate `D L (farTermRay j) = D L (farTermRay 0)` at `q_s = L.vertex (farCone s) + F.edgeStep (farCone s) (farTSlot s)`.
    let qs := L.vertex (tp.farCone s) + F.edgeStep (tp.farCone s) (tp.farTSlot s)
    have hqs_t : D L tp.tRay qs = 1 := by
      dsimp only [qs]; rw [← tp.far_t s, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; simp
    have hqs_w : D L tp.wRay qs = 0 := by
      dsimp only [qs]; rw [← tp.far_w s, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farWSlot s).symm]; simp
    have hqs_y_ne : ∀ k : Fin 3, k ≠ s → D L (tp.yRay k) qs = 0 := fun k hks => by
      dsimp only [qs]; rw [← tp.far_y s k hks, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farYSlot hks).symm]; simp
    have hqs_ys : D L (tp.yRay s) qs = tp.a L + tp.b * (tp.A L + tp.p) + tp.c := by
      have hwx := tp.wx_sum L qs; rw [hqs_w, hqs_t, zero_add, mul_one] at hwx
      have hms := tp.y_sum L qs; rw [hwx, hqs_t, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hms
      have hrest : ∑ k ∈ Finset.univ.erase s, D L (tp.yRay k) qs = 0 :=
        Finset.sum_eq_zero fun k hk => hqs_y_ne k (Finset.mem_erase.mp hk).1
      linarith
    have hys_pos : 1 ≤ D L (tp.yRay s) qs := by rw [hqs_ys]; nlinarith
    have heval_j : D L (tp.farTermRay j) qs = tp.β j s * D L (tp.yRay s) qs := by
      rw [tp.D_farTermRay_eq L j qs, hstop, hqs_t, hqs_w, sub_self, mul_zero, add_zero, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have hrest : ∑ k ∈ Finset.univ.erase s, tp.β j k * D L (tp.yRay k) qs = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hqs_y_ne k (Finset.mem_erase.mp hk).1, mul_zero]
      linarith
    have heval_0 : D L (tp.farTermRay 0) qs = tp.β 0 s * D L (tp.yRay s) qs := by
      rw [tp.D_farTermRay_eq L 0 qs, hlen0, hqs_t, hqs_w, sub_self, mul_zero, add_zero, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have hrest : ∑ k ∈ Finset.univ.erase s, tp.β 0 k * D L (tp.yRay k) qs = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hqs_y_ne k (Finset.mem_erase.mp hk).1, mul_zero]
      linarith
    have hβ_eq : tp.β j s = tp.β 0 s := by
      have hmul : tp.β j s * D L (tp.yRay s) qs = tp.β 0 s * D L (tp.yRay s) qs := by
        rw [← heval_j, ← heval_0, hF_eq]
      exact mul_right_cancel₀ (by omega : D L (tp.yRay s) qs ≠ 0) hmul
    have hjs : j ≠ s := fun h => by subst h; rw [tp.β_self] at hβ_eq; omega
    exact ⟨hjs, by omega⟩

end TriangularPrism4

/-- **Appendix B.1 (Part 2, Triangular Prism main theorem):**
    Given `tp : TriangularPrism4 F` with `tp.farCone 0 = σ`, `tp.A P = 1`, `tp.a P = 1`,
    `1 ≤ tp.b`, and `-1 ≤ tp.c`, prove `Split P Q z ∨ UnmarkedBoxAt P Q z σ`! -/
theorem triangular_prism_box_or_split {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (σ : F.ConeIdx) (tp : TriangularPrism4 F) (hσ : tp.farCone 0 = σ)
    (hAP : tp.A P = 1) (haP : tp.a P = 1) (hb : 1 ≤ tp.b) (hc : -1 ≤ tp.c)
    (hNarrow1 : (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧
      ((∀ x, ∑ r ∈ M, D P r x = 2) ∨ (∀ x, ∑ r ∈ M, D Q r x = 2))) → Split P Q z) :
    Split P Q z ∨ UnmarkedBoxAt P Q z σ := by
  by_cases hp_le0 : tp.p ≤ 0
  · -- If `p ≤ 0`, then on `P`, `x ≤ x + w = 1 + p * t ≤ 1` → `TwoPlanes4D P tp.xRay`!
    left
    refine two_planes_split_4d P Q P tp.xRay (twoPlanes4D_of_thin tp.xRay ?_) z hz
    rintro ⟨τ, hτ2⟩
    have hwx := tp.wx_sum P (P.vertex τ)
    have hw0 := InP.vert P τ tp.wRay
    have ht0 := InP.vert P τ tp.tRay
    rw [hAP] at hwx; nlinarith
  · have hp : 1 ≤ tp.p := by omega
    by_cases hbp1 : tp.b * tp.p = 1 ∧ tp.c = -1
    · -- `b = 1, p = 1, c = -1` ⇒ `w + y_0 + y_1 + y_2 = 2` on `P` → `hNarrow1`!
      left
      have hb1 : tp.b = 1 := by nlinarith
      have hp1 : tp.p = 1 := by nlinarith
      have hc1 : tp.c = -1 := hbp1.2
      let M : Finset F.RayIdx := insert tp.wRay (Finset.univ.image tp.yRay)
      have hw_not : tp.wRay ∉ Finset.univ.image tp.yRay := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact tp.yRay_ne_w i hi
      refine hNarrow1 ⟨M, ?_, Or.inl fun q => ?_⟩
      · rw [Finset.card_insert_of_notMem hw_not,
          Finset.card_image_of_injective _ tp.yRay_injective]
        simp
      · rw [Finset.sum_insert hw_not,
          Finset.sum_image (fun a _ b _ h => tp.yRay_injective h)]
        have hwx := tp.wx_sum P q
        have hms := tp.y_sum P q
        rw [hAP, hp1] at hwx
        rw [haP, hb1, hc1] at hms
        linarith
    · -- Now `δ = b * p + c ≥ 1`!
      have hδ : 1 ≤ tp.b * tp.p + tp.c := by
        by_cases hc0 : 0 ≤ tp.c
        · nlinarith
        · have hc1 : tp.c = -1 := by omega
          have hbp2 : 2 ≤ tp.b * tp.p := by
            have hbp_ge1 : 1 ≤ tp.b * tp.p := by nlinarith
            omega
          omega
      by_cases hHt1 : D (P.add Q) tp.tRay z = 1
      · exact Or.inl (tp.split_of_Ht_eq_one hz hp hb hc hHt1)
      · have hHt2 : 2 ≤ D (P.add Q) tp.tRay z := by have := hpos tp.tRay; omega
        subst hσ
        -- Helper to lift `(w, t, y_1, y_2)` membership from `L.toSet` into `InP L (chartPt L (farCone 0) ...)`.
        have hinP_of_real : ∀ (L : SmoothPolytopeD F) (π : Fin 4 ≃ Fin 4) (s1 s2 : Fin 3),
            s1 ≠ 0 → s2 ≠ 0 → s1 ≠ s2 →
            F.coneRays (tp.farCone 0) (π 0) = tp.wRay →
            F.coneRays (tp.farCone 0) (π 1) = tp.tRay →
            F.coneRays (tp.farCone 0) (π 2) = tp.yRay s1 →
            F.coneRays (tp.farCone 0) (π 3) = tp.yRay s2 →
            ∀ (c : Fin 4 → ℤ),
              (∃ pt ∈ L.toSet, DR L tp.wRay pt = (c 0 : ℝ) ∧ DR L tp.tRay pt = (c 1 : ℝ) ∧
                DR L (tp.yRay s1) pt = (c 2 : ℝ) ∧ DR L (tp.yRay s2) pt = (c 3 : ℝ)) →
              InP L (chartPt L (tp.farCone 0) (fun m => c (π.symm m))) := by
          intro L π s1 s2 _ _ _ hπ0 hπ1 hπ2 hπ3 c ⟨pt, hptL, hptw, hptt, hpts1, hpts2⟩
          have hcoords : ∀ m : Fin 4, DR L (F.coneRays (tp.farCone 0) m) pt = (c (π.symm m) : ℝ) := by
            intro m
            obtain ⟨k, rfl⟩ := π.surjective m
            simp only [Equiv.symm_apply_apply]
            match k with
            | 0 => rw [hπ0]; exact hptw
            | 1 => rw [hπ1]; exact hptt
            | 2 => rw [hπ2]; exact hpts1
            | 3 => rw [hπ3]; exact hpts2
          exact (inP_of_mem_toSet_int_slacks hptL (fun m => c (π.symm m)) hcoords).2
        -- Helper: mass total `a_L + b*(A_L + p*t - w) + c*t` for `w ∈ {0, 1}` and `t ≥ 0`.
        have hmass_lb : ∀ (L : SmoothPolytopeD F) (w t : ℤ), 0 ≤ w → w ≤ 1 → 0 ≤ t →
            1 + t ≤ tp.a L + tp.b * (tp.A L + tp.p * t - w) + tp.c * t := by
          intro L w t _ hw1 ht0
          have hAL := tp.A_pos L; have haL := tp.a_pos L
          have heq : tp.a L + tp.b * (tp.A L + tp.p * t - w) + tp.c * t
              = tp.a L + tp.b * (tp.A L - w) + (tp.b * tp.p + tp.c) * t := by ring
          rw [heq]; nlinarith
        -- Split on whether label `0` is uncapped on BOTH `P` and `Q` (Bullet 1 vs Bullet 2)!
        by_cases h0_uncap : ¬ tp.IsCapped P 0 ∧ ¬ tp.IsCapped Q 0
        · -- **Bullet 1:** Label `0` uncapped on both `P` and `Q` → place `prismShearW`!
          right
          let π : Fin 4 ≃ Fin 4 := equivOfFour (tp.farWSlot 0) (tp.farTSlot 0)
            (tp.farYSlot 0 1) (tp.farYSlot 0 2)
            (tp.farTSlot_ne_farWSlot 0).symm
            (tp.farWSlot_ne_farYSlot (by decide))
            (tp.farWSlot_ne_farYSlot (by decide))
            (tp.farTSlot_ne_farYSlot (by decide))
            (tp.farTSlot_ne_farYSlot (by decide))
            (tp.farYSlot_ne_farYSlot (by decide) (by decide) (by decide))
          have hπ0 : F.coneRays (tp.farCone 0) (π 0) = tp.wRay := by simp [π, tp.far_w 0]
          have hπ1 : F.coneRays (tp.farCone 0) (π 1) = tp.tRay := by simp [π, tp.far_t 0]
          have hπ2 : F.coneRays (tp.farCone 0) (π 2) = tp.yRay 1 := by simp [π, tp.far_y 0 1 (by decide)]
          have hπ3 : F.coneRays (tp.farCone 0) (π 3) = tp.yRay 2 := by simp [π, tp.far_y 0 2 (by decide)]
          have hside : ∀ (L : SmoothPolytopeD F), ¬ tp.IsCapped L 0 →
              ∀ S : Finset (Fin 4),
                InP L (chartPt L (tp.farCone 0) (fun m => prismShearW.pCorner S (π.symm m))) := by
            intro L hL0 S
            set c := prismShearW.pCorner S
            have hpc := prismShearW_corners S
            change (c 0 = 0 ∨ c 0 = 1) ∧ 0 ≤ c 1 ∧ c 1 ≤ 2 ∧ (c 2 = 0 ∨ c 2 = 1) ∧
              (c 3 = 0 ∨ c 3 = 1) ∧ c 0 ≤ c 1 ∧ c 1 ≤ c 0 + 1 at hpc
            obtain ⟨hw01, ht0, ht2, hy1_01, hy2_01, hwt, htw1⟩ := hpc
            have hAL := tp.A_pos L; have haL := tp.a_pos L
            set M := tp.a L + tp.b * (tp.A L + tp.p * c 1 - c 0) + tp.c * c 1
            let Y : Fin 3 → ℤ := ![M - c 2 - c 3, c 2, c 3]
            have hYsum : ∑ i : Fin 3, Y i = M := by
              rw [Fin.sum_univ_three]; dsimp only [Y]; simp; ring
            have hY0_val : 0 ≤ M - c 2 - c 3 := by
              have hlb := hmass_lb L (c 0) (c 1) (by omega) (by omega) ht0
              rcases (show c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2 by omega) with h | h | h
              · have hw0 : c 0 = 0 := by omega
                have hc2 : c 2 ≤ 1 := by omega
                have hc3 : c 3 ≤ 1 := by omega
                dsimp only [M]; rw [h, hw0]; nlinarith
              · dsimp only [M] at hlb ⊢; omega
              · dsimp only [M] at hlb ⊢; omega
            have hY0 : ∀ i : Fin 3, 0 ≤ Y i := fun i => by
              match i with
              | 0 => exact hY0_val
              | 1 => dsimp only [Y]; simp; omega
              | 2 => dsimp only [Y]; simp; omega
            refine hinP_of_real L π 1 2 (by decide) (by decide) (by decide) hπ0 hπ1 hπ2 hπ3 c ?_
            rcases (show c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2 by omega) with hct | hct | hct
            · -- `t = 0` (so `w = 0`): full strip!
              obtain ⟨pt, hptL, hptx, hptt, hpty⟩ := tp.strip_mem L hp hb hc (Or.inl hct)
                (x := ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ))
                (by have : (0 : ℤ) ≤ tp.A L + tp.p * c 1 - c 0 := by rw [hct]; omega
                    exact_mod_cast this)
                (by have : tp.A L + tp.p * c 1 - c 0 ≤ tp.A L + tp.p * c 1 := by omega
                    have hr : ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ) ≤ ((tp.A L + tp.p * c 1 : ℤ) : ℝ) := (by exact_mod_cast this)
                    push_cast at hr ⊢; linarith)
                (fun i => (Y i : ℝ)) (fun i => by exact_mod_cast hY0 i)
                (by have : ((∑ i : Fin 3, Y i : ℤ) : ℝ) = (M : ℝ) := (by exact_mod_cast hYsum)
                    dsimp only [M] at this; push_cast at this ⊢; linarith)
              have hptw : DR L tp.wRay pt = (c 0 : ℝ) := by
                have hwx := tp.wx_sum_real L pt; rw [hptx, hptt] at hwx; push_cast at hwx; linarith
              exact ⟨pt, hptL, hptw, hptt, hpty 1, hpty 2⟩
            · -- `t = 1`: full strip!
              obtain ⟨pt, hptL, hptx, hptt, hpty⟩ := tp.strip_mem L hp hb hc (Or.inr hct)
                (x := ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ))
                (by have : (0 : ℤ) ≤ tp.A L + tp.p * c 1 - c 0 := by rw [hct]; omega
                    exact_mod_cast this)
                (by have : tp.A L + tp.p * c 1 - c 0 ≤ tp.A L + tp.p * c 1 := by omega
                    have hr : ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ) ≤ ((tp.A L + tp.p * c 1 : ℤ) : ℝ) := (by exact_mod_cast this)
                    push_cast at hr ⊢; linarith)
                (fun i => (Y i : ℝ)) (fun i => by exact_mod_cast hY0 i)
                (by have : ((∑ i : Fin 3, Y i : ℤ) : ℝ) = (M : ℝ) := (by exact_mod_cast hYsum)
                    dsimp only [M] at this; push_cast at this ⊢; linarith)
              have hptw : DR L tp.wRay pt = (c 0 : ℝ) := by
                have hwx := tp.wx_sum_real L pt; rw [hptx, hptt] at hwx; push_cast at hwx; linarith
              exact ⟨pt, hptL, hptw, hptt, hpty 1, hpty 2⟩
            · -- `t = 2` (so `w = 1`, `Y 0 ≥ 1`): apply `prism_section_of_transfer`!
              have hcw1 : c 0 = 1 := by omega
              have hlb := hmass_lb L (c 0) (c 1) (by omega) (by omega) ht0
              have hY0_ge1 : 1 ≤ Y 0 := by dsimp only [Y]; simp; dsimp only [M] at hlb ⊢; omega
              suffices htr : ∀ j : Fin 3, 0 < Y j →
                  ∃ pt ∈ L.toSet, DR L tp.wRay pt = (c 0 : ℝ) ∧ DR L tp.tRay pt = (c 1 : ℝ) ∧
                    ∀ i : Fin 3, i ≠ j → DR L (tp.yRay i) pt ≤ (Y i : ℝ) by
                obtain ⟨pt, hptL, hptw, hptt, hpty⟩ := tp.prism_section_of_transfer L (c 0) (c 1) Y
                  hY0 hYsum (by omega) htr
                exact ⟨pt, hptL, hptw, hptt, hpty 1, hpty 2⟩
              intro j _
              by_cases hjcap : tp.IsCapped L j
              · -- `j` is capped (`j ≠ 0`): since `D_0(L)` is uncapped, `1 ≤ β_0^j`!
                have hj0 : j ≠ 0 := fun h => hL0 (h ▸ hjcap)
                obtain ⟨pt0, hpt0L, _, hpt0t, hpt0yk⟩ := tp.uncapped_pure_at_w1 L 0 hp hb hc hL0
                have hβ0_pos : 1 ≤ tp.β j 0 := by
                  have hFnn : 0 ≤ DR L (tp.farTermRay j) pt0 := mem_toSet_iff_DR.mp hpt0L _
                  rw [tp.DR_farTermRay_eq L j pt0, hjcap.1, hjcap.2, hpt0t] at hFnn
                  have hsum : ∑ k : Fin 3, (tp.β j k : ℝ) * DR L (tp.yRay k) pt0
                      = (tp.β j 0 : ℝ) * DR L (tp.yRay 0) pt0 := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3))]
                    have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 3), (tp.β j k : ℝ) * DR L (tp.yRay k) pt0 = 0 :=
                      Finset.sum_eq_zero fun k hk => by rw [hpt0yk k (Finset.mem_erase.mp hk).1, mul_zero]
                    linarith
                  rw [hsum] at hFnn
                  have hy0_nn : 0 ≤ DR L (tp.yRay 0) pt0 := mem_toSet_iff_DR.mp hpt0L _
                  have hβ_r : (0 : ℝ) < (tp.β j 0 : ℝ) := by
                    push_cast at hFnn; nlinarith
                  have hβ_i : (0 : ℤ) < tp.β j 0 := by exact_mod_cast hβ_r
                  omega
                obtain ⟨pt, hptL, hptw, hptt, hpty0, hptyk⟩ :=
                  tp.cap_interp_transfer L j 0 hp hjcap hβ0_pos
                refine ⟨pt, hptL, by rw [hcw1]; simpa using hptw, by rw [hct]; simpa using hptt, fun k hkj => ?_⟩
                by_cases hk0 : k = 0
                · subst hk0; rw [hpty0]
                  have hβ_r : (1 : ℝ) ≤ (tp.β j 0 : ℝ) := by exact_mod_cast hβ0_pos
                  have hdiv : 1 / (tp.β j 0 : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβ_r
                  have hy1 : (1 : ℝ) ≤ (Y 0 : ℝ) := by exact_mod_cast hY0_ge1
                  linarith
                · rw [hptyk k hkj hk0]; exact_mod_cast hY0 k
              · -- `j` is uncapped: pure point at `(w = 1, t = 2)`!
                obtain ⟨pt, hptL, hptw, hptt, hptyk⟩ := tp.uncapped_pure_at_w1 L j hp hb hc hjcap
                refine ⟨pt, hptL, by rw [hcw1]; simpa using hptw, by rw [hct]; simpa using hptt, fun k hkj => ?_⟩
                rw [hptyk k hkj]; exact_mod_cast hY0 k
          refine ⟨prismShearW, π, hside P h0_uncap.1, fun S => ?_, fun k => ?_⟩
          · exact hside Q h0_uncap.2 S
          · match k with
            | 0 => change 1 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 0)) z; exact hpos _
            | 1 => change 2 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 1)) z; rw [hπ1]; exact hHt2
            | 2 => change 1 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 2)) z; exact hpos _
            | 3 => change 1 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 3)) z; exact hpos _
        · -- **Bullet 2:** Label `0` is capped on some side `L₀ ∈ {P, Q}`!
          have hex_L0 : ∃ L₀ : SmoothPolytopeD F, (L₀ = P ∨ L₀ = Q) ∧ tp.IsCapped L₀ 0 := by
            by_cases hP0 : tp.IsCapped P 0
            · exact ⟨P, Or.inl rfl, hP0⟩
            · have hQ0 : tp.IsCapped Q 0 := by tauto
              exact ⟨Q, Or.inr rfl, hQ0⟩
          obtain ⟨L₀, _, hL0_cap⟩ := hex_L0
          by_cases hL0_t2 : Reaches4D L₀ tp.tRay
          · -- Ambient width `≥ 2` on `L₀` guarantees some `s ∈ {1, 2}` with `1 ≤ tp.β 0 s`!
            have hex_s : ∃ s : Fin 3, s ≠ 0 ∧ 1 ≤ tp.β 0 s := by
              by_contra hno; push Not at hno
              obtain ⟨τ, hτ2⟩ := hL0_t2
              have hnn := InP.vert L₀ τ (tp.farTermRay 0)
              rw [tp.D_farTermRay_eq L₀ 0 (L₀.vertex τ), hL0_cap.1, hL0_cap.2, zero_mul, add_zero] at hnn
              have hβ_nn := (tp.far_stop_nonneg L₀ 0 hp hb hc hL0_cap.1).2
              have hsum0 : ∑ i : Fin 3, tp.β 0 i * D L₀ (tp.yRay i) (L₀.vertex τ) = 0 :=
                Finset.sum_eq_zero fun i _ => by
                  by_cases hi0 : i = 0
                  · subst hi0; rw [tp.β_self, zero_mul]
                  · have hle := hno i hi0; have hge := hβ_nn i
                    have h0 : tp.β 0 i = 0 := by omega
                    rw [h0, zero_mul]
              omega
            obtain ⟨s, hs0, hβs0⟩ := hex_s
            -- Pick `s2 ∈ {1, 2} \ {s}`.
            let s2 : Fin 3 := if s = 1 then 2 else 1
            have hs2_0 : s2 ≠ 0 := by fin_cases s <;> decide
            have hs_ne_s2 : s ≠ s2 := by fin_cases s <;> first | exact (hs0 rfl).elim | decide
            right
            let π : Fin 4 ≃ Fin 4 := equivOfFour (tp.farWSlot 0) (tp.farTSlot 0)
              (tp.farYSlot 0 s) (tp.farYSlot 0 s2)
              (tp.farTSlot_ne_farWSlot 0).symm
              (tp.farWSlot_ne_farYSlot hs0)
              (tp.farWSlot_ne_farYSlot hs2_0)
              (tp.farTSlot_ne_farYSlot hs0)
              (tp.farTSlot_ne_farYSlot hs2_0)
              (tp.farYSlot_ne_farYSlot hs0 hs2_0 hs_ne_s2)
            have hπ0 : F.coneRays (tp.farCone 0) (π 0) = tp.wRay := by simp [π, tp.far_w 0]
            have hπ1 : F.coneRays (tp.farCone 0) (π 1) = tp.tRay := by simp [π, tp.far_t 0]
            have hπ2 : F.coneRays (tp.farCone 0) (π 2) = tp.yRay s := by simp [π, tp.far_y 0 s hs0]
            have hπ3 : F.coneRays (tp.farCone 0) (π 3) = tp.yRay s2 := by simp [π, tp.far_y 0 s2 hs2_0]
            have hside : ∀ (L : SmoothPolytopeD F) (S : Finset (Fin 4)),
                InP L (chartPt L (tp.farCone 0) (fun m => prismShearS.pCorner S (π.symm m))) := by
              intro L S
              set c := prismShearS.pCorner S
              have hpc := prismShearS_corners S
              change (c 0 = 0 ∨ c 0 = 1) ∧ 0 ≤ c 1 ∧ c 1 ≤ 2 ∧ (c 2 = 0 ∨ c 2 = 1) ∧
                (c 3 = 0 ∨ c 3 = 1) ∧ c 2 ≤ c 1 ∧ c 1 ≤ c 2 + 1 at hpc
              obtain ⟨hw01, ht0, ht2, hys_01, hys2_01, hst, hts1⟩ := hpc
              have hAL := tp.A_pos L; have haL := tp.a_pos L
              set M := tp.a L + tp.b * (tp.A L + tp.p * c 1 - c 0) + tp.c * c 1
              let Y : Fin 3 → ℤ := fun i =>
                if i = s then c 2 else if i = s2 then c 3 else M - c 2 - c 3
              have hYsum : ∑ i : Fin 3, Y i = M := by
                have h3 : (Finset.univ : Finset (Fin 3)) = {0, s, s2} := by
                  ext i; fin_cases s <;> fin_cases i <;> first | exact (hs0 rfl).elim | simp [s2]
                rw [h3, Finset.sum_insert (by simp [hs0.symm, hs2_0.symm]),
                  Finset.sum_insert (by simp [hs_ne_s2]), Finset.sum_singleton]
                dsimp only [Y]; simp [hs0.symm, hs2_0.symm, hs_ne_s2.symm]
              have hY0_val : 0 ≤ M - c 2 - c 3 := by
                have hlb := hmass_lb L (c 0) (c 1) (by omega) (by omega) ht0
                rcases (show c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2 by omega) with h | h | h
                · have hys0 : c 2 = 0 := by omega
                  dsimp only [M] at hlb ⊢; omega
                · dsimp only [M] at hlb ⊢; omega
                · dsimp only [M] at hlb ⊢; omega
              have hY0 : ∀ i : Fin 3, 0 ≤ Y i := fun i => by
                dsimp only [Y]; split_ifs <;> omega
              refine hinP_of_real L π s s2 hs0 hs2_0 hs_ne_s2 hπ0 hπ1 hπ2 hπ3 c ?_
              rcases (show c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2 by omega) with hct | hct | hct
              · -- `t = 0`: full strip!
                obtain ⟨pt, hptL, hptx, hptt, hpty⟩ := tp.strip_mem L hp hb hc (Or.inl hct)
                  (x := ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ))
                  (by have : (0 : ℤ) ≤ tp.A L + tp.p * c 1 - c 0 := by rw [hct]; omega
                      exact_mod_cast this)
                  (by have : tp.A L + tp.p * c 1 - c 0 ≤ tp.A L + tp.p * c 1 := by omega
                      have hr : ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ) ≤ ((tp.A L + tp.p * c 1 : ℤ) : ℝ) := (by exact_mod_cast this)
                      push_cast at hr ⊢; linarith)
                  (fun i => (Y i : ℝ)) (fun i => by exact_mod_cast hY0 i)
                  (by have : ((∑ i : Fin 3, Y i : ℤ) : ℝ) = (M : ℝ) := (by exact_mod_cast hYsum)
                      dsimp only [M] at this; push_cast at this ⊢; linarith)
                have hptw : DR L tp.wRay pt = (c 0 : ℝ) := by
                  have hwx := tp.wx_sum_real L pt; rw [hptx, hptt] at hwx; push_cast at hwx; linarith
                refine ⟨pt, hptL, hptw, hptt, ?_, ?_⟩
                · rw [hpty s]; simp [Y]
                · rw [hpty s2]; simp [Y, hs_ne_s2.symm]
              · -- `t = 1`: full strip!
                obtain ⟨pt, hptL, hptx, hptt, hpty⟩ := tp.strip_mem L hp hb hc (Or.inr hct)
                  (x := ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ))
                  (by have : (0 : ℤ) ≤ tp.A L + tp.p * c 1 - c 0 := by rw [hct]; omega
                      exact_mod_cast this)
                  (by have : tp.A L + tp.p * c 1 - c 0 ≤ tp.A L + tp.p * c 1 := by omega
                      have hr : ((tp.A L + tp.p * c 1 - c 0 : ℤ) : ℝ) ≤ ((tp.A L + tp.p * c 1 : ℤ) : ℝ) := (by exact_mod_cast this)
                      push_cast at hr ⊢; linarith)
                  (fun i => (Y i : ℝ)) (fun i => by exact_mod_cast hY0 i)
                  (by have : ((∑ i : Fin 3, Y i : ℤ) : ℝ) = (M : ℝ) := (by exact_mod_cast hYsum)
                      dsimp only [M] at this; push_cast at this ⊢; linarith)
                have hptw : DR L tp.wRay pt = (c 0 : ℝ) := by
                  have hwx := tp.wx_sum_real L pt; rw [hptx, hptt] at hwx; push_cast at hwx; linarith
                refine ⟨pt, hptL, hptw, hptt, ?_, ?_⟩
                · rw [hpty s]; simp [Y]
                · rw [hpty s2]; simp [Y, hs_ne_s2.symm]
              · -- `t = 2` (`w ∈ {0, 1}`): BOTH `Y 0 ≥ 1` and `Y s = 1`!
                have hlb := hmass_lb L (c 0) (c 1) (by omega) (by omega) ht0
                have hY0_ge1 : 1 ≤ Y 0 := by
                  dsimp only [Y]; simp only [hs0.symm, hs2_0.symm, ↓reduceIte]
                  dsimp only [M] at hlb ⊢; omega
                have hYs_ge1 : 1 ≤ Y s := by dsimp only [Y]; simp only [↓reduceIte]; omega
                suffices htr : ∀ j : Fin 3, 0 < Y j →
                    ∃ pt ∈ L.toSet, DR L tp.wRay pt = (c 0 : ℝ) ∧ DR L tp.tRay pt = (c 1 : ℝ) ∧
                      ∀ i : Fin 3, i ≠ j → DR L (tp.yRay i) pt ≤ (Y i : ℝ) by
                  obtain ⟨pt, hptL, hptw, hptt, hpty⟩ := tp.prism_section_of_transfer L (c 0) (c 1) Y
                    hY0 hYsum (by omega) htr
                  refine ⟨pt, hptL, hptw, hptt, ?_, ?_⟩
                  · rw [hpty s]; simp [Y]
                  · rw [hpty s2]; simp [Y, hs_ne_s2.symm]
                intro j _
                rcases hw01 with hcw0 | hcw1
                · -- `(w, t) = (0, 2)`:
                  by_cases hfar2 : 2 ≤ tp.lenFar L j
                  · let ptP : Fin 4 → ℝ := toReal (L.vertex (tp.farCone j)) + (2 : ℝ) • toReal (F.edgeStep (tp.farCone j) (tp.farTSlot j))
                    refine ⟨ptP, edge_point_mem L (tp.farCone j) (tp.farTSlot j) (by norm_num) (by exact_mod_cast hfar2),
                      ?_, ?_, ?_⟩
                    · rw [hcw0]; dsimp only [ptP]; rw [DR_add_smul_int, ← tp.far_w j, DR_tight]; dsimp only [E]
                      rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farWSlot j).symm]; simp
                    · rw [hct]; dsimp only [ptP]; rw [DR_add_smul_int, ← tp.far_t j, DR_tight]; dsimp only [E]
                      rw [F.intPairing_coneRay_edgeStep]; simp
                    · intro k hkj
                      have h0 : DR L (tp.yRay k) ptP = 0 := by
                        dsimp only [ptP]; rw [DR_add_smul_int, ← tp.far_y j k hkj, DR_tight]; dsimp only [E]
                        rw [F.intPairing_coneRay_edgeStep, ite_eq_right (tp.farTSlot_ne_farYSlot hkj).symm]; simp
                      rw [h0]; exact_mod_cast hY0 k
                  · have hstop : tp.lenFar L j = 1 := by
                      have := L.edgeLength_pos (tp.farCone j) (tp.farTSlot j); unfold TriangularPrism4.lenFar at *; omega
                    have hβ_nn := (tp.far_stop_nonneg L j hp hb hc hstop).2
                    by_cases hβ0 : 1 ≤ tp.β j 0
                    · obtain ⟨ptP, hptPL, hptPw, hptPt, hptPy0, hptPyk⟩ :=
                        tp.far_stop_release L j 0 hstop hβ0
                      refine ⟨ptP, hptPL, by rw [hcw0]; simpa using hptPw, by rw [hct]; simpa using hptPt, fun k hkj => ?_⟩
                      by_cases hk0 : k = 0
                      · subst hk0; rw [hptPy0]
                        have hβ_r : (1 : ℝ) ≤ (tp.β j 0 : ℝ) := by exact_mod_cast hβ0
                        have hdiv : 1 / (tp.β j 0 : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβ_r
                        have hy1 : (1 : ℝ) ≤ (Y 0 : ℝ) := by exact_mod_cast hY0_ge1
                        linarith
                      · rw [hptPyk k hkj hk0]; exact_mod_cast hY0 k
                    · have hβ0_eq0 : tp.β j 0 = 0 := by have := hβ_nn 0; omega
                      obtain ⟨_, hβsj⟩ := tp.far_stop_beta0_uses_s L hp hb hc hL0_cap.2 hβs0 hstop hβ0_eq0
                      obtain ⟨ptP, hptPL, hptPw, hptPt, hptPys, hptPyk⟩ :=
                        tp.far_stop_release L j s hstop hβsj
                      refine ⟨ptP, hptPL, by rw [hcw0]; simpa using hptPw, by rw [hct]; simpa using hptPt, fun k hkj => ?_⟩
                      by_cases hks : k = s
                      · rw [hks, hptPys]
                        have hβ_r : (1 : ℝ) ≤ (tp.β j s : ℝ) := by exact_mod_cast hβsj
                        have hdiv : 1 / (tp.β j s : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβ_r
                        have hy1 : (1 : ℝ) ≤ (Y s : ℝ) := by exact_mod_cast hYs_ge1
                        linarith
                      · rw [hptPyk k hkj hks]; exact_mod_cast hY0 k
                · -- `(w, t) = (1, 2)`:
                  by_cases hjcap : tp.IsCapped L j
                  · have hβ_nn := (tp.far_stop_nonneg L j hp hb hc hjcap.1).2
                    by_cases hβ0 : 1 ≤ tp.β j 0
                    · obtain ⟨ptP, hptPL, hptPw, hptPt, hptPy0, hptPyk⟩ :=
                        tp.cap_interp_transfer L j 0 hp hjcap hβ0
                      refine ⟨ptP, hptPL, by rw [hcw1]; simpa using hptPw, by rw [hct]; simpa using hptPt, fun k hkj => ?_⟩
                      by_cases hk0 : k = 0
                      · subst hk0; rw [hptPy0]
                        have hβ_r : (1 : ℝ) ≤ (tp.β j 0 : ℝ) := by exact_mod_cast hβ0
                        have hdiv : 1 / (tp.β j 0 : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβ_r
                        have hy1 : (1 : ℝ) ≤ (Y 0 : ℝ) := by exact_mod_cast hY0_ge1
                        linarith
                      · rw [hptPyk k hkj hk0]; exact_mod_cast hY0 k
                    · have hβ0_eq0 : tp.β j 0 = 0 := by have := hβ_nn 0; omega
                      obtain ⟨_, hβsj⟩ := tp.far_stop_beta0_uses_s L hp hb hc hL0_cap.2 hβs0 hjcap.1 hβ0_eq0
                      obtain ⟨ptP, hptPL, hptPw, hptPt, hptPys, hptPyk⟩ :=
                        tp.cap_interp_transfer L j s hp hjcap hβsj
                      refine ⟨ptP, hptPL, by rw [hcw1]; simpa using hptPw, by rw [hct]; simpa using hptPt, fun k hkj => ?_⟩
                      by_cases hks : k = s
                      · rw [hks, hptPys]
                        have hβ_r : (1 : ℝ) ≤ (tp.β j s : ℝ) := by exact_mod_cast hβsj
                        have hdiv : 1 / (tp.β j s : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβ_r
                        have hy1 : (1 : ℝ) ≤ (Y s : ℝ) := by exact_mod_cast hYs_ge1
                        linarith
                      · rw [hptPyk k hkj hks]; exact_mod_cast hY0 k
                  · obtain ⟨ptP, hptPL, hptPw, hptPt, hptPyk⟩ := tp.uncapped_pure_at_w1 L j hp hb hc hjcap
                    refine ⟨ptP, hptPL, by rw [hcw1]; simpa using hptPw, by rw [hct]; simpa using hptPt, fun k hkj => ?_⟩
                    rw [hptPyk k hkj]; exact_mod_cast hY0 k
            refine ⟨prismShearS, π, hside P, fun S => hside Q S, fun k => ?_⟩
            match k with
            | 0 => change 1 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 0)) z; exact hpos _
            | 1 => change 2 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 1)) z; rw [hπ1]; exact hHt2
            | 2 => change 1 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 2)) z; exact hpos _
            | 3 => change 1 ≤ D (P.add Q) (F.coneRays (tp.farCone 0) (π 3)) z; exact hpos _
          · -- Width of `tRay` on `L₀` is 1 → `two_planes_split_4d`!
            exact Or.inl (two_planes_split_4d P Q L₀ tp.tRay (twoPlanes4D_of_thin _ hL0_t2) z hz)

/-- **Constructing `TriangularPrism4` from a 3-face missing `1 - e_{j0}` with a width-1 slack:**
    If `1 - e_{j0} ∉ P` at an unmarked cone `σ` (`NoMarkedTriAt P Q σ`), and some incident ray
    `otherThree j0 k_w` has width `1` on the 3-face `F_3 = {s_{j0} = 0}`, then `F_3` is a
    triangular prism with `farCone 0 = σ`, `A P = 1`, `a P = 1`, `1 ≤ b`, and `-1 ≤ c`! -/
private theorem build_triangular_prism {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {σ : F.ConeIdx} (hNoMark : NoMarkedTriAt P Q σ) (j0 : Fin 4)
    (hmiss3 : ¬ InP P (chartPt P σ (fun j => if j = j0 then 0 else 1)))
    (k_w : Fin 3)
    (hwidth1 : ∀ τ : F.ConeIdx, D P (F.coneRays σ j0) (P.vertex τ) = 0 →
      D P (F.coneRays σ (otherThree j0 k_w)) (P.vertex τ) ≤ 1) :
    ∃ tp : TriangularPrism4 F, tp.farCone 0 = σ ∧ tp.A P = 1 ∧ tp.a P = 1 ∧
      1 ≤ tp.b ∧ -1 ≤ tp.c := by
  let k1 : Fin 3 := k_w.succAbove 0
  let k2 : Fin 3 := k_w.succAbove 1
  have hk1 : k1 ≠ k_w := Fin.succAbove_ne k_w 0
  have hk2 : k2 ≠ k_w := Fin.succAbove_ne k_w 1
  have h12 : k1 ≠ k2 := fun h => by have := Fin.succAbove_right_injective h; contradiction
  set jw := otherThree j0 k_w
  set j1 := otherThree j0 k1
  set j2 := otherThree j0 k2
  have hjw0 : jw ≠ j0 := otherThree_ne j0 k_w
  have hj10 : j1 ≠ j0 := otherThree_ne j0 k1
  have hj20 : j2 ≠ j0 := otherThree_ne j0 k2
  have hjw1 : jw ≠ j1 := fun h => hk1 (otherThree_injective j0 h.symm)
  have hjw2 : jw ≠ j2 := fun h => hk2 (otherThree_injective j0 h.symm)
  have hj12 : j1 ≠ j2 := fun h => h12 (otherThree_injective j0 h)
  have hexh4 : ∀ l : Fin 4, l = j0 ∨ l = jw ∨ l = j1 ∨ l = j2 := by
    intro l
    rcases otherThree_exhaust j0 l with rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · by_cases hkw : k = k_w
      · subst hkw; exact Or.inr (Or.inl rfl)
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkw
        fin_cases m
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  -- Step 1: Move to `τ0 = F.adj σ jw`. Prove `P.edgeLength σ jw = 1` and `F.ray w + F.ray x = p • F.ray t`!
  set τ0 := F.adj σ jw
  obtain ⟨m_t, hm_t⟩ := F.adj_shares σ jw j0 hjw0.symm
  obtain ⟨m_1, hm_1⟩ := F.adj_shares σ jw j1 hjw1.symm
  obtain ⟨m_2, hm_2⟩ := F.adj_shares σ jw j2 hjw2.symm
  set m_x := oppIdx F σ jw
  set tRay := F.coneRays σ j0
  set wRay := F.coneRays σ jw
  set xRay := oppRay F σ jw
  set y1Ray := F.coneRays σ j1
  set y2Ray := F.coneRays σ j2
  have hτ0_t : D P tRay (P.vertex τ0) = 0 := by rw [← hm_t, D_tight]
  have hlen_w : P.edgeLength σ jw = 1 := by
    have h1 := P.edgeLength_pos σ jw
    have hle := hwidth1 τ0 hτ0_t
    have heq : D P wRay (P.vertex τ0) = P.edgeLength σ jw := rfl
    omega
  have hτ0_w : D P wRay (P.vertex τ0) = 1 := hlen_w
  -- For `m ∈ {m_1, m_2}`, prove `E F wRay (F.edgeStep τ0 m) = 0` using `NoMarkedTriAt`!
  have hE_τ0_01 : ∀ m : Fin 4, m ≠ m_t →
      E F wRay (F.edgeStep τ0 m) = 0 ∨ E F wRay (F.edgeStep τ0 m) = 1 := by
    intro m hm_ne
    obtain ⟨m', hm'⟩ := F.adj_shares τ0 m m_t hm_ne.symm
    have h0 : D P tRay (P.vertex (F.adj τ0 m)) = 0 := by rw [← hm_t, ← hm', D_tight]
    have hle := hwidth1 (F.adj τ0 m) h0
    have hnn := InP.vert P (F.adj τ0 m) wRay
    rw [P.vertex_adj_eq τ0 m, D_add, E_smul, hτ0_w] at hle hnn
    have hlen := P.edgeLength_pos τ0 m
    have h0 : 0 ≤ E F wRay (F.edgeStep τ0 m) := by nlinarith
    have h1 : E F wRay (F.edgeStep τ0 m) ≤ 1 := by nlinarith
    omega
  have hτ0_exhaust : ∀ m : Fin 4, m = m_t ∨ m = m_x ∨ m = m_1 ∨ m = m_2 := by
    intro m
    rcases adj_coneRays_eq_opp_or_shared F σ jw m with rfl | ⟨l, hlw, hml⟩
    · exact Or.inr (Or.inl rfl)
    · rcases hexh4 l with rfl | rfl | rfl | rfl
      · exact Or.inl (F.coneRays_injective τ0 (hml.trans hm_t.symm))
      · exact (hlw rfl).elim
      · exact Or.inr (Or.inr (Or.inl (F.coneRays_injective τ0 (hml.trans hm_1.symm))))
      · exact Or.inr (Or.inr (Or.inr (F.coneRays_injective τ0 (hml.trans hm_2.symm))))
  have hm_t_ne_x : m_t ≠ m_x := fun e => oppRay_ne_coneRays F σ jw j0 (hm_t.symm.trans (by rw [e]; rfl))
  have hm_t_ne_1 : m_t ≠ m_1 := fun e => hj10 (F.coneRays_injective σ (hm_1.symm.trans (e ▸ hm_t)))
  have hm_t_ne_2 : m_t ≠ m_2 := fun e => hj20 (F.coneRays_injective σ (hm_2.symm.trans (e ▸ hm_t)))
  have hm_x_ne_1 : m_x ≠ m_1 := fun e => oppRay_ne_coneRays F σ jw j1 (hm_1.symm.trans (by rw [← e]; rfl))
  have hm_x_ne_2 : m_x ≠ m_2 := fun e => oppRay_ne_coneRays F σ jw j2 (hm_2.symm.trans (by rw [← e]; rfl))
  have hm_1_ne_2 : m_1 ≠ m_2 := fun e => hj12 (F.coneRays_injective σ (hm_1.symm.trans (e ▸ hm_2)))
  have hE_τ0_m1 : E F wRay (F.edgeStep τ0 m_1) = 0 := by
    rcases hE_τ0_01 m_1 hm_t_ne_1.symm with h0 | h1
    · exact h0
    · exfalso
      -- Test `D_expand_at_cone P τ0 wRay` on `q = P.vertex σ + F.edgeStep σ jw + F.edgeStep σ j1 ∈ P`!
      let q := P.vertex σ + F.edgeStep σ jw + F.edgeStep σ j1
      have hqP : InP P q := (hNoMark jw j1 hjw1).1
      have hqt : D P tRay q = 0 := by
        dsimp only [q]; rw [← chartPt_pair_eq P σ hjw1, D_chartPt_coneRay]; simp [hjw0.symm, hj10.symm]
      have hqw : D P wRay q = 1 := by
        dsimp only [q]; rw [← chartPt_pair_eq P σ hjw1, D_chartPt_coneRay]; simp
      have hq1 : D P y1Ray q = 1 := by
        dsimp only [q]; rw [← chartPt_pair_eq P σ hjw1, D_chartPt_coneRay]; simp
      have hexp := D_expand_at_cone P τ0 wRay q
      rw [hqw, hτ0_w] at hexp
      have hsum_le : ∑ m : Fin 4, (-E F wRay (F.edgeStep τ0 m)) * D P (F.coneRays τ0 m) q ≤ -1 := by
        have h4 : (Finset.univ : Finset (Fin 4)) = {m_t, m_x, m_1, m_2} := by
          ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact hτ0_exhaust m
        rw [h4, Finset.sum_insert (by simp [hm_t_ne_x, hm_t_ne_1, hm_t_ne_2]),
          Finset.sum_insert (by simp [hm_x_ne_1, hm_x_ne_2]),
          Finset.sum_insert (by simp [hm_1_ne_2]), Finset.sum_singleton]
        rw [hm_t, hqt, mul_zero, zero_add, hm_1, hq1, h1]
        have hEx : 0 ≤ E F wRay (F.edgeStep τ0 m_x) := by
          rcases hE_τ0_01 m_x hm_t_ne_x.symm with h | h <;> omega
        have hE2 : 0 ≤ E F wRay (F.edgeStep τ0 m_2) := by
          rcases hE_τ0_01 m_2 hm_t_ne_2.symm with h | h <;> omega
        have hDx := hqP (F.coneRays τ0 m_x)
        have hD2 := hqP (F.coneRays τ0 m_2)
        nlinarith
      omega
  have hE_τ0_m2 : E F wRay (F.edgeStep τ0 m_2) = 0 := by
    rcases hE_τ0_01 m_2 hm_t_ne_2.symm with h0 | h1
    · exact h0
    · exfalso
      let q := P.vertex σ + F.edgeStep σ jw + F.edgeStep σ j2
      have hqP : InP P q := (hNoMark jw j2 hjw2).1
      have hqt : D P tRay q = 0 := by
        dsimp only [q]; rw [← chartPt_pair_eq P σ hjw2, D_chartPt_coneRay]; simp [hjw0.symm, hj20.symm]
      have hqw : D P wRay q = 1 := by
        dsimp only [q]; rw [← chartPt_pair_eq P σ hjw2, D_chartPt_coneRay]; simp
      have hq2 : D P y2Ray q = 1 := by
        dsimp only [q]; rw [← chartPt_pair_eq P σ hjw2, D_chartPt_coneRay]; simp
      have hexp := D_expand_at_cone P τ0 wRay q
      rw [hqw, hτ0_w] at hexp
      have hsum_le : ∑ m : Fin 4, (-E F wRay (F.edgeStep τ0 m)) * D P (F.coneRays τ0 m) q ≤ -1 := by
        have h4 : (Finset.univ : Finset (Fin 4)) = {m_t, m_x, m_1, m_2} := by
          ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact hτ0_exhaust m
        rw [h4, Finset.sum_insert (by simp [hm_t_ne_x, hm_t_ne_1, hm_t_ne_2]),
          Finset.sum_insert (by simp [hm_x_ne_1, hm_x_ne_2]),
          Finset.sum_insert (by simp [hm_1_ne_2]), Finset.sum_singleton]
        rw [hm_t, hqt, mul_zero, zero_add, hm_2, hq2, h1]
        have hEx : 0 ≤ E F wRay (F.edgeStep τ0 m_x) := by
          rcases hE_τ0_01 m_x hm_t_ne_x.symm with h | h <;> omega
        have hE1 : 0 ≤ E F wRay (F.edgeStep τ0 m_1) := by
          rcases hE_τ0_01 m_1 hm_t_ne_1.symm with h | h <;> omega
        have hDx := hqP (F.coneRays τ0 m_x)
        have hD1 := hqP (F.coneRays τ0 m_1)
        nlinarith
      omega
  have hE_τ0_mx : E F wRay (F.edgeStep τ0 m_x) = 1 := by
    have hret : F.edgeStep τ0 m_x = -F.edgeStep σ jw := edgeStep_adj_oppIdx P σ jw
    unfold E; rw [hret, intPairing_neg_right]
    have hp := F.intPairing_coneRay_edgeStep σ jw jw; simp only [↓reduceIte] at hp
    change -intPairing (F.ray (F.coneRays σ jw)) (F.edgeStep σ jw) = 1; rw [hp]; ring
  -- Deduce `F.ray wRay + F.ray xRay = p • F.ray tRay`!
  let p : ℤ := -E F wRay (F.edgeStep τ0 m_t)
  have hwx_ray : F.ray wRay + F.ray xRay = p • F.ray tRay := by
    refine eq_of_intPairing_edgeStep τ0 fun m => ?_
    have hlhs : intPairing (F.ray wRay + F.ray xRay) (F.edgeStep τ0 m)
        = E F wRay (F.edgeStep τ0 m) + E F xRay (F.edgeStep τ0 m) := by
      simp [intPairing, E, add_mul, Finset.sum_add_distrib]
    have hrhs : intPairing (p • F.ray tRay) (F.edgeStep τ0 m)
        = p * E F tRay (F.edgeStep τ0 m) := by
      simp [intPairing, E, mul_assoc, Finset.mul_sum]
    rw [hlhs, hrhs]
    rcases hτ0_exhaust m with hm | hm | hm | hm
    · rw [hm]
      have hEx : E F xRay (F.edgeStep τ0 m_t) = 0 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_x.symm]
      have hEt : E F tRay (F.edgeStep τ0 m_t) = -1 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep]; simp
      rw [hEx, hEt]; dsimp only [p]; ring
    · rw [hm]
      have hEx : E F xRay (F.edgeStep τ0 m_x) = -1 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep]; simp [m_x]
      have hEt : E F tRay (F.edgeStep τ0 m_x) = 0 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_x]
      rw [hE_τ0_mx, hEx, hEt]; ring
    · rw [hm]
      have hEx : E F xRay (F.edgeStep τ0 m_1) = 0 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_x_ne_1]
      have hEt : E F tRay (F.edgeStep τ0 m_1) = 0 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_1]
      rw [hE_τ0_m1, hEx, hEt]; ring
    · rw [hm]
      have hEx : E F xRay (F.edgeStep τ0 m_2) = 0 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_x_ne_2]
      have hEt : E F tRay (F.edgeStep τ0 m_2) = 0 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_2]
      rw [hE_τ0_m2, hEx, hEt]; ring
  -- Hence on `P`, `D P wRay q + D P xRay q = 1 + p * D P tRay q`!
  have hwx_P : ∀ q : Fin 4 → ℤ, D P wRay q + D P xRay q = 1 + p * D P tRay q := by
    have hconst : P.h wRay + P.h xRay - p * P.h tRay = 1 := by
      have h0 : D P wRay (P.vertex τ0) + D P xRay (P.vertex τ0) - p * D P tRay (P.vertex τ0)
          = P.h wRay + P.h xRay - p * P.h tRay := by
        unfold D
        have hpair : intPairing (F.ray wRay) (P.vertex τ0) + intPairing (F.ray xRay) (P.vertex τ0)
            = p * intPairing (F.ray tRay) (P.vertex τ0) := by
          unfold intPairing; rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := congrFun hwx_ray k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
          rw [← add_mul, hk, mul_assoc]
        linarith
      have hx0 : D P xRay (P.vertex τ0) = 0 := D_tight P τ0 m_x
      rw [hτ0_w, hx0, hτ0_t] at h0; linarith
    intro q; unfold D
    have hpair : intPairing (F.ray wRay) q + intPairing (F.ray xRay) q = p * intPairing (F.ray tRay) q := by
      unfold intPairing; rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun hwx_ray k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [← add_mul, hk, mul_assoc]
    linarith
  -- Step 2: Show the 2-face `(m_1, m_2)` at `τ0` is missing its unit square corner `1 - e_{j0}`,
  -- hence is a unit triangle on `P`!
  have hmiss_τ0 : ¬ InP P (P.vertex τ0 + F.edgeStep τ0 m_1 + F.edgeStep τ0 m_2) := by
    have heq : P.vertex τ0 + F.edgeStep τ0 m_1 + F.edgeStep τ0 m_2
        = chartPt P σ (fun j => if j = j0 then 0 else 1) := by
      rw [← chartPt_coords P σ (P.vertex τ0 + F.edgeStep τ0 m_1 + F.edgeStep τ0 m_2)]
      congr 1; funext l
      set q := P.vertex τ0 + F.edgeStep τ0 m_1 + F.edgeStep τ0 m_2
      have hqt : D P tRay q = 0 := by
        dsimp only [q]; rw [← chartPt_pair_eq P τ0 hm_1_ne_2, ← hm_t, D_chartPt_coneRay]
        simp [hm_t_ne_1, hm_t_ne_2]
      have hqx : D P xRay q = 0 := by
        dsimp only [q]; rw [← chartPt_pair_eq P τ0 hm_1_ne_2]
        change D P (F.coneRays τ0 m_x) _ = 0
        rw [D_chartPt_coneRay]; simp [hm_x_ne_1, hm_x_ne_2]
      have hq1 : D P y1Ray q = 1 := by
        dsimp only [q]; rw [← chartPt_pair_eq P τ0 hm_1_ne_2, ← hm_1, D_chartPt_coneRay]; simp
      have hq2 : D P y2Ray q = 1 := by
        dsimp only [q]; rw [← chartPt_pair_eq P τ0 hm_1_ne_2, ← hm_2, D_chartPt_coneRay]; simp
      have hqw : D P wRay q = 1 := by have := hwx_P q; rw [hqx, hqt] at this; linarith
      rcases hexh4 l with hl | hl | hl | hl
      · rw [hl]; simp only [↓reduceIte]; exact hqt
      · rw [hl]; simp only [hjw0, ↓reduceIte]; exact hqw
      · rw [hl]; simp only [hj10, ↓reduceIte]; exact hq1
      · rw [hl]; simp only [hj20, ↓reduceIte]; exact hq2
    rw [heq]; exact hmiss3
  have htri : IsUnitTriAt P τ0 m_1 m_2 :=
    (missing_square_iff_unit_triangle P τ0 hm_1_ne_2).mp hmiss_τ0
  obtain ⟨hlen_m1, hlen_m2, hopp_y0, hE_y0_m2⟩ := unit_triangle_data P τ0 hm_1_ne_2 htri
  set y0Ray := oppRay F τ0 m_1
  let yRay : Fin 3 → F.RayIdx := ![y0Ray, y1Ray, y2Ray]
  let b : ℤ := -E F y0Ray (F.edgeStep τ0 m_x)
  let c : ℤ := -E F y0Ray (F.edgeStep τ0 m_t)
  have hy_ray_sum : ∑ i : Fin 3, F.ray (yRay i) = b • F.ray xRay + c • F.ray tRay := by
    refine eq_of_intPairing_edgeStep τ0 fun m => ?_
    have hlhs : intPairing (∑ i : Fin 3, F.ray (yRay i)) (F.edgeStep τ0 m)
        = E F y0Ray (F.edgeStep τ0 m) + E F y1Ray (F.edgeStep τ0 m) + E F y2Ray (F.edgeStep τ0 m) := by
      rw [Fin.sum_univ_three]
      simp only [yRay, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        intPairing, E, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hrhs : intPairing (b • F.ray xRay + c • F.ray tRay) (F.edgeStep τ0 m)
        = b * E F xRay (F.edgeStep τ0 m) + c * E F tRay (F.edgeStep τ0 m) := by
      simp [intPairing, E, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hlhs, hrhs]
    rcases hτ0_exhaust m with hm | hm | hm | hm
    · rw [hm]
      have h1 : E F y1Ray (F.edgeStep τ0 m_t) = 0 := by
        unfold E; rw [← hm_1, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_1.symm]
      have h2 : E F y2Ray (F.edgeStep τ0 m_t) = 0 := by
        unfold E; rw [← hm_2, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_2.symm]
      have hx : E F xRay (F.edgeStep τ0 m_t) = 0 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_x.symm]
      have ht : E F tRay (F.edgeStep τ0 m_t) = -1 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep]; simp
      rw [h1, h2, hx, ht]; dsimp only [c]; ring
    · rw [hm]
      have h1 : E F y1Ray (F.edgeStep τ0 m_x) = 0 := by
        unfold E; rw [← hm_1, F.intPairing_coneRay_edgeStep, ite_eq_right hm_x_ne_1.symm]
      have h2 : E F y2Ray (F.edgeStep τ0 m_x) = 0 := by
        unfold E; rw [← hm_2, F.intPairing_coneRay_edgeStep, ite_eq_right hm_x_ne_2.symm]
      have hx : E F xRay (F.edgeStep τ0 m_x) = -1 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep]; simp [m_x]
      have ht : E F tRay (F.edgeStep τ0 m_x) = 0 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_x]
      rw [h1, h2, hx, ht]; dsimp only [b]; ring
    · rw [hm]
      have h0 : E F y0Ray (F.edgeStep τ0 m_1) = 1 := E_oppRay_edgeStep F τ0 m_1
      have h1 : E F y1Ray (F.edgeStep τ0 m_1) = -1 := by
        unfold E; rw [← hm_1, F.intPairing_coneRay_edgeStep]; simp
      have h2 : E F y2Ray (F.edgeStep τ0 m_1) = 0 := by
        unfold E; rw [← hm_2, F.intPairing_coneRay_edgeStep, ite_eq_right hm_1_ne_2.symm]
      have hx : E F xRay (F.edgeStep τ0 m_1) = 0 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_x_ne_1]
      have ht : E F tRay (F.edgeStep τ0 m_1) = 0 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_1]
      rw [h0, h1, h2, hx, ht]; ring
    · rw [hm]
      have h1 : E F y1Ray (F.edgeStep τ0 m_2) = 0 := by
        unfold E; rw [← hm_1, F.intPairing_coneRay_edgeStep, ite_eq_right hm_1_ne_2]
      have h2 : E F y2Ray (F.edgeStep τ0 m_2) = -1 := by
        unfold E; rw [← hm_2, F.intPairing_coneRay_edgeStep]; simp
      have hx : E F xRay (F.edgeStep τ0 m_2) = 0 := by
        unfold E xRay oppRay; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_x_ne_2]
      have ht : E F tRay (F.edgeStep τ0 m_2) = 0 := by
        unfold E; rw [← hm_t, F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_2]
      rw [hE_y0_m2, h1, h2, hx, ht]; ring
  -- Step 3: Build the 3 near cones `τ0, τ1, τ2` and 3 far cones `σ0 = σ, σ1, σ2`!
  set τ1 := F.adj τ0 m_1
  set τ2 := F.adj τ0 m_2
  obtain ⟨t1, ht1⟩ := F.adj_shares τ0 m_1 m_t hm_t_ne_1
  obtain ⟨x1, hx1⟩ := F.adj_shares τ0 m_1 m_x hm_x_ne_1
  obtain ⟨y2_1, hy2_1⟩ := F.adj_shares τ0 m_1 m_2 hm_1_ne_2.symm
  set y0_1 := oppIdx F τ0 m_1
  obtain ⟨t2, ht2⟩ := F.adj_shares τ0 m_2 m_t hm_t_ne_2
  obtain ⟨x2, hx2⟩ := F.adj_shares τ0 m_2 m_x hm_x_ne_2
  obtain ⟨y1_2, hy1_2⟩ := F.adj_shares τ0 m_2 m_1 hm_1_ne_2
  set y0_2 := oppIdx F τ0 m_2
  -- Show `x1 ≠ t1, x1 ≠ y0_1, x1 ≠ y2_1` and build `σ1 = F.adj τ1 x1`!
  have ht1_ne_x1 : t1 ≠ x1 := fun e =>
    oppRay_ne_coneRays F σ jw j0 (hm_t.symm.trans (ht1.symm.trans (by rw [e]; exact hx1)))
  have hy2_1_ne_x1 : y2_1 ≠ x1 := fun e =>
    oppRay_ne_coneRays F σ jw j2 (hm_2.symm.trans (hy2_1.symm.trans (by rw [e]; exact hx1)))
  have hy0_1_ne_x1 : y0_1 ≠ x1 := fun e =>
    oppRay_ne_coneRays F τ0 m_1 m_x (by rw [← hx1, ← e]; rfl)
  set σ1 := F.adj τ1 x1
  obtain ⟨t1', ht1'⟩ := F.adj_shares τ1 x1 t1 ht1_ne_x1
  obtain ⟨y0_1', hy0_1'⟩ := F.adj_shares τ1 x1 y0_1 hy0_1_ne_x1
  obtain ⟨y2_1', hy2_1'⟩ := F.adj_shares τ1 x1 y2_1 hy2_1_ne_x1
  have hw_σ1 : wRay = oppRay F τ1 x1 := by
    have hτ1_t : D P tRay (P.vertex τ1) = 0 := by rw [← hm_t, ← ht1, D_tight]
    have hτ1_x : D P xRay (P.vertex τ1) = 0 := by change D P (F.coneRays τ0 m_x) _ = 0; rw [← hx1, D_tight]
    have hτ1_w : D P wRay (P.vertex τ1) = 1 := by have := hwx_P (P.vertex τ1); rw [hτ1_x, hτ1_t] at this; linarith
    have hσ1_t : D P tRay (P.vertex σ1) = 0 := by rw [← hm_t, ← ht1, ← ht1', D_tight]
    have hσ1_x : 1 ≤ D P xRay (P.vertex σ1) := by
      have : F.coneRays τ1 x1 = xRay := hx1
      rw [← this]; exact P.edgeLength_pos τ1 x1
    have hσ1_w0 : D P wRay (P.vertex σ1) = 0 := by
      have := hwx_P (P.vertex σ1); have hnn := InP.vert P σ1 wRay; rw [hσ1_t] at this; omega
    exact eq_oppRay_of_tight_adj (by omega) hσ1_w0
  -- Symmetrically build `σ2 = F.adj τ2 x2`!
  have ht2_ne_x2 : t2 ≠ x2 := fun e =>
    oppRay_ne_coneRays F σ jw j0 (hm_t.symm.trans (ht2.symm.trans (by rw [e]; exact hx2)))
  have hy1_2_ne_x2 : y1_2 ≠ x2 := fun e =>
    oppRay_ne_coneRays F σ jw j1 (hm_1.symm.trans (hy1_2.symm.trans (by rw [e]; exact hx2)))
  have hy0_2_ne_x2 : y0_2 ≠ x2 := fun e =>
    oppRay_ne_coneRays F τ0 m_2 m_x (by rw [← hx2, ← e]; rfl)
  set σ2 := F.adj τ2 x2
  obtain ⟨t2', ht2'⟩ := F.adj_shares τ2 x2 t2 ht2_ne_x2
  obtain ⟨y0_2', hy0_2'⟩ := F.adj_shares τ2 x2 y0_2 hy0_2_ne_x2
  obtain ⟨y1_2', hy1_2'⟩ := F.adj_shares τ2 x2 y1_2 hy1_2_ne_x2
  have hw_σ2 : wRay = oppRay F τ2 x2 := by
    have hτ2_t : D P tRay (P.vertex τ2) = 0 := by rw [← hm_t, ← ht2, D_tight]
    have hτ2_x : D P xRay (P.vertex τ2) = 0 := by change D P (F.coneRays τ0 m_x) _ = 0; rw [← hx2, D_tight]
    have hτ2_w : D P wRay (P.vertex τ2) = 1 := by have := hwx_P (P.vertex τ2); rw [hτ2_x, hτ2_t] at this; linarith
    have hσ2_t : D P tRay (P.vertex σ2) = 0 := by rw [← hm_t, ← ht2, ← ht2', D_tight]
    have hσ2_x : 1 ≤ D P xRay (P.vertex σ2) := by
      have : F.coneRays τ2 x2 = xRay := hx2
      rw [← this]; exact P.edgeLength_pos τ2 x2
    have hσ2_w0 : D P wRay (P.vertex σ2) = 0 := by
      have := hwx_P (P.vertex σ2); have hnn := InP.vert P σ2 wRay; rw [hσ2_t] at this; omega
    exact eq_oppRay_of_tight_adj (by omega) hσ2_w0
  -- Check `y0Ray` is not in `σ`, `y1Ray` is not in `σ1`, `y2Ray` is not in `σ2`!
  have hy0_not_σ : ∀ l : Fin 4, F.coneRays σ l ≠ y0Ray := by
    intro l hl
    rcases hexh4 l with rfl | rfl | rfl | rfl
    · exact oppRay_ne_coneRays F τ0 m_1 m_t (hm_t.trans hl)
    · -- `wRay ≠ y0Ray`: at `τ0`, `D P wRay = 1` while `D P y0Ray = 1`, wait: at `σ`, `D P wRay = 0`!
      -- Could `wRay = y0Ray`? At `τ1`, `D P y0Ray = 0` while `D P wRay = 1`!
      have h0 : D P y0Ray (P.vertex τ1) = 0 := D_tight P τ1 y0_1
      have hτ1_t : D P tRay (P.vertex τ1) = 0 := by rw [← hm_t, ← ht1, D_tight]
      have hτ1_x : D P xRay (P.vertex τ1) = 0 := by change D P (F.coneRays τ0 m_x) _ = 0; rw [← hx1, D_tight]
      have h1 : D P wRay (P.vertex τ1) = 1 := by have := hwx_P (P.vertex τ1); rw [hτ1_x, hτ1_t] at this; linarith
      rw [← hl] at h0; change D P wRay (P.vertex τ1) = 0 at h0; omega
    · exact oppRay_ne_coneRays F τ0 m_1 m_1 (hm_1.trans hl)
    · exact oppRay_ne_coneRays F τ0 m_1 m_2 (hm_2.trans hl)
  have hy1_not_σ1 : ∀ l : Fin 4, F.coneRays σ1 l ≠ y1Ray := by
    intro l hl
    rcases adj_coneRays_eq_opp_or_shared F τ1 x1 l with rfl | ⟨m, _, hml⟩
    · have h : wRay = y1Ray := hw_σ1.trans hl
      exact hjw1 (F.coneRays_injective σ h)
    · exact F.adj_not_mem τ0 m_1 m ((hml.symm.trans hl).trans hm_1.symm)
  have hy2_not_σ2 : ∀ l : Fin 4, F.coneRays σ2 l ≠ y2Ray := by
    intro l hl
    rcases adj_coneRays_eq_opp_or_shared F τ2 x2 l with rfl | ⟨m, _, hml⟩
    · have h : wRay = y2Ray := hw_σ2.trans hl
      exact hjw2 (F.coneRays_injective σ h)
    · exact F.adj_not_mem τ0 m_2 m ((hml.symm.trans hl).trans hm_2.symm)
  -- Package `TriangularPrism4 F`!
  let tp : TriangularPrism4 F :=
    { tRay := tRay
      xRay := xRay
      wRay := wRay
      yRay := yRay
      p := p
      b := b
      c := c
      wx_ray_sum := hwx_ray
      y_ray_sum := hy_ray_sum
      nearCone := ![τ0, τ1, τ2]
      nearTSlot := ![m_t, t1, t2]
      nearXSlot := ![m_x, x1, x2]
      nearYSlot := ![![m_t, m_1, m_2], ![y0_1, t1, y2_1], ![y0_2, y1_2, t2]]
      near_t := fun i => by match i with | 0 => exact hm_t | 1 => exact ht1.trans hm_t | 2 => exact ht2.trans hm_t
      near_x := fun i => by match i with | 0 => rfl | 1 => exact hx1 | 2 => exact hx2
      near_y := fun i k hki => by
        match i, k with
        | 0, 0 => exact (hki rfl).elim
        | 0, 1 => exact hm_1
        | 0, 2 => exact hm_2
        | 1, 0 => rfl
        | 1, 1 => exact (hki rfl).elim
        | 1, 2 => exact hy2_1.trans hm_2
        | 2, 0 => exact hopp_y0.symm
        | 2, 1 => exact hy1_2.trans hm_1
        | 2, 2 => exact (hki rfl).elim
      near_y_not := fun i l => by
        match i with
        | 0 => exact oppRay_ne_coneRays F τ0 m_1 l
        | 1 => exact fun h => F.adj_not_mem τ0 m_1 l (h.trans hm_1.symm)
        | 2 => exact fun h => F.adj_not_mem τ0 m_2 l (h.trans hm_2.symm)
      farCone := ![σ, σ1, σ2]
      farTSlot := ![j0, t1', t2']
      farWSlot := ![jw, oppIdx F τ1 x1, oppIdx F τ2 x2]
      farYSlot := ![![j0, j1, j2], ![y0_1', t1', y2_1'], ![y0_2', y1_2', t2']]
      far_t := fun i => by
        match i with
        | 0 => rfl
        | 1 => exact ht1'.trans (ht1.trans hm_t)
        | 2 => exact ht2'.trans (ht2.trans hm_t)
      far_w := fun i => by
        match i with
        | 0 => rfl
        | 1 => exact hw_σ1.symm
        | 2 => exact hw_σ2.symm
      far_y := fun i k hki => by
        match i, k with
        | 0, 0 => exact (hki rfl).elim
        | 0, 1 => rfl
        | 0, 2 => rfl
        | 1, 0 => exact hy0_1'
        | 1, 1 => exact (hki rfl).elim
        | 1, 2 => exact hy2_1'.trans (hy2_1.trans hm_2)
        | 2, 0 => exact hy0_2'.trans hopp_y0.symm
        | 2, 1 => exact hy1_2'.trans (hy1_2.trans hm_1)
        | 2, 2 => exact (hki rfl).elim
      far_y_not := fun i l => by
        match i with
        | 0 => exact hy0_not_σ l
        | 1 => exact hy1_not_σ1 l
        | 2 => exact hy2_not_σ2 l
      w_ne_x := oppRay_ne_coneRays F σ jw jw
      w_ne_t := fun h => hjw0 (F.coneRays_injective σ h)
      x_ne_t := (oppRay_ne_coneRays F σ jw j0).symm }
  have hAP : tp.A P = 1 := by
    have h1 := tp.wx_sum P (P.vertex τ0)
    have h2 := hwx_P (P.vertex τ0)
    linarith
  have haP : tp.a P = 1 := by
    have hms := tp.y_sum P (P.vertex τ0)
    have hx0 : D P tp.xRay (P.vertex τ0) = 0 := D_tight P τ0 m_x
    have ht0 : D P tp.tRay (P.vertex τ0) = 0 := hτ0_t
    have hy1 : D P (tp.yRay 1) (P.vertex τ0) = 0 := by change D P y1Ray _ = 0; rw [← hm_1, D_tight]
    have hy2 : D P (tp.yRay 2) (P.vertex τ0) = 0 := by change D P y2Ray _ = 0; rw [← hm_2, D_tight]
    have hy0 : D P (tp.yRay 0) (P.vertex τ0) = 1 := by
      change D P y0Ray (P.vertex τ0) = 1; rw [D_oppRay_eq_edgeLength, hlen_m1]
    rw [Fin.sum_univ_three, hy0, hy1, hy2, hx0, ht0] at hms; omega
  have hb_ge1 : 1 ≤ tp.b := by
    -- Test `NoMarkedTriAt` at `q = P.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2 ∈ P`!
    let q := P.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2
    have hqP : InP P q := (hNoMark j1 j2 hj12).1
    have hqt : D P tp.tRay q = 0 := by
      dsimp only [q]; rw [← chartPt_pair_eq P σ hj12]; change D P (F.coneRays σ j0) _ = 0
      rw [D_chartPt_coneRay]; simp [hj10.symm, hj20.symm]
    have hqw : D P tp.wRay q = 0 := by
      dsimp only [q]; rw [← chartPt_pair_eq P σ hj12]; change D P (F.coneRays σ jw) _ = 0
      rw [D_chartPt_coneRay]; simp [hjw1, hjw2]
    have hqx : D P tp.xRay q = 1 := by have := tp.wx_sum P q; rw [hqw, hqt, hAP] at this; linarith
    have hq1 : D P (tp.yRay 1) q = 1 := by
      dsimp only [q]; rw [← chartPt_pair_eq P σ hj12]; change D P (F.coneRays σ j1) _ = 1
      rw [D_chartPt_coneRay]; simp
    have hq2 : D P (tp.yRay 2) q = 1 := by
      dsimp only [q]; rw [← chartPt_pair_eq P σ hj12]; change D P (F.coneRays σ j2) _ = 1
      rw [D_chartPt_coneRay]; simp
    have hq0 := hqP (tp.yRay 0)
    have hms := tp.y_sum P q
    rw [Fin.sum_univ_three, hq1, hq2, hqx, hqt, haP] at hms; omega
  have hc_ge_neg1 : -1 ≤ tp.c := by
    let q := P.vertex τ0 + F.edgeStep τ0 m_t
    have hqP : InP P q := InP.step P τ0 m_t
    have hqt : D P tp.tRay q = 1 := by
      dsimp only [q]; change D P tRay _ = 1; rw [← hm_t, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; simp
    have hqx : D P tp.xRay q = 0 := by
      dsimp only [q]; change D P (F.coneRays τ0 m_x) _ = 0; rw [D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_x.symm]; simp
    have hq1 : D P (tp.yRay 1) q = 0 := by
      dsimp only [q]; change D P y1Ray _ = 0; rw [← hm_1, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_1.symm]; simp
    have hq2 : D P (tp.yRay 2) q = 0 := by
      dsimp only [q]; change D P y2Ray _ = 0; rw [← hm_2, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep, ite_eq_right hm_t_ne_2.symm]; simp
    have hq0 := hqP (tp.yRay 0)
    have hms := tp.y_sum P q
    rw [Fin.sum_univ_three, hq1, hq2, hqx, hqt, haP] at hms; omega
  exact ⟨tp, rfl, hAP, haP, hb_ge1, hc_ge_neg1⟩

end TriangularPrism

/-! ### 6. Master Theorem: Proposition `unmarked` (Appendix B) -/

section MasterTheorem

/-- One-sided helper: when `[0, 1]^4` fails on `P` at an unmarked cone `σ` (for interior `z`),
    either `Split P Q z` or `UnmarkedBoxAt P Q z σ`. -/
private theorem unmarked_failing_P {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (σ : F.ConeIdx) (hNoMark : NoMarkedTriAt P Q σ)
    (hfail : ∃ T : Finset (Fin 4), ¬ InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0)))
    (hNarrow1 : (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧
      ((∀ x, ∑ r ∈ M, D P r x = 2) ∨ (∀ x, ∑ r ∈ M, D Q r x = 2))) → Split P Q z) :
    Split P Q z ∨ UnmarkedBoxAt P Q z σ := by
  by_cases h3 : ∃ j0 : Fin 4, ¬ InP P (chartPt P σ (fun j => if j = j0 then 0 else 1))
  · -- **Appendix B.1:** Some 3-face corner `1 - e_{j0}` fails on `P`!
    obtain ⟨j0, hmiss3⟩ := h3
    by_cases hreach2 : ∀ k : Fin 3, ∃ τ : F.ConeIdx,
        D P (F.coneRays σ j0) (P.vertex τ) = 0 ∧
        2 ≤ D P (F.coneRays σ (otherThree j0 k)) (P.vertex τ)
    · -- Subcase 2A: `2 Δ_3` tetrahedral facet!
      obtain ⟨sf, hσ, _, haP, haQ⟩ := build_two_tet_of_threeface hNoMark j0 hmiss3 hreach2
      exact two_tet_box_or_split hz hpos σ sf hσ haP haQ hNarrow1
    · -- Subcase 2B: Triangular prism!
      push Not at hreach2
      obtain ⟨k_w, hk_w⟩ := hreach2
      have hwidth1 : ∀ τ : F.ConeIdx, D P (F.coneRays σ j0) (P.vertex τ) = 0 →
          D P (F.coneRays σ (otherThree j0 k_w)) (P.vertex τ) ≤ 1 := fun τ h0 => by
        have := hk_w τ h0; omega
      obtain ⟨tp, hσ, hAP, haP, hb, hc⟩ := build_triangular_prism hNoMark j0 hmiss3 k_w hwidth1
      exact triangular_prism_box_or_split hz hpos σ tp hσ hAP haP hb hc hNarrow1
  · -- **Appendix B.2:** All proper corners of `[0, 1]^4` occur in `P`, while `1 ∉ P`!
    push Not at h3
    have hproper : ∀ T : Finset (Fin 4), T ≠ Finset.univ →
        InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0)) := by
      intro T hT_ne
      have hcard_lt : T.card < 4 := by
        have hle : T.card ≤ 4 := by simpa [Fintype.card_fin] using Finset.card_le_univ T
        have hne4 : T.card ≠ 4 := fun h4 => hT_ne (Finset.eq_univ_of_card T (by simpa using h4))
        omega
      interval_cases hcard : T.card
      · have hT0 : T = ∅ := Finset.card_eq_zero.mp hcard
        subst hT0
        convert InP.vert P σ using 1; unfold chartPt; simp
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
        convert InP.step P σ j using 1; unfold chartPt; simp
      · obtain ⟨j1, j2, hne, rfl⟩ := Finset.card_eq_two.mp hcard
        rw [chartPt_pair_eq P σ hne]; exact (hNoMark j1 j2 hne).1
      · -- `T.card = 3`, so `T = Finset.univ.erase j0` for the unique `j0 ∉ T`!
        have hcomp_card : (Finset.univ \ T).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
        obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hcomp_card
        have hj0_not : j0 ∉ T := (Finset.mem_sdiff.mp (hj0_eq ▸ Finset.mem_singleton_self j0)).2
        have hmem_iff : ∀ j : Fin 4, j ∈ T ↔ j ≠ j0 := fun j => by
          constructor
          · intro hj h; subst h; exact hj0_not hj
          · intro hne
            by_contra hnot
            have : j ∈ ({j0} : Finset (Fin 4)) := hj0_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩
            exact hne (Finset.mem_singleton.mp this)
        convert h3 j0 using 2; ext j
        by_cases hj : j = j0
        · simp [hj, hj0_not]
        · simp [hj, (hmem_iff j).mpr hj]
    have hmiss : ¬ InP P (chartPt P σ (fun _ => 1)) := by
      obtain ⟨T, hT⟩ := hfail
      by_cases hTu : T = Finset.univ
      · subst hTu; simpa using hT
      · exact (hT (hproper T hTu)).elim
    exact Or.inl (missing_middle_corner_case hz σ hproper hmiss hNarrow1)

/-- **Proposition `unmarked` (Appendix B of `Oda_4D_Simplified.tex`):**
    At any matched vertex `σ : F.ConeIdx` incident to no marked triangle (`NoMarkedTriAt P Q σ`),
    assuming Proposition `narrow`(1) (`hNarrow1`), either `Split P Q z` holds globally or a local
    unimodular 4D box placement `UnmarkedBoxAt P Q z σ` exists at `σ`. -/
theorem unmarked_vertex_box_or_split {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z)
    (σ : F.ConeIdx) (hNoMark : NoMarkedTriAt P Q σ)
    (hNarrow1 : (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧
      ((∀ x, ∑ r ∈ M, D P r x = 2) ∨ (∀ x, ∑ r ∈ M, D Q r x = 2))) → Split P Q z) :
    Split P Q z ∨ UnmarkedBoxAt P Q z σ := by
  by_cases hbd : ∃ r : F.RayIdx, D (P.add Q) r z = 0
  · obtain ⟨r, hr⟩ := hbd
    exact Or.inl (depth_zero_split_4d P Q r z hz hr)
  · push Not at hbd
    have hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z := fun r => by
      have := hz r; have := hbd r; omega
    by_cases hP_all : ∀ T : Finset (Fin 4), InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0))
    · by_cases hQ_all : ∀ T : Finset (Fin 4), InP Q (chartPt Q σ (fun j => if j ∈ T then 1 else 0))
      · exact Or.inr (hasBoxAt_unitCube4 hpos σ hP_all hQ_all)
      · push Not at hQ_all
        have hposQ : ∀ r : F.RayIdx, 1 ≤ D (Q.add P) r z := fun r => by rw [D_add_comm']; exact hpos r
        have hNarrowQ : (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧
            ((∀ x, ∑ r ∈ M, D Q r x = 2) ∨ (∀ x, ∑ r ∈ M, D P r x = 2))) → Split Q P z :=
          fun ⟨M, hM, hsum⟩ => (hNarrow1 ⟨M, hM, hsum.symm⟩).flip
        rcases unmarked_failing_P (inP_add_comm' hz) hposQ σ hNoMark.symm hQ_all hNarrowQ with hsp | hbox
        · exact Or.inl hsp.flip
        · exact Or.inr hbox.symm
    · push Not at hP_all
      exact unmarked_failing_P hz hpos σ hNoMark hP_all hNarrow1

end MasterTheorem

end Oda4D


