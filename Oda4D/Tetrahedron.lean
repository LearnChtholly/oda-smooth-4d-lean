/-
  Oda4D/Tetrahedron.lean
  Formalization of Marked Tetrahedra (Sections 4.1–4.2, 6, and 7 of `Oda_4D_Simplified.tex`):
  - Reusable predicates: `HasConeBox`, `TetNarrowSumTwo`, `NarrowSimplexMid`, `MarkedTet`
  - Slope positivity (`marked_tet_slope_pos`), transverse width ≥ 3 (`simplex_facet_width_ge_three`),
    full simplex sections on active groups (`full_simplex_on_group_zero`, `full_simplex_on_group_one`),
    outside target lower bound Eq. (6) (`outside_target_sum_ge_three`),
    and depth lower bound ≥ 5 (`marked_tet_depth_ge_five`)
  - Missing unit square → unit triangle, shared-edge terminal marked tetrahedron `S'`,
    and universal smooth 2-face turning (`smooth_twoface_turning`)
  - 2-face smooth fan `faceFan2` and "An exceptional tetrahedron" (`exceptional_tetrahedron_split`)
  - Section 6 (`marked_tet_section6_box`): `b ≥ 2` and `b = 1` without active triple
  - Section 7 (`marked_tet_section7_box`): `b = 1` with an active triple `C` (Sec. 7.1 & 7.2)
  - Master theorem: `marked_tetrahedron_box_or_split`
-/
import Oda4D.Defs
import Oda4D.Combinatorics
import Oda4D.Geometry
import Oda4D.Criteria
import Oda4D.BoxTemplates
import Oda4D.LinkFan4D
import CommonFan.LowDimension
import Mathlib.LinearAlgebra.AffineSpace.Independent

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  mem_convexHull_range_iff_exists_weights)

/-! ### 1. Reusable Predicates and Core Helpers -/

/-- A local unimodular 4D box placement exists at maximal cone `σ` for `(P, Q, z)`. -/
def HasConeBox {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) (σ : F.ConeIdx) : Prop :=
  ∃ (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4),
    (∀ S : Finset (Fin 4), InP P (chartPt P σ (fun j => T.pCorner S (π.symm j)))) ∧
    (∀ S : Finset (Fin 4), InP Q (chartPt Q σ (fun j => T.qCorner S (π.symm j)))) ∧
    (∀ k : Fin 4, T.cost k ≤ D (P.add Q) (F.coneRays σ (π k)) z)

lemma D_add_comm {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (z : Fin d → ℤ) : D (Q.add P) r z = D (P.add Q) r z := by
  simp only [D, SmoothPolytopeD.add]; ring

lemma inP_add_comm {d : ℕ} {F : SmoothFanD d} {P Q : SmoothPolytopeD F} {z : Fin d → ℤ}
    (hz : InP (P.add Q) z) : InP (Q.add P) z := fun r => by
  rw [D_add_comm]; exact hz r

lemma HasConeBox.symm {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (h : HasConeBox Q P z σ) : HasConeBox P Q z σ := by
  obtain ⟨T, π, hQ, hP, hcost⟩ := h
  refine ⟨T.swap, π, hP, hQ, fun k => ?_⟩
  simpa [D_add_comm] using hcost k

/-- Providing a box at every maximal cone of `F` decomposes `z` via `box_criterion_templates`. -/
theorem split_of_forall_hasConeBox {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (h : ∀ σ : F.ConeIdx, HasConeBox P Q z σ) : Split P Q z := by
  choose T π hP hQ hcost using h
  exact box_criterion_templates T π hP hQ hcost

/-- **Proposition 4.1(1) (`narrow`(1))**: At least three distinct primitive facet slacks on `L`
    have constant sum `2`. -/
def TetNarrowSumTwo {F : SmoothFanD 4} (L : SmoothPolytopeD F) : Prop :=
  ∃ s : Finset F.RayIdx, 3 ≤ s.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ s, D L r x = 2

/-- **Proposition 4.1(2) (`narrow`(2))**: `L` has parallel opposite facets `r0, r1` of width `2`
    (`F.ray r1 = -F.ray r0`, `L.h r0 + L.h r1 = 2`) whose middle section `slice L r0 1` is a
    lattice 3-simplex. -/
def NarrowSimplexMid {F : SmoothFanD 4} (L : SmoothPolytopeD F) : Prop :=
  ∃ (r0 r1 : F.RayIdx) (v : Fin 4 → Fin 4 → ℤ),
    F.ray r1 = -F.ray r0 ∧ L.h r0 + L.h r1 = 2 ∧
    AffineIndependent ℝ (fun k : Fin 4 => toReal (v k)) ∧
    slice L r0 1 = convexHull ℝ (Set.range (fun k : Fin 4 => toReal (v k)))

/-- A marked tetrahedron facet: a 4D simplex facet `S` of length `1` on `P` or `Q`. -/
def MarkedTet {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (S : SimplexFacet F) : Prop :=
  S.a P = 1 ∨ S.a Q = 1

/-! #### Elementary Algebraic, Simplex, and Chart Helpers -/

lemma intPairing_neg_left_4d {d : ℕ} (u x : Fin d → ℤ) :
    intPairing (-u) x = -intPairing u x := by
  simp [intPairing, Finset.sum_neg_distrib]

lemma D_add_pt {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (p q : Fin d → ℤ) :
    D (P.add Q) r (p + q) = D P r p + D Q r q := by
  simp only [D, SmoothPolytopeD.add, intPairing_add_right]; ring

lemma sameStopGroup_equivalence {d : ℕ} {F : SmoothFanD d} (S : SimplexFacet F)
    (L : SmoothPolytopeD F) (m : ℤ) : Equivalence (S.sameStopGroup L m) where
  refl _ := Or.inl rfl
  symm := by
    rintro a b (rfl | ⟨ha, hb, hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, ha, hr.symm⟩
  trans := by
    rintro a b c (rfl | ⟨ha, hb, hr1⟩) (rfl | ⟨hb', hc, hr2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb', hc, hr2⟩
    · exact Or.inr ⟨ha, hb, hr1⟩
    · exact Or.inr ⟨ha, hc, hr1.trans hr2⟩

/-- Four lattice points in `ℤ^4` whose slacks on four rays `s : Fin 4 → F.RayIdx` form a
    positive diagonal matrix `A • I_4` (`1 ≤ A`) are affinely independent in `ℝ^4`. -/
lemma affineIndependent_of_simplex_slacks {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (s : Fin 4 → F.RayIdx) (v : Fin 4 → Fin 4 → ℤ) (A : ℤ) (hA : 1 ≤ A)
    (hdiag : ∀ k l : Fin 4, D L (s l) (v k) = if l = k then A else 0) :
    AffineIndependent ℝ (fun k : Fin 4 => toReal (v k)) := by
  rw [affineIndependent_iff]
  intro t w hw0 hcomb l hl
  have hsum_zero : ∑ k ∈ t, w k • toReal (v k) = 0 := hcomb
  have hpair0 : pairing (toReal (F.ray (s l))) (∑ k ∈ t, w k • toReal (v k)) = 0 := by
    rw [hsum_zero]; simp [pairing]
  rw [pairing_sum_right] at hpair0
  have hterm : ∀ k ∈ t, pairing (toReal (F.ray (s l))) (w k • toReal (v k))
      = w k * (L.h (s l) : ℝ) - w k * (if l = k then (A : ℝ) else 0) := by
    intro k _
    rw [pairing_smul_right, pairing_toReal]
    have hd := hdiag k l
    unfold D at hd
    have hdr : (L.h (s l) : ℝ) - (intPairing (F.ray (s l)) (v k) : ℝ)
        = if l = k then (A : ℝ) else 0 := by
      split_ifs at hd ⊢
      · exact_mod_cast hd
      · exact_mod_cast hd
    have hmul := congrArg (w k * ·) hdr
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hw0, zero_mul,
    zero_sub, neg_eq_zero] at hpair0
  have hsingle : ∑ k ∈ t, w k * (if l = k then (A : ℝ) else 0) = w l * (A : ℝ) := by
    have h1 : ∀ k ∈ t, w k * (if l = k then (A : ℝ) else 0) = if k = l then w l * (A : ℝ) else 0 := by
      intro k _
      by_cases hkl : k = l
      · subst hkl; simp
      · have hlk : l ≠ k := Ne.symm hkl; simp [hkl, hlk]
    rw [Finset.sum_congr rfl h1]
    simp [hl]
  rw [hsingle] at hpair0
  have hA_ne : (A : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  exact (mul_eq_zero.mp hpair0).resolve_right hA_ne

/-- If two real points `x, y ∈ ℝ^4` agree on `DR L S.xRay` and on `DR L (S.yRay k)` for all
    `k ≠ l`, then `x = y`. -/
lemma eq_of_DR_simplex_eq {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (l : Fin 4) {x y : Fin 4 → ℝ}
    (hx : DR L S.xRay x = DR L S.xRay y)
    (hy : ∀ k : Fin 4, k ≠ l → DR L (S.yRay k) x = DR L (S.yRay k) y) : x = y := by
  rw [← chartPtR_coords L (S.baseCone l) x, ← chartPtR_coords L (S.baseCone l) y]
  congr 1; funext idx
  set r := (S.basePerm l).symm idx
  have hidx : idx = S.basePerm l r := ((S.basePerm l).apply_symm_apply idx).symm
  have hray : F.coneRays (S.baseCone l) idx = if r = l then S.xRay else S.yRay r := by
    conv_lhs => rw [hidx]
    exact S.baseCone_ray l r
  rw [hray]
  split_ifs with hrl
  · exact hx
  · exact hy r hrl

/-- Integer version of `eq_of_DR_simplex_eq`: matching `x` and `y_k` (`k ≠ l`) identifies points. -/
lemma eq_of_D_simplex_eq {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (l : Fin 4) {p q : Fin 4 → ℤ}
    (hx : D L S.xRay p = D L S.xRay q)
    (hy : ∀ k : Fin 4, k ≠ l → D L (S.yRay k) p = D L (S.yRay k) q) : p = q := by
  apply toReal_injective
  refine eq_of_DR_simplex_eq S L l ?_ ?_
  · simp [DR_toReal, hx]
  · intro k hkl; simp [DR_toReal, hy k hkl]

/-- Construct the canonical permutation `π : Fin 4 ≃ Fin 4` at `S.baseCone l` mapping
    `(0, 1, 2, 3) ↦ (xRay, yRay i, yRay h, yRay k)`. -/
def baseChartPerm {F : SmoothFanD 4} (S : SimplexFacet F) (l i h k : Fin 4)
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k) : Fin 4 ≃ Fin 4 :=
  equivOfFour (S.xIdx l) (S.basePerm l i) (S.basePerm l h) (S.basePerm l k)
    (fun e => hil.symm ((S.basePerm l).injective e))
    (fun e => hhl.symm ((S.basePerm l).injective e))
    (fun e => hkl.symm ((S.basePerm l).injective e))
    (fun e => hih ((S.basePerm l).injective e))
    (fun e => hik ((S.basePerm l).injective e))
    (fun e => hhk ((S.basePerm l).injective e))

lemma coneRays_baseChartPerm {F : SmoothFanD 4} (S : SimplexFacet F) (l i h k : Fin 4)
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k) :
    let π := baseChartPerm S l i h k hil hhl hkl hih hik hhk
    F.coneRays (S.baseCone l) (π 0) = S.xRay ∧
    F.coneRays (S.baseCone l) (π 1) = S.yRay i ∧
    F.coneRays (S.baseCone l) (π 2) = S.yRay h ∧
    F.coneRays (S.baseCone l) (π 3) = S.yRay k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [baseChartPerm]
  · simpa [baseChartPerm] using S.coneRays_yIdx l i hil
  · simpa [baseChartPerm] using S.coneRays_yIdx l h hhl
  · simpa [baseChartPerm] using S.coneRays_yIdx l k hkl

/-- Convert a real point in `L.toSet` with integer slacks `(c 0; c 1, c 2, c 3)` on
    `(xRay; yRay i, yRay h, yRay k)` directly into `InP L (chartPt L (S.baseCone l) (c ∘ π⁻¹))`. -/
lemma inP_baseCone_of_slice {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (l i h k : Fin 4)
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    (c : Fin 4 → ℤ)
    (hex : ∃ pt ∈ L.toSet,
      DR L S.xRay pt = (c 0 : ℝ) ∧
      DR L (S.yRay i) pt = (c 1 : ℝ) ∧
      DR L (S.yRay h) pt = (c 2 : ℝ) ∧
      DR L (S.yRay k) pt = (c 3 : ℝ)) :
    let π := baseChartPerm S l i h k hil hhl hkl hih hik hhk
    InP L (chartPt L (S.baseCone l) (fun j => c (π.symm j))) := by
  intro π
  obtain ⟨pt, hptL, hptx, hpti, hpth, hptk⟩ := hex
  have hπ := coneRays_baseChartPerm S l i h k hil hhl hkl hih hik hhk
  have hcoords : ∀ j : Fin 4, DR L (F.coneRays (S.baseCone l) j) pt = (c (π.symm j) : ℝ) := by
    intro j
    obtain ⟨m, rfl⟩ := π.surjective j
    simp only [Equiv.symm_apply_apply]
    rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · rw [show F.coneRays (S.baseCone l) (π 0) = S.xRay from hπ.1]; exact hptx
    · rw [show F.coneRays (S.baseCone l) (π 1) = S.yRay i from hπ.2.1]; exact hpti
    · rw [show F.coneRays (S.baseCone l) (π 2) = S.yRay h from hπ.2.2.1]; exact hpth
    · rw [show F.coneRays (S.baseCone l) (π 3) = S.yRay k from hπ.2.2.2]; exact hptk
  exact (inP_of_mem_toSet_int_slacks hptL (fun j => c (π.symm j)) hcoords).2

/-- Exhaustion of `Fin 4` by four pairwise distinct elements `l, i, h, k`. -/
lemma fin4_exhaust_four {l i h k : Fin 4}
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k) (r : Fin 4) :
    r = l ∨ r = i ∨ r = h ∨ r = k := by
  let S : Finset (Fin 4) := {l, i, h, k}
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hhk]
    · simp [hih, hik]
    · simp [hil.symm, hhl.symm, hkl.symm]
  have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  have hmem : r ∈ S := by rw [huniv]; exact Finset.mem_univ r
  simpa [S] using hmem

/-- Sum over `Fin 4` split along four pairwise distinct indices `l, i, h, k`. -/
lemma sum_fin4_four {M : Type*} [AddCommMonoid M] {l i h k : Fin 4}
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k) (f : Fin 4 → M) :
    ∑ r : Fin 4, f r = f l + f i + f h + f k := by
  let S : Finset (Fin 4) := {l, i, h, k}
  have hcard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hhk]
    · simp [hih, hik]
    · simp [hil.symm, hhl.symm, hkl.symm]
  have huniv : (Finset.univ : Finset (Fin 4)) = S :=
    (Finset.eq_univ_of_card S (by simpa using hcard)).symm
  rw [huniv]
  simp only [S]
  rw [Finset.sum_insert (by simp [hil.symm, hhl.symm, hkl.symm]),
      Finset.sum_insert (by simp [hih, hik]),
      Finset.sum_insert (by simp [hhk]),
      Finset.sum_singleton]
  ac_rfl

/-- Pick the three distinct indices of `Fin 4` other than `l`. -/
lemma exists_other_three (l : Fin 4) :
    ∃ i h k : Fin 4,
      i ≠ l ∧ h ≠ l ∧ k ≠ l ∧ i ≠ h ∧ i ≠ k ∧ h ≠ k :=
  ⟨otherThree l 0, otherThree l 1, otherThree l 2,
    otherThree_ne l 0, otherThree_ne l 1, otherThree_ne l 2,
    fun e => by have := otherThree_injective l e; contradiction,
    fun e => by have := otherThree_injective l e; contradiction,
    fun e => by have := otherThree_injective l e; contradiction⟩

/-- Pick the two distinct indices of `Fin 4` other than distinct `l, i`. -/
lemma exists_other_two {l i : Fin 4} (hil : i ≠ l) :
    ∃ h k : Fin 4, h ≠ l ∧ k ≠ l ∧ i ≠ h ∧ i ≠ k ∧ h ≠ k := by
  obtain ⟨a, b, c, hal, hbl, hcl, hab, hac, hbc⟩ := exists_other_three l
  rcases fin4_exhaust_four hal hbl hcl hab hac hbc i with rfl | rfl | rfl | rfl
  · exact (hil rfl).elim
  · exact ⟨b, c, hbl, hcl, hab, hac, hbc⟩
  · exact ⟨a, c, hal, hcl, hab.symm, hbc, hac⟩
  · exact ⟨a, b, hal, hbl, hac.symm, hbc.symm, hab⟩

/-- Pick the unique index of `Fin 4` distinct from three pairwise distinct indices `l, i, h`. -/
lemma exists_other_one {l i h : Fin 4} (hil : i ≠ l) (hhl : h ≠ l) (hih : i ≠ h) :
    ∃ k : Fin 4, k ≠ l ∧ i ≠ k ∧ h ≠ k := by
  obtain ⟨a, b, hal, hbl, hia, hib, hab⟩ := exists_other_two hil
  rcases fin4_exhaust_four hil hal hbl hia hib hab h with rfl | rfl | rfl | rfl
  · exact (hhl rfl).elim
  · exact (hih rfl).elim
  · exact ⟨b, hbl, hib, hab⟩
  · exact ⟨a, hal, hia, hab.symm⟩

/-- Full-layer helper at `t ∈ {0, 1}` (or any `0 ≤ t ≤ 1`) for a base cone chart. -/
lemma baseCone_full_layer_slice {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (hb : 1 ≤ S.b) (l i h k : Fin 4)
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    {t ci ch ck : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hci : 0 ≤ ci) (hch : 0 ≤ ch) (hck : 0 ≤ ck)
    (hsum : ci + ch + ck ≤ S.a L + S.b * t) :
    ∃ pt ∈ L.toSet,
      DR L S.xRay pt = (t : ℝ) ∧
      DR L (S.yRay i) pt = (ci : ℝ) ∧
      DR L (S.yRay h) pt = (ch : ℝ) ∧
      DR L (S.yRay k) pt = (ck : ℝ) := by
  let Y : Fin 4 → ℝ := fun r =>
    if r = i then (ci : ℝ) else if r = h then (ch : ℝ) else if r = k then (ck : ℝ)
    else ((S.a L + S.b * t - ci - ch - ck : ℤ) : ℝ)
  have haL := S.a_pos L l
  have hY0 : ∀ r : Fin 4, 0 ≤ Y r := fun r => by
    dsimp only [Y]; split_ifs
    · exact_mod_cast hci
    · exact_mod_cast hch
    · exact_mod_cast hck
    · exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L + S.b * t - ci - ch - ck)
  have hYsum : ∑ r : Fin 4, Y r = (S.a L : ℝ) + (S.b : ℝ) * (t : ℝ) := by
    rw [sum_fin4_four hil hhl hkl hih hik hhk]
    dsimp only [Y]
    simp only [hil.symm, hhl.symm, hkl.symm, hih.symm, hik.symm, hhk.symm, ↓reduceIte]
    push_cast; ring
  have hfull : ∀ r : Fin 4, (t : ℝ) ≤ (S.axisLen L r : ℝ) := fun r => by
    have := S.axisLen_pos L r; exact_mod_cast (by omega : t ≤ S.axisLen L r)
  have htot : (0 : ℝ) < (S.a L : ℝ) + (S.b : ℝ) * (t : ℝ) := by
    have : (1 : ℤ) ≤ S.a L + S.b * t := by nlinarith
    have : (1 : ℝ) ≤ (S.a L : ℝ) + (S.b : ℝ) * (t : ℝ) := by exact_mod_cast this
    linarith
  obtain ⟨pt, hptL, hptx, hpty⟩ := S.mem_full_layer L (by exact_mod_cast ht0) hfull htot Y hY0 hYsum
  refine ⟨pt, hptL, hptx, ?_, ?_, ?_⟩
  · rw [hpty i]; simp [Y]
  · rw [hpty h]; simp [Y, hih.symm]
  · rw [hpty k]; simp [Y, hik.symm, hhk.symm]

/-- Full-layer helper at `t = 2` when ALL four pure axes reach `2`. -/
lemma baseCone_full_layer_two_slice {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (hb : 1 ≤ S.b) (hfull2 : ∀ r : Fin 4, 2 ≤ S.axisLen L r)
    (l i h k : Fin 4)
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    {ci ch ck : ℤ} (hci : 0 ≤ ci) (hch : 0 ≤ ch) (hck : 0 ≤ ck)
    (hsum : ci + ch + ck ≤ S.a L + S.b * 2) :
    ∃ pt ∈ L.toSet,
      DR L S.xRay pt = (2 : ℝ) ∧
      DR L (S.yRay i) pt = (ci : ℝ) ∧
      DR L (S.yRay h) pt = (ch : ℝ) ∧
      DR L (S.yRay k) pt = (ck : ℝ) := by
  let Y : Fin 4 → ℝ := fun r =>
    if r = i then (ci : ℝ) else if r = h then (ch : ℝ) else if r = k then (ck : ℝ)
    else ((S.a L + S.b * 2 - ci - ch - ck : ℤ) : ℝ)
  have haL := S.a_pos L l
  have hY0 : ∀ r : Fin 4, 0 ≤ Y r := fun r => by
    dsimp only [Y]; split_ifs
    · exact_mod_cast hci
    · exact_mod_cast hch
    · exact_mod_cast hck
    · exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L + S.b * 2 - ci - ch - ck)
  have hYsum : ∑ r : Fin 4, Y r = (S.a L : ℝ) + (S.b : ℝ) * (2 : ℝ) := by
    rw [sum_fin4_four hil hhl hkl hih hik hhk]
    dsimp only [Y]
    simp only [hil.symm, hhl.symm, hkl.symm, hih.symm, hik.symm, hhk.symm, ↓reduceIte]
    push_cast; ring
  have htot : (0 : ℝ) < (S.a L : ℝ) + (S.b : ℝ) * (2 : ℝ) := by
    have : (3 : ℤ) ≤ S.a L + S.b * 2 := by omega
    have : (3 : ℝ) ≤ (S.a L : ℝ) + (S.b : ℝ) * 2 := by exact_mod_cast this
    linarith
  obtain ⟨pt, hptL, hptx, hpty⟩ :=
    S.mem_full_layer L (by norm_num) (fun r => by exact_mod_cast hfull2 r) htot Y hY0 hYsum
  refine ⟨pt, hptL, hptx, ?_, ?_, ?_⟩
  · rw [hpty i]; simp [Y]
  · rw [hpty h]; simp [Y, hih.symm]
  · rw [hpty k]; simp [Y, hik.symm, hhk.symm]

/-- Helper for `transfer_test` (`Lemma pay`) at a simplex section `x = t` (`t : ℤ`) with integer
    target masses `Y : Fin 4 → ℤ` (summing to `a_L + b * t > 0`). -/
lemma simplex_section_of_transfer {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (t : ℤ) (Y : Fin 4 → ℤ) (hY0 : ∀ r, 0 ≤ Y r)
    (hYsum : ∑ r : Fin 4, Y r = S.a L + S.b * t)
    (hpos_tot : 0 < S.a L + S.b * t)
    (htransfer : ∀ j : Fin 4, 0 < Y j →
      ∃ pt ∈ L.toSet, DR L S.xRay pt = (t : ℝ) ∧
        ∀ r : Fin 4, r ≠ j → DR L (S.yRay r) pt ≤ (Y r : ℝ)) :
    ∃ pt ∈ L.toSet, DR L S.xRay pt = (t : ℝ) ∧ ∀ r : Fin 4, DR L (S.yRay r) pt = (Y r : ℝ) := by
  let Φ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun pt r => DR L (S.yRay r) pt
  let sliceX : Set (Fin 4 → ℝ) := {pt ∈ L.toSet | DR L S.xRay pt = (t : ℝ)}
  let S_img : Set (Fin 4 → ℝ) := Φ '' sliceX
  have hslice_comp : IsCompact sliceX := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
    exact L.isCompact_toSet.isClosed.inter (isClosed_eq (continuous_DR L S.xRay) continuous_const)
  have hΦ_cont : Continuous Φ := continuous_pi fun r => continuous_DR L (S.yRay r)
  have hS_closed : IsClosed S_img := (hslice_comp.image hΦ_cont).isClosed
  have hS_conv : Convex ℝ S_img := by
    rintro _ ⟨x, ⟨hxL, hxx⟩, rfl⟩ _ ⟨y, ⟨hyL, hyx⟩, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, ⟨L.convex_toSet hxL hyL ha hb hab, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, hxx, hyx, ← add_mul, hab, one_mul]
    · ext r; simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact DR_convex_comb L (S.yRay r) hab x y
  have hS_sim : ∀ u ∈ S_img, (∀ r, 0 ≤ u r) ∧ ∑ r : Fin 4, u r = (S.a L : ℝ) + (S.b : ℝ) * (t : ℝ) := by
    rintro _ ⟨pt, ⟨hptL, hptx⟩, rfl⟩
    refine ⟨fun r => mem_toSet_iff_DR.mp hptL _, ?_⟩
    simpa [Φ, hptx] using S.mass_sum_real L pt
  have hYsum_r : ∑ r : Fin 4, (Y r : ℝ) = (S.a L : ℝ) + (S.b : ℝ) * (t : ℝ) := by
    have hcast : ((∑ r : Fin 4, Y r : ℤ) : ℝ) = ((S.a L + S.b * t : ℤ) : ℝ) := by
      exact_mod_cast hYsum
    simpa [Int.cast_sum] using hcast
  have hY_nz : ∃ j : Fin 4, (0 : ℝ) < (Y j : ℝ) := by
    by_contra h; push Not at h
    have hsum0 : ∑ r : Fin 4, (Y r : ℝ) ≤ 0 := Finset.sum_nonpos fun r _ => h r
    have hpos_r : (0 : ℝ) < (S.a L : ℝ) + (S.b : ℝ) * (t : ℝ) := by exact_mod_cast hpos_tot
    linarith
  have hmem : (fun r => (Y r : ℝ)) ∈ S_img := by
    refine transfer_test hS_conv hS_closed hS_sim (fun r => (Y r : ℝ))
      (fun r => by exact_mod_cast hY0 r) hYsum_r hY_nz ?_
    intro j hj_r
    have hj : 0 < Y j := by exact_mod_cast hj_r
    obtain ⟨pt, hptL, hptx, hptle⟩ := htransfer j hj
    exact ⟨Φ pt, ⟨pt, ⟨hptL, hptx⟩, rfl⟩, hptle⟩
  rcases hmem with ⟨pt, ⟨hptL, hptx⟩, hpty⟩
  exact ⟨pt, hptL, hptx, fun r => congrFun hpty r⟩

/-! ### 2. Slope Positivity, Transverse Width ≥ 3, Active Groups, Eq. (6), and Depth ≥ 5 -/

/-- **Section 4.1 (Slope positivity)**: At a marked tetrahedron, either `Split P Q z` (via
    `two_planes_split_4d`) or `1 ≤ S.b`. -/
theorem marked_tet_slope_pos {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (S : SimplexFacet F) (hmark : S.a P = 1 ∨ S.a Q = 1) :
    Split P Q z ∨ 1 ≤ S.b := by
  by_cases hb : 1 ≤ S.b
  · exact Or.inr hb
  · left
    have hside : ∀ L : SmoothPolytopeD F, S.a L = 1 → Split P Q z := by
      intro L haL
      by_cases hb0 : S.b = 0
      · -- `∑ y_j = 1`, so `y_0 ≤ 1` everywhere → `TwoPlanes4D L (S.yRay 0)`.
        refine two_planes_split_4d P Q L (S.yRay 0) (twoPlanes4D_of_thin (S.yRay 0) ?_) z hz
        rintro ⟨σ, hσ⟩
        have hsum := S.mass_sum L (L.vertex σ)
        rw [haL, hb0, zero_mul, add_zero] at hsum
        have hle : D L (S.yRay 0) (L.vertex σ) ≤ ∑ j : Fin 4, D L (S.yRay j) (L.vertex σ) :=
          Finset.single_le_sum (fun j _ => InP.vert L σ (S.yRay j)) (Finset.mem_univ 0)
        omega
      · -- `S.b ≤ -1`, so `0 ≤ 1 + b * x` forces `x ≤ 1` → `TwoPlanes4D L S.xRay`.
        refine two_planes_split_4d P Q L S.xRay (twoPlanes4D_of_thin S.xRay ?_) z hz
        rintro ⟨σ, hσ⟩
        have hsum := S.mass_sum L (L.vertex σ)
        have hnn : 0 ≤ ∑ j : Fin 4, D L (S.yRay j) (L.vertex σ) :=
          Finset.sum_nonneg fun j _ => InP.vert L σ (S.yRay j)
        rw [haL] at hsum
        have hble : S.b ≤ -1 := by omega
        nlinarith
    rcases hmark with hP | hQ
    · exact hside P hP
    · exact hside Q hQ

/-- **Section 4.1 (Transverse width ≥ 3 for any simplex facet with positive slope):**
    On either summand `L ∈ {P, Q}`, either `Split P Q z` (via `two_planes_split_4d`,
    `hNarrow1`, or `hNarrow2`) or `S.xRay` reaches height `≥ 3` on `L`. -/
theorem simplex_facet_width_ge_three {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb : 1 ≤ S.b)
    (L : SmoothPolytopeD F) (hL : L = P ∨ L = Q) :
    Split P Q z ∨ ∃ σ : F.ConeIdx, 3 ≤ D L S.xRay (L.vertex σ) := by
  by_cases h3 : ∃ σ : F.ConeIdx, 3 ≤ D L S.xRay (L.vertex σ)
  · exact Or.inr h3
  · left
    push Not at h3
    by_cases h2 : ∃ σ : F.ConeIdx, 2 ≤ D L S.xRay (L.vertex σ)
    · obtain ⟨σ_top, hσ2⟩ := h2
      have htop_eq : D L S.xRay (L.vertex σ_top) = 2 := by have := h3 σ_top; omega
      -- Every edge step leaving `σ_top` has `E F S.xRay (F.edgeStep σ_top l) ∈ {0, 1}`.
      have hE_01 : ∀ l : Fin 4, E F S.xRay (F.edgeStep σ_top l) = 0 ∨
          E F S.xRay (F.edgeStep σ_top l) = 1 := by
        intro l
        have hadj_eq : D L S.xRay (L.vertex (F.adj σ_top l))
            = 2 - L.edgeLength σ_top l * E F S.xRay (F.edgeStep σ_top l) := by
          rw [L.vertex_adj_eq σ_top l, D_add, E_smul, htop_eq]
        have hadj_le : D L S.xRay (L.vertex (F.adj σ_top l)) ≤ 2 := by have := h3 (F.adj σ_top l); omega
        have hadj_nn : 0 ≤ D L S.xRay (L.vertex (F.adj σ_top l)) := InP.vert L (F.adj σ_top l) S.xRay
        have hlen := L.edgeLength_pos σ_top l
        have hE_nn : 0 ≤ E F S.xRay (F.edgeStep σ_top l) := by nlinarith
        rcases hadj_nn.eq_or_lt with h0 | hpos
        · right
          have hopp := eq_oppRay_of_tight_adj (by omega : 0 < D L S.xRay (L.vertex σ_top)) h0.symm
          rw [hopp]; exact E_oppRay_edgeStep F σ_top l
        · have hE_le1 : E F S.xRay (F.edgeStep σ_top l) ≤ 1 := by nlinarith
          omega
      let J : Finset (Fin 4) := Finset.univ.filter fun l => E F S.xRay (F.edgeStep σ_top l) = 1
      have hsum_eq : ∀ p : Fin 4 → ℤ,
          D L S.xRay p + ∑ l ∈ J, D L (F.coneRays σ_top l) p = 2 := by
        intro p
        have hexp := D_expand_at_cone L σ_top S.xRay p
        rw [htop_eq] at hexp
        have hJ : ∑ l : Fin 4, (-E F S.xRay (F.edgeStep σ_top l)) * D L (F.coneRays σ_top l) p
            = -(∑ l ∈ J, D L (F.coneRays σ_top l) p) := by
          rw [← Finset.sum_subset (Finset.subset_univ J)]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [(Finset.mem_filter.mp hl).2]; ring
          · intro l _ hl
            have hne1 : E F S.xRay (F.edgeStep σ_top l) ≠ 1 := by simpa [J] using hl
            have h0 : E F S.xRay (F.edgeStep σ_top l) = 0 := (hE_01 l).resolve_right hne1
            rw [h0]; ring
        linarith
      have hJ_ne : J.Nonempty := by
        by_contra hno
        have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hno
        have h := hsum_eq (L.vertex (S.baseCone 0))
        rw [hJ0, Finset.sum_empty, add_zero, ← S.coneRays_xIdx 0, D_tight] at h
        omega
      have hx_not_in : S.xRay ∉ J.image (F.coneRays σ_top) := by
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨l, _, hl⟩
        have ht : D L S.xRay (L.vertex σ_top) = 0 := by rw [← hl]; exact D_tight L σ_top l
        omega
      by_cases hJ2 : 2 ≤ J.card
      · -- Codimension ≥ 2: `TetNarrowSumTwo L`!
        have hN : TetNarrowSumTwo L := by
          refine ⟨insert S.xRay (J.image (F.coneRays σ_top)), ?_, fun p => ?_⟩
          · rw [Finset.card_insert_of_notMem hx_not_in,
                Finset.card_image_of_injective J (F.coneRays_injective σ_top)]
            omega
          · rw [Finset.sum_insert hx_not_in,
                Finset.sum_image (fun a _ b _ h => F.coneRays_injective σ_top h)]
            exact hsum_eq p
        rcases hL with rfl | rfl
        · exact hNarrow1 (Or.inl hN)
        · exact hNarrow1 (Or.inr hN)
      · -- Codimension 1: parallel opposite facets of width 2 with simplex middle slice!
        have hJ1 : J.card = 1 := by
          have := Finset.card_pos.mpr hJ_ne; omega
        obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hJ1
        let r1 : F.RayIdx := F.coneRays σ_top l₀
        have hadd2 : ∀ p : Fin 4 → ℤ, D L S.xRay p + D L r1 p = 2 := fun p => by
          simpa [hl₀, r1] using hsum_eq p
        have hwidth : L.h S.xRay + L.h r1 = 2 := by
          have h0 := hadd2 0
          simpa [D, intPairing] using h0
        have hopp : F.ray r1 = -F.ray S.xRay := by
          ext m
          have h0 := hadd2 0
          have h1 := hadd2 (Pi.single m 1)
          simp only [D, intPairing, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero,
            Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0 h1
          simp only [Pi.neg_apply]; omega
        let v : Fin 4 → Fin 4 → ℤ := fun k =>
          L.vertex (S.baseCone k) + F.edgeStep (S.baseCone k) (S.xIdx k)
        have hv_real : ∀ k : Fin 4, toReal (v k) = S.purePtR L k 1 := fun k => by
          dsimp only [v, SimplexFacet.purePtR]
          rw [toReal_add, one_smul]
        have hv_diag : ∀ k m : Fin 4, D L (S.yRay m) (v k) = if m = k then S.a L + S.b else 0 := by
          intro k m
          have h1 : (D L (S.yRay m) (v k) : ℝ) = DR L (S.yRay m) (S.purePtR L k 1) := by
            rw [← hv_real k, DR_toReal]
          by_cases hmk : m = k
          · subst hmk
            rw [S.DR_yRay_purePtR_self, mul_one] at h1
            have : (D L (S.yRay m) (v m) : ℝ) = ((S.a L + S.b : ℤ) : ℝ) := by push_cast; exact h1
            simpa using (show D L (S.yRay m) (v m) = S.a L + S.b by exact_mod_cast this)
          · rw [S.DR_yRay_purePtR_ne L k m hmk] at h1
            have : D L (S.yRay m) (v k) = 0 := by exact_mod_cast h1
            simp [hmk, this]
        have haL := S.a_pos L 0
        have hind : AffineIndependent ℝ (fun k : Fin 4 => toReal (v k)) :=
          affineIndependent_of_simplex_slacks L S.yRay v (S.a L + S.b) (by omega) hv_diag
        have hslice : slice L S.xRay 1 = convexHull ℝ (Set.range (fun k : Fin 4 => toReal (v k))) := by
          apply Set.Subset.antisymm
          · intro x hx
            have hx_DR : DR L S.xRay x = 1 := by
              unfold DR; have := hx.2; linarith
            have hA_pos : (0 : ℝ) < (S.a L : ℝ) + (S.b : ℝ) := by
              have : (2 : ℤ) ≤ S.a L + S.b := by omega
              have : (2 : ℝ) ≤ (S.a L : ℝ) + (S.b : ℝ) := by exact_mod_cast this
              linarith
            have hA_ne : (S.a L : ℝ) + (S.b : ℝ) ≠ 0 := ne_of_gt hA_pos
            let w : Fin 4 → ℝ := fun k => DR L (S.yRay k) x / ((S.a L : ℝ) + (S.b : ℝ))
            have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := fun k _ =>
              div_nonneg (mem_toSet_iff_DR.mp hx.1 (S.yRay k)) (le_of_lt hA_pos)
            have hw1 : ∑ k : Fin 4, w k = 1 := by
              dsimp only [w]
              rw [← Finset.sum_div, S.mass_sum_real L x, hx_DR, mul_one, div_self hA_ne]
            have hx_eq : x = ∑ k : Fin 4, w k • toReal (v k) := by
              refine eq_of_DR_simplex_eq S L 0 ?_ ?_
              · rw [hx_DR, DR_sum_convex Finset.univ L S.xRay w hw1]
                have hterm : ∀ k : Fin 4, w k * DR L S.xRay (toReal (v k)) = w k := fun k => by
                  rw [hv_real k, S.DR_xRay_purePtR, mul_one]
                rw [Finset.sum_congr rfl fun k _ => hterm k, hw1]
              · intro m _
                rw [DR_sum_convex Finset.univ L (S.yRay m) w hw1]
                have hterm : ∀ k : Fin 4, w k * DR L (S.yRay m) (toReal (v k))
                    = if k = m then DR L (S.yRay m) x else 0 := fun k => by
                  rw [DR_toReal, hv_diag k m]
                  by_cases hkm : k = m
                  · subst hkm
                    simp only [↓reduceIte, Int.cast_add]
                    dsimp only [w]; exact div_mul_cancel₀ _ hA_ne
                  · have hmk : m ≠ k := Ne.symm hkm
                    simp [hkm, hmk]
                rw [Finset.sum_congr rfl fun k _ => hterm k]
                simp
            rw [hx_eq]
            exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun k _ =>
              subset_convexHull ℝ _ ⟨k, rfl⟩
          · refine convexHull_min ?_ (slice_convex L S.xRay 1)
            rintro _ ⟨k, rfl⟩
            dsimp only
            rw [hv_real k]
            refine ⟨S.purePtR_mem L k zero_le_one (by exact_mod_cast S.axisLen_pos L k), ?_⟩
            have h1 := S.DR_xRay_purePtR L k 1
            unfold DR at h1; linarith
        have hN : NarrowSimplexMid L := ⟨S.xRay, r1, v, hopp, hwidth, hind, hslice⟩
        rcases hL with rfl | rfl
        · exact hNarrow2 (Or.inl hN)
        · exact hNarrow2 (Or.inr hN)
    · -- Width 1 → `TwoPlanes4D L S.xRay`!
      exact two_planes_split_4d P Q L S.xRay (twoPlanes4D_of_thin S.xRay h2) z hz

/-! #### Active Groups: Full Simplex Sections at `0` and `1` Outside Unit, and Eq. (6) -/

/-- If `j₀` stops at height `1` on `L₀`, then for every `L` on `F`, its stopping group
    `C = {r | S.β j₀ r = 0}` has constant axis length `D_L = S.axisLen L j₀` and contains the
    full simplex on `C` with outside masses `0` throughout `0 ≤ t ≤ D_L`. -/
lemma full_simplex_on_group_zero {F : SmoothFanD 4} (S : SimplexFacet F)
    (L₀ L : SmoothPolytopeD F) (hb : 1 ≤ S.b) (j₀ : Fin 4)
    (hstop : S.axisLen L₀ j₀ = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (htle : t ≤ (S.axisLen L j₀ : ℝ))
    (Y : Fin 4 → ℝ) (hY0 : ∀ k, 0 ≤ Y k)
    (hYout : ∀ r : Fin 4, S.β j₀ r ≠ 0 → Y r = 0)
    (hYsum : ∑ k : Fin 4, Y k = (S.a L : ℝ) + (S.b : ℝ) * t) :
    ∃ pt ∈ L.toSet, DR L S.xRay pt = t ∧ ∀ k : Fin 4, DR L (S.yRay k) pt = Y k := by
  have haL₀ := S.a_pos L₀ j₀
  have hterm := S.one_step_terminal_facet L₀ j₀ (fun k => by rw [hstop]; exact S.axisLen_pos L₀ k)
    (by rw [hstop]; omega)
  have haL := S.a_pos L j₀
  have hA_pos : (0 : ℝ) < (S.a L : ℝ) + (S.b : ℝ) * t := by
    have ha_r : (1 : ℝ) ≤ (S.a L : ℝ) := by exact_mod_cast haL
    have hb_r : (1 : ℝ) ≤ (S.b : ℝ) := by exact_mod_cast hb
    nlinarith
  have hA_ne : (S.a L : ℝ) + (S.b : ℝ) * t ≠ 0 := ne_of_gt hA_pos
  let C : Finset (Fin 4) := Finset.univ.filter fun r => S.β j₀ r = 0
  let w : Fin 4 → ℝ := fun k => Y k / ((S.a L : ℝ) + (S.b : ℝ) * t)
  have hw0 : ∀ k ∈ C, 0 ≤ w k := fun k _ => div_nonneg (hY0 k) (le_of_lt hA_pos)
  have hw1 : ∑ k ∈ C, w k = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_subset (Finset.subset_univ C), hYsum, div_self hA_ne]
    intro r _ hr
    exact hYout r (by simpa [C] using hr)
  let pt : Fin 4 → ℝ := ∑ k ∈ C, w k • S.purePtR L k t
  have hmem_k : ∀ k ∈ C, S.purePtR L k t ∈ L.toSet := fun k hk => by
    have hlen_eq : S.axisLen L k = S.axisLen L j₀ :=
      (hterm.2.2 k (Finset.mem_filter.mp hk).2 L).2.2
    exact S.purePtR_mem L k ht0 (by rw [hlen_eq]; exact htle)
  refine ⟨pt, L.convex_toSet.sum_mem hw0 hw1 hmem_k, ?_, ?_⟩
  · dsimp only [pt]
    rw [DR_sum_convex C L S.xRay w hw1]
    simp only [S.DR_xRay_purePtR]
    rw [← Finset.sum_mul, hw1, one_mul]
  · intro m
    dsimp only [pt]
    rw [DR_sum_convex C L (S.yRay m) w hw1]
    by_cases hm : m ∈ C
    · have hterm_k : ∀ k ∈ C, w k * DR L (S.yRay m) (S.purePtR L k t)
          = if k = m then Y m else 0 := fun k _ => by
        by_cases hkm : k = m
        · subst hkm; rw [ite_eq_left rfl, S.DR_yRay_purePtR_self]
          dsimp only [w]; exact div_mul_cancel₀ _ hA_ne
        · rw [ite_eq_right hkm, S.DR_yRay_purePtR_ne L k m (Ne.symm hkm), mul_zero]
      rw [Finset.sum_congr rfl hterm_k]
      simp [hm]
    · have hYm0 : Y m = 0 := hYout m (by simpa [C] using hm)
      rw [hYm0]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkm : m ≠ k := fun e => hm (e ▸ hk)
      rw [S.DR_yRay_purePtR_ne L k m hkm, mul_zero]

/-- Releasing a single outside unit `y_{r₀} = 1` (`S.β j₀ r₀ ≥ 1`) from the group endpoints and
    interpolating with the base gives the full simplex on `C` with `y_{r₀} = 1` throughout
    `0 ≤ t ≤ D_L + β_{r₀}`. -/
lemma full_simplex_on_group_one {F : SmoothFanD 4} (S : SimplexFacet F)
    (L₀ L : SmoothPolytopeD F) (hb : 1 ≤ S.b) (j₀ r₀ : Fin 4)
    (hstop : S.axisLen L₀ j₀ = 1) (hβr₀ : 1 ≤ S.β j₀ r₀)
    {t : ℝ} (ht0 : 0 ≤ t) (htle : t ≤ (S.axisLen L j₀ : ℝ) + (S.β j₀ r₀ : ℝ))
    (Y : Fin 4 → ℝ) (hY0 : ∀ k, 0 ≤ Y k)
    (hYr₀ : Y r₀ = 1)
    (hYout : ∀ r : Fin 4, S.β j₀ r ≠ 0 → r ≠ r₀ → Y r = 0)
    (hYsum : ∑ k : Fin 4, Y k = (S.a L : ℝ) + (S.b : ℝ) * t) :
    ∃ pt ∈ L.toSet, DR L S.xRay pt = t ∧ ∀ k : Fin 4, DR L (S.yRay k) pt = Y k := by
  have haL₀ := S.a_pos L₀ j₀
  have hterm := S.one_step_terminal_facet L₀ j₀ (fun k => by rw [hstop]; exact S.axisLen_pos L₀ k)
    (by rw [hstop]; omega)
  let C : Finset (Fin 4) := Finset.univ.filter fun r => S.β j₀ r = 0
  have hj₀C : j₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, S.β_self j₀⟩
  have hr₀_notC : r₀ ∉ C := by simp [C]; omega
  set D_L := S.axisLen L j₀
  set β_r := S.β j₀ r₀
  have hD_pos : 1 ≤ D_L := S.axisLen_pos L j₀
  have htop_pos : (0 : ℝ) < (D_L : ℝ) + (β_r : ℝ) := by
    have : (2 : ℤ) ≤ D_L + β_r := by omega
    have : (2 : ℝ) ≤ (D_L : ℝ) + (β_r : ℝ) := by exact_mod_cast this
    linarith
  -- For each `j ∈ C`, build `q_j ∈ L.toSet` at height `t` with `y_{r₀} = 1`, `y_j = a_L + b*t - 1`,
  -- and all other masses `0`.
  have hq_ex : ∀ j ∈ C, ∃ q ∈ L.toSet,
      DR L S.xRay q = t ∧
      DR L (S.yRay r₀) q = 1 ∧
      DR L (S.yRay j) q = (S.a L : ℝ) + (S.b : ℝ) * t - 1 ∧
      ∀ k : Fin 4, k ≠ j → k ≠ r₀ → DR L (S.yRay k) q = 0 := by
    intro j hjC
    have hjr₀ : r₀ ≠ j := fun e => hr₀_notC (e ▸ hjC)
    have hj_com := hterm.2.2 j (Finset.mem_filter.mp hjC).2 L
    have hj_len : S.axisLen L j = D_L := hj_com.2.2
    have hj_β : S.β j = S.β j₀ := hj_com.2.1
    -- Base point at `x = 0` with `y_{r₀} = 1, y_j = a_L - 1`.
    have haL := S.a_pos L j
    let Yb : Fin 4 → ℝ := fun k =>
      if k = r₀ then 1 else if k = j then ((S.a L - 1 : ℤ) : ℝ) else 0
    have hYb0 : ∀ k : Fin 4, 0 ≤ Yb k := fun k => by
      dsimp only [Yb]; split_ifs
      · norm_num
      · exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L - 1)
      · rfl
    have hYb_sum : ∑ k : Fin 4, Yb k = (S.a L : ℝ) + (S.b : ℝ) * 0 := by
      have hsub : ({r₀, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub, Finset.sum_pair hjr₀]
      · dsimp only [Yb]; simp [hjr₀.symm]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Yb, hk.1, hk.2]
    have hfull0 : ∀ k : Fin 4, (0 : ℝ) ≤ (S.axisLen L k : ℝ) := fun k => by
      have := S.axisLen_pos L k; exact_mod_cast (by omega : (0 : ℤ) ≤ S.axisLen L k)
    have htot0 : (0 : ℝ) < (S.a L : ℝ) + (S.b : ℝ) * 0 := by
      have : (1 : ℝ) ≤ (S.a L : ℝ) := by exact_mod_cast haL
      linarith
    obtain ⟨pt_b, hpbL, hpbx, hpby⟩ := S.mem_full_layer L le_rfl hfull0 htot0 Yb hYb0 hYb_sum
    -- Top point at `x = D_L + β_r`: full primitive step releasing `y_{r₀}` from `S.topCone j`.
    have hpr_ne : S.basePerm j r₀ ≠ S.xIdx j := fun e => hjr₀ ((S.basePerm j).injective e)
    obtain ⟨mr, hmr⟩ := F.adj_shares (S.baseCone j) (S.xIdx j) (S.basePerm j r₀) hpr_ne
    rw [S.coneRays_yIdx j r₀ hjr₀] at hmr
    let pt_top : Fin 4 → ℝ := toReal (L.vertex (S.topCone j) + F.edgeStep (S.topCone j) mr)
    have hpt_topL : pt_top ∈ L.toSet := L.first_step_mem (S.topCone j) mr
    have hpt_top_yr : DR L (S.yRay r₀) pt_top = 1 := by
      dsimp only [pt_top, SimplexFacet.topCone]
      rw [DR_toReal, D_add, ← hmr, D_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
    have hpt_top_W : DR L (S.termRay j) pt_top = 0 := by
      dsimp only [pt_top, SimplexFacet.topCone, SimplexFacet.termRay, oppRay]
      rw [DR_toReal, D_add, D_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      have hne : oppIdx F (S.baseCone j) (S.xIdx j) ≠ mr := fun e =>
        oppRay_ne_coneRays F (S.baseCone j) (S.xIdx j) (S.basePerm j r₀)
          (by rw [S.coneRays_yIdx j r₀ hjr₀, ← hmr, ← e]; rfl)
      simp [hne]
    have hpt_top_yk : ∀ k : Fin 4, k ≠ j → k ≠ r₀ → DR L (S.yRay k) pt_top = 0 := by
      intro k hkj hkr
      have hpk_ne : S.basePerm j k ≠ S.xIdx j := fun e => hkj ((S.basePerm j).injective e)
      obtain ⟨mk, hmk⟩ := F.adj_shares (S.baseCone j) (S.xIdx j) (S.basePerm j k) hpk_ne
      rw [S.coneRays_yIdx j k hkj] at hmk
      dsimp only [pt_top, SimplexFacet.topCone]
      rw [DR_toReal, D_add, ← hmk, D_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      have hne : mk ≠ mr := fun e => hkr (S.yRay_injective (hmk.symm.trans (e ▸ hmr)))
      simp [hne]
    have hpt_top_x : DR L S.xRay pt_top = (D_L : ℝ) + (β_r : ℝ) := by
      have hW := S.DR_termRay_eq L j pt_top
      rw [hpt_top_W, hj_len, hj_β] at hW
      have hsum : ∑ k : Fin 4, (S.β j₀ k : ℝ) * DR L (S.yRay k) pt_top = (β_r : ℝ) := by
        have h1 : ∀ k : Fin 4, (S.β j₀ k : ℝ) * DR L (S.yRay k) pt_top
            = if k = r₀ then (β_r : ℝ) else 0 := fun k => by
          by_cases hkj : k = j
          · subst hkj
            rw [ite_eq_right hjr₀.symm, (Finset.mem_filter.mp hjC).2, Int.cast_zero, zero_mul]
          · by_cases hkr : k = r₀
            · subst hkr; rw [ite_eq_left rfl, hpt_top_yr, mul_one]
            · rw [ite_eq_right hkr, hpt_top_yk k hkj hkr, mul_zero]
        rw [Finset.sum_congr rfl fun k _ => h1 k]; simp
      rw [hsum] at hW
      linarith
    -- Interpolate `pt_b` (`x = 0`) and `pt_top` (`x = D_L + β_r`) at weight `lam = t / (D_L + β_r)`.
    let lam : ℝ := t / ((D_L : ℝ) + (β_r : ℝ))
    have hlam0 : 0 ≤ lam := div_nonneg ht0 (le_of_lt htop_pos)
    have hlam1 : lam ≤ 1 := (div_le_one htop_pos).mpr htle
    let q : Fin 4 → ℝ := (1 - lam) • pt_b + lam • pt_top
    have hqL : q ∈ L.toSet := L.convex_toSet hpbL hpt_topL (by linarith) hlam0 (by ring)
    have hqx : DR L S.xRay q = t := by
      dsimp only [q]; rw [DR_convex_comb L _ (by ring), hpbx, hpt_top_x]
      dsimp only [lam]; rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt htop_pos)]
    have hqr : DR L (S.yRay r₀) q = 1 := by
      dsimp only [q]; rw [DR_convex_comb L _ (by ring), hpby r₀, hpt_top_yr]; simp [Yb]
    have hqk : ∀ k : Fin 4, k ≠ j → k ≠ r₀ → DR L (S.yRay k) q = 0 := by
      intro k hkj hkr
      dsimp only [q]
      rw [DR_convex_comb L _ (by ring), hpby k, hpt_top_yk k hkj hkr]
      simp [Yb, hkj, hkr]
    have hqj : DR L (S.yRay j) q = (S.a L : ℝ) + (S.b : ℝ) * t - 1 := by
      have hms := S.mass_sum_real L q
      rw [hqx] at hms
      have hsub : ({r₀, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub, Finset.sum_pair hjr₀, hqr] at hms
      · linarith
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hqk k hk.2 hk.1
    exact ⟨q, hqL, hqx, hqr, hqj, hqk⟩
  -- Check whether remaining total `rem = a_L + b * t - 1` is `0` or `> 0`.
  set rem : ℝ := (S.a L : ℝ) + (S.b : ℝ) * t - 1
  have hrem_eq : ∑ j ∈ C, Y j = rem := by
    have hsub : insert r₀ C ⊆ Finset.univ := Finset.subset_univ _
    have htot := hYsum
    rw [← Finset.sum_subset hsub, Finset.sum_insert hr₀_notC, hYr₀] at htot
    · dsimp only [rem]; linarith
    · intro r _ hr
      simp only [Finset.mem_insert, not_or] at hr
      exact hYout r (by simpa [C] using hr.2) hr.1
  have hrem_nn : 0 ≤ rem := by rw [← hrem_eq]; exact Finset.sum_nonneg fun j _ => hY0 j
  rcases hrem_nn.eq_or_lt with hrem0 | hrem_pos
  · -- `rem = 0`: every `Y j = 0` (`j ∈ C`), so `q_{j₀}` matches all coordinates!
    obtain ⟨q, hqL, hqx, hqr, hqj, hqk⟩ := hq_ex j₀ hj₀C
    have hY_C0 : ∀ j ∈ C, Y j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hY0 j).mp
      (hrem_eq.trans hrem0.symm)
    refine ⟨q, hqL, hqx, fun k => ?_⟩
    by_cases hkr : k = r₀
    · subst hkr; rw [hqr, hYr₀]
    · by_cases hkj : k = j₀
      · rw [hkj, hqj, hY_C0 j₀ hj₀C]; linarith
      · rw [hqk k hkj hkr]
        by_cases hkC : k ∈ C
        · exact (hY_C0 k hkC).symm
        · exact (hYout k (by simpa [C] using hkC) hkr).symm
  · -- `rem > 0`: convex combination of `q_j` (`j ∈ C`) with weights `Y j / rem`!
    have hq_all : ∀ j : {j : Fin 4 // j ∈ C}, ∃ q ∈ L.toSet,
        DR L S.xRay q = t ∧ DR L (S.yRay r₀) q = 1 ∧ DR L (S.yRay j.1) q = rem ∧
        ∀ k : Fin 4, k ≠ j.1 → k ≠ r₀ → DR L (S.yRay k) q = 0 :=
      fun j => hq_ex j.1 j.2
    choose q hqL hqx hqr hqj hqk using hq_all
    let w : {j : Fin 4 // j ∈ C} → ℝ := fun j => Y j.1 / rem
    have hw0 : ∀ j ∈ (Finset.univ : Finset {j : Fin 4 // j ∈ C}), 0 ≤ w j :=
      fun j _ => div_nonneg (hY0 j.1) (le_of_lt hrem_pos)
    have hw1 : ∑ j : {j : Fin 4 // j ∈ C}, w j = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div]
      have hs : ∑ j : {j : Fin 4 // j ∈ C}, Y j.1 = ∑ j ∈ C, Y j :=
        Finset.sum_coe_sort C Y
      rw [hs, hrem_eq, div_self (ne_of_gt hrem_pos)]
    let pt : Fin 4 → ℝ := ∑ j : {j : Fin 4 // j ∈ C}, w j • q j
    refine ⟨pt, L.convex_toSet.sum_mem hw0 hw1 (fun j _ => hqL j), ?_, ?_⟩
    · dsimp only [pt]
      rw [DR_sum_convex Finset.univ L S.xRay w hw1]
      simp only [hqx]
      rw [← Finset.sum_mul, hw1, one_mul]
    · intro k
      dsimp only [pt]
      rw [DR_sum_convex Finset.univ L (S.yRay k) w hw1]
      by_cases hkr : k = r₀
      · subst hkr; simp only [hqr, mul_one, hw1, hYr₀]
      · by_cases hkC : k ∈ C
        · have hterm : ∀ j : {j : Fin 4 // j ∈ C}, w j * DR L (S.yRay k) (q j)
              = if j = ⟨k, hkC⟩ then Y k else 0 := fun j => by
            by_cases hjk : j = ⟨k, hkC⟩
            · rw [hjk, ite_eq_left rfl, hqj ⟨k, hkC⟩]; dsimp only [w]
              exact div_mul_cancel₀ _ (ne_of_gt hrem_pos)
            · have hne : k ≠ j.1 := fun e => hjk (Subtype.ext e.symm)
              rw [ite_eq_right hjk, hqk j k hne hkr, mul_zero]
          rw [Finset.sum_congr rfl fun j _ => hterm j]; simp
        · rw [hYout k (by simpa [C] using hkC) hkr]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : k ≠ j.1 := fun e => hkC (e ▸ j.2)
          rw [hqk j k hne hkr, mul_zero]

/-- **Eq. (6) (`outside`)**: For any active group `C = {r | S.β j₀ r = 0}` (stopping at `1` on
    `P` or `Q`) at a simplex facet with `1 ≤ S.b`, either `Split P Q z` or
    `3 ≤ ∑ r ∉ C, D (P.add Q) (S.yRay r) z`. -/
theorem outside_target_sum_ge_three {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (S : SimplexFacet F) (hb : 1 ≤ S.b)
    (j₀ : Fin 4) (hactive : S.axisLen P j₀ = 1 ∨ S.axisLen Q j₀ = 1) :
    let C : Finset (Fin 4) := Finset.univ.filter fun r => S.β j₀ r = 0
    Split P Q z ∨ 3 ≤ ∑ r ∈ Finset.univ \ C, D (P.add Q) (S.yRay r) z := by
  intro C
  by_cases hge3 : 3 ≤ ∑ r ∈ Finset.univ \ C, D (P.add Q) (S.yRay r) z
  · exact Or.inr hge3
  · left
    -- First obtain the witnessing side `L₀` where `j₀` stops at `1`.
    have hL₀_ex : ∃ L₀ : SmoothPolytopeD F, S.axisLen L₀ j₀ = 1 := by
      rcases hactive with hP | hQ
      · exact ⟨P, hP⟩
      · exact ⟨Q, hQ⟩
    obtain ⟨L₀, hstop⟩ := hL₀_ex
    have haL₀ := S.a_pos L₀ j₀
    have hterm := S.one_step_terminal_facet L₀ j₀
      (fun k => by rw [hstop]; exact S.axisLen_pos L₀ k) (by rw [hstop]; omega)
    have hβ_nn : ∀ r : Fin 4, 0 ≤ S.β j₀ r := hterm.1
    have hβ_pos : ∀ r ∈ Finset.univ \ C, 1 ≤ S.β j₀ r := fun r hr => by
      have hne : S.β j₀ r ≠ 0 := by simpa [C] using (Finset.mem_sdiff.mp hr).2
      have := hβ_nn r; omega
    -- `Finset.univ \ C` has at most 2 target units total (since `< 3`).
    let Out : Finset (Fin 4) := Finset.univ \ C
    have hOut_le2 : ∑ r ∈ Out, D (P.add Q) (S.yRay r) z ≤ 2 := by dsimp only [Out]; omega
    have hOut_card_le2 : Out.card ≤ 2 := by
      have hle : (Out.card : ℤ) ≤ ∑ r ∈ Out, D (P.add Q) (S.yRay r) z := by
        calc (Out.card : ℤ) = ∑ _r ∈ Out, (1 : ℤ) := by simp
          _ ≤ ∑ r ∈ Out, D (P.add Q) (S.yRay r) z :=
            Finset.sum_le_sum fun r _ => hpos (S.yRay r)
      omega
    -- If `Out = ∅`, then `S.β j₀ = 0` everywhere, so `D L₀ S.xRay ≤ 1`, i.e., `TwoPlanes4D L₀ S.xRay`!
    by_cases hOut_empty : Out = ∅
    · refine two_planes_split_4d P Q L₀ S.xRay (twoPlanes4D_of_thin S.xRay ?_) z hz
      rintro ⟨σ, hσ⟩
      have hW := InP.vert L₀ σ (S.termRay j₀)
      rw [S.D_termRay_eq, hstop] at hW
      have hsum0 : ∑ r : Fin 4, S.β j₀ r * D L₀ (S.yRay r) (L₀.vertex σ) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          have hrC : r ∈ C := by
            by_contra hnot
            have : r ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩
            rw [hOut_empty] at this; exact Finset.notMem_empty r this
          rw [(Finset.mem_filter.mp hrC).2, zero_mul]
      omega
    -- Split the at most 2 outside units into `yP_out, yQ_out` with at most 1 outside unit per side!
    have hout_split : ∃ (yP yQ : Fin 4 → ℤ),
        (∀ r, 0 ≤ yP r ∧ 0 ≤ yQ r) ∧
        (∀ r ∈ C, yP r = 0 ∧ yQ r = 0) ∧
        (∀ r ∈ Out, yP r + yQ r = D (P.add Q) (S.yRay r) z) ∧
        (∑ r ∈ Out, yP r ≤ 1) ∧ (∑ r ∈ Out, yQ r ≤ 1) := by
      have hOut_ne : Out.Nonempty := Finset.nonempty_iff_ne_empty.mpr hOut_empty
      have hcard_pos : 1 ≤ Out.card := Finset.card_pos.mpr hOut_ne
      by_cases hc1 : Out.card = 1
      · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hc1
        have hHr₀ : D (P.add Q) (S.yRay r₀) z = 1 ∨ D (P.add Q) (S.yRay r₀) z = 2 := by
          have h1 := hpos (S.yRay r₀)
          have h2 : D (P.add Q) (S.yRay r₀) z ≤ 2 := by simpa [hr₀] using hOut_le2
          omega
        rcases hHr₀ with h1 | h2
        · refine ⟨fun r => if r = r₀ then 1 else 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
          · intro r; dsimp only; split_ifs <;> omega
          · intro r hrC
            have hne : r ≠ r₀ := fun e => by
              have : r₀ ∈ Out := by rw [hr₀]; simp
              exact (Finset.mem_sdiff.mp this).2 (e ▸ hrC)
            simp [hne]
          · intro r hr; rw [hr₀] at hr; obtain rfl := Finset.mem_singleton.mp hr; simp [h1]
          · rw [hr₀]; simp
          · simp
        · refine ⟨fun r => if r = r₀ then 1 else 0, fun r => if r = r₀ then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
          · intro r; dsimp only; split_ifs <;> omega
          · intro r hrC
            have hne : r ≠ r₀ := fun e => by
              have : r₀ ∈ Out := by rw [hr₀]; simp
              exact (Finset.mem_sdiff.mp this).2 (e ▸ hrC)
            simp [hne]
          · intro r hr; rw [hr₀] at hr; obtain rfl := Finset.mem_singleton.mp hr; simp [h2]
          · rw [hr₀]; simp
          · rw [hr₀]; simp
      · have hc2 : Out.card = 2 := by omega
        obtain ⟨r₁, r₂, h12, hOut_eq⟩ := Finset.card_eq_two.mp hc2
        have hH12 : D (P.add Q) (S.yRay r₁) z = 1 ∧ D (P.add Q) (S.yRay r₂) z = 1 := by
          rw [hOut_eq, Finset.sum_pair h12] at hOut_le2
          have := hpos (S.yRay r₁); have := hpos (S.yRay r₂); omega
        refine ⟨fun r => if r = r₁ then 1 else 0, fun r => if r = r₂ then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
        · intro r; dsimp only; split_ifs <;> omega
        · intro r hrC
          have h1 : r ≠ r₁ := fun e => by
            have : r₁ ∈ Out := by rw [hOut_eq]; simp
            exact (Finset.mem_sdiff.mp this).2 (e ▸ hrC)
          have h2 : r ≠ r₂ := fun e => by
            have : r₂ ∈ Out := by rw [hOut_eq]; simp
            exact (Finset.mem_sdiff.mp this).2 (e ▸ hrC)
          simp [h1, h2]
        · intro r hr
          rw [hOut_eq] at hr
          rcases Finset.mem_insert.mp hr with rfl | hr2
          · simp [h12, hH12.1]
          · obtain rfl := Finset.mem_singleton.mp hr2; simp [h12.symm, hH12.2]
        · rw [hOut_eq, Finset.sum_pair h12]; simp [h12.symm]
        · rw [hOut_eq, Finset.sum_pair h12]; simp [h12]
    obtain ⟨yPo, yQo, hy_nn, hy_C0, hy_out_sum, hyP_le1, hyQ_le1⟩ := hout_split
    set Hx := D (P.add Q) S.xRay z
    set MP := S.axisLen P j₀ + ∑ r ∈ Out, S.β j₀ r * yPo r
    set MQ := S.axisLen Q j₀ + ∑ r ∈ Out, S.β j₀ r * yQo r
    have hMP_nn : 0 ≤ MP := by
      have := S.axisLen_pos P j₀
      have : 0 ≤ ∑ r ∈ Out, S.β j₀ r * yPo r :=
        Finset.sum_nonneg fun r _ => mul_nonneg (hβ_nn r) (hy_nn r).1
      dsimp [MP]; omega
    have hMQ_nn : 0 ≤ MQ := by
      have := S.axisLen_pos Q j₀
      have : 0 ≤ ∑ r ∈ Out, S.β j₀ r * yQo r :=
        Finset.sum_nonneg fun r _ => mul_nonneg (hβ_nn r) (hy_nn r).2
      dsimp [MQ]; omega
    have hHx_le : Hx ≤ MP + MQ := by
      have hW := hz (S.termRay j₀)
      rw [S.D_termRay_add P Q j₀ z] at hW
      have hsum_out : ∑ r : Fin 4, S.β j₀ r * D (P.add Q) (S.yRay r) z
          = (∑ r ∈ Out, S.β j₀ r * yPo r) + (∑ r ∈ Out, S.β j₀ r * yQo r) := by
        rw [← Finset.sum_subset (Finset.subset_univ Out)]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [← mul_add, hy_out_sum r hr]
        · intro r _ hr
          have hrC : r ∈ C := by
            by_contra hnot; exact hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hnot⟩)
          rw [(Finset.mem_filter.mp hrC).2, zero_mul]
      dsimp only [Hx, MP, MQ]
      linarith
    have hHx_nn : 0 ≤ Hx := hz S.xRay
    let xP : ℤ := min Hx MP
    let xQ : ℤ := Hx - xP
    have hxP0 : 0 ≤ xP := le_min hHx_nn hMP_nn
    have hxP_le : xP ≤ MP := min_le_right _ _
    have hxQ0 : 0 ≤ xQ := by dsimp [xQ, xP]; omega
    have hxQ_le : xQ ≤ MQ := by dsimp [xQ, xP]; omega
    -- Allocate remaining masses on `C` via `greedy_int_alloc`.
    set remP := S.a P + S.b * xP - ∑ r ∈ Out, yPo r
    set remQ := S.a Q + S.b * xQ - ∑ r ∈ Out, yQo r
    have haP := S.a_pos P j₀
    have haQ := S.a_pos Q j₀
    have hremP0 : 0 ≤ remP := by dsimp [remP]; nlinarith
    have hremQ0 : 0 ≤ remQ := by dsimp [remQ]; nlinarith
    have hrem_sum : remP + remQ = ∑ j ∈ C, D (P.add Q) (S.yRay j) z := by
      have hmass := S.mass_sum (P.add Q) z
      have ha_add : S.a (P.add Q) = S.a P + S.a Q := by
        simp only [SimplexFacet.a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring
      rw [ha_add] at hmass
      have hsplit : ∑ k : Fin 4, D (P.add Q) (S.yRay k) z
          = (∑ j ∈ C, D (P.add Q) (S.yRay j) z) + ∑ r ∈ Out, D (P.add Q) (S.yRay r) z := by
        have := Finset.sum_sdiff (s₁ := C) (s₂ := Finset.univ)
          (f := fun k => D (P.add Q) (S.yRay k) z) (Finset.subset_univ C)
        dsimp only [Out]; linarith
      have hout_eq : ∑ r ∈ Out, D (P.add Q) (S.yRay r) z
          = (∑ r ∈ Out, yPo r) + (∑ r ∈ Out, yQo r) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r hr => (hy_out_sum r hr).symm
      dsimp only [remP, remQ, xQ, Hx] at *
      linarith
    obtain ⟨yPc, hyPc_bd, hyPc_sum⟩ := greedy_int_alloc C (fun j => D (P.add Q) (S.yRay j) z)
      (fun j _ => hz (S.yRay j)) remP hremP0 (by omega)
    let YP : Fin 4 → ℤ := fun k => if k ∈ C then yPc k else yPo k
    let YQ : Fin 4 → ℤ := fun k => if k ∈ C then D (P.add Q) (S.yRay k) z - yPc k else yQo k
    -- Helper to realize `(xL, YL)` on `L ∈ {P, Q}` using `full_simplex_on_group_zero` or `_one`.
    have hrealize : ∀ (L : SmoothPolytopeD F) (xL : ℤ) (yLo YL : Fin 4 → ℤ),
        0 ≤ xL →
        xL ≤ S.axisLen L j₀ + ∑ r ∈ Out, S.β j₀ r * yLo r →
        (∀ k, 0 ≤ YL k) →
        (∀ r ∈ Out, YL r = yLo r) →
        (∀ r, 0 ≤ yLo r) →
        (∑ r ∈ Out, yLo r ≤ 1) →
        (∑ k : Fin 4, YL k = S.a L + S.b * xL) →
        ∃ p : Fin 4 → ℤ, InP L p ∧ D L S.xRay p = xL ∧ ∀ k : Fin 4, D L (S.yRay k) p = YL k := by
      intro L xL yLo YL hxL0 hxLle hYL0 hYLout hyLo0 hyLo1 hYLsum
      refine S.exists_int_of_real_slice L ?_
      have hYLsum_r : ∑ k : Fin 4, (YL k : ℝ) = (S.a L : ℝ) + (S.b : ℝ) * (xL : ℝ) := by
        have hcast : ((∑ k : Fin 4, YL k : ℤ) : ℝ) = ((S.a L + S.b * xL : ℤ) : ℝ) := by
          exact_mod_cast hYLsum
        simpa [Int.cast_sum] using hcast
      by_cases hsum0 : ∑ r ∈ Out, yLo r = 0
      · have hyLo_all0 : ∀ r ∈ Out, yLo r = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hyLo0 r).mp hsum0
        have hxL_le' : (xL : ℝ) ≤ (S.axisLen L j₀ : ℝ) := by
          have h0 : ∑ r ∈ Out, S.β j₀ r * yLo r = 0 :=
            Finset.sum_eq_zero fun r hr => by rw [hyLo_all0 r hr, mul_zero]
          rw [h0, add_zero] at hxLle; exact_mod_cast hxLle
        exact full_simplex_on_group_zero S L₀ L hb j₀ hstop (by exact_mod_cast hxL0) hxL_le'
          (fun k => (YL k : ℝ)) (fun k => by exact_mod_cast hYL0 k)
          (fun r hr => by
            have hrOut : r ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simpa [C] using hr⟩
            rw [hYLout r hrOut, hyLo_all0 r hrOut, Int.cast_zero])
          hYLsum_r
      · have hsum1 : ∑ r ∈ Out, yLo r = 1 := by
          have : 0 ≤ ∑ r ∈ Out, yLo r := Finset.sum_nonneg fun r _ => hyLo0 r
          omega
        have hex_r₀ : ∃ r₀ ∈ Out, yLo r₀ = 1 := by
          by_contra hno; push Not at hno
          have h0 : ∀ r ∈ Out, yLo r = 0 := fun r hr => by
            have hle : yLo r ≤ ∑ r' ∈ Out, yLo r' :=
              Finset.single_le_sum (fun r' _ => hyLo0 r') hr
            have := hyLo0 r; have := hno r hr; omega
          have := Finset.sum_eq_zero h0
          omega
        obtain ⟨r₀, hr₀Out, hr₀1⟩ := hex_r₀
        have hother0 : ∀ r ∈ Out, r ≠ r₀ → yLo r = 0 := by
          intro r hrOut hne
          have hpair : yLo r₀ + yLo r ≤ ∑ r' ∈ Out, yLo r' := by
            have hsub : ({r₀, r} : Finset (Fin 4)) ⊆ Out := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r' _ _ => hyLo0 r'
            rwa [Finset.sum_pair hne.symm] at hle
          have := hyLo0 r; omega
        have hxL_le' : (xL : ℝ) ≤ (S.axisLen L j₀ : ℝ) + (S.β j₀ r₀ : ℝ) := by
          have hsum_β : ∑ r ∈ Out, S.β j₀ r * yLo r = S.β j₀ r₀ := by
            rw [← Finset.add_sum_erase _ _ hr₀Out, hr₀1, mul_one]
            have hrest : ∑ r ∈ Out.erase r₀, S.β j₀ r * yLo r = 0 :=
              Finset.sum_eq_zero fun r hr => by
                rw [hother0 r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1, mul_zero]
            linarith
          rw [hsum_β] at hxLle
          have : (xL : ℝ) ≤ ((S.axisLen L j₀ + S.β j₀ r₀ : ℤ) : ℝ) := by exact_mod_cast hxLle
          simpa using this
        exact full_simplex_on_group_one S L₀ L hb j₀ r₀ hstop (hβ_pos r₀ hr₀Out)
          (by exact_mod_cast hxL0) hxL_le'
          (fun k => (YL k : ℝ)) (fun k => by exact_mod_cast hYL0 k)
          (by rw [hYLout r₀ hr₀Out, hr₀1, Int.cast_one])
          (fun r hr hne => by
            have hrOut : r ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simpa [C] using hr⟩
            rw [hYLout r hrOut, hother0 r hrOut hne, Int.cast_zero])
          hYLsum_r
    have hYP_sum : ∑ k : Fin 4, YP k = S.a P + S.b * xP := by
      have hsplit := Finset.sum_sdiff (s₁ := C) (s₂ := Finset.univ) (f := YP) (Finset.subset_univ C)
      have hC : ∑ k ∈ C, YP k = remP := by
        rw [← hyPc_sum]; exact Finset.sum_congr rfl fun k hk => by simp [YP, hk]
      have hO : ∑ k ∈ Out, YP k = ∑ k ∈ Out, yPo k :=
        Finset.sum_congr rfl fun k hk => by simp [YP, (Finset.mem_sdiff.mp hk).2]
      dsimp only [Out] at hO; dsimp only [remP] at hC; linarith
    have hYQ_sum : ∑ k : Fin 4, YQ k = S.a Q + S.b * xQ := by
      have hsplit := Finset.sum_sdiff (s₁ := C) (s₂ := Finset.univ) (f := YQ) (Finset.subset_univ C)
      have hC : ∑ k ∈ C, YQ k = remQ := by
        have h1 : ∑ k ∈ C, YQ k = (∑ k ∈ C, D (P.add Q) (S.yRay k) z) - ∑ k ∈ C, yPc k := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k hk => by simp [YQ, hk]
        rw [h1, hyPc_sum]; linarith
      have hO : ∑ k ∈ Out, YQ k = ∑ k ∈ Out, yQo k :=
        Finset.sum_congr rfl fun k hk => by simp [YQ, (Finset.mem_sdiff.mp hk).2]
      dsimp only [Out] at hO; linarith
    obtain ⟨p, hpP, hpx, hpy⟩ := hrealize P xP yPo YP hxP0 hxP_le
      (fun k => by dsimp only [YP]; split_ifs with hk; exact (hyPc_bd k hk).1; exact (hy_nn k).1)
      (fun r hr => by simp [YP, (Finset.mem_sdiff.mp hr).2])
      (fun r => (hy_nn r).1) hyP_le1 hYP_sum
    obtain ⟨q, hqQ, hqx, hqy⟩ := hrealize Q xQ yQo YQ hxQ0 hxQ_le
      (fun k => by
        dsimp only [YQ]; split_ifs with hk
        · have := (hyPc_bd k hk).2; omega
        · exact (hy_nn k).2)
      (fun r hr => by simp [YQ, (Finset.mem_sdiff.mp hr).2])
      (fun r => (hy_nn r).2) hyQ_le1 hYQ_sum
    refine ⟨p, q, hpP, hqQ, eq_of_D_simplex_eq S (P.add Q) j₀ ?_ ?_⟩
    · rw [D_add_pt, hpx, hqx]; dsimp only [xQ, Hx]; ring
    · intro k _
      rw [D_add_pt, hpy k, hqy k]
      dsimp only [YP, YQ]
      by_cases hk : k ∈ C
      · simp [hk]
      · have hkOut : k ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
        simp only [hk, ↓reduceIte]
        exact hy_out_sum k hkOut

/-- **Lemma `depth` (Tetrahedron part, Section 4.2):**
    At a simplex facet with `1 ≤ S.b`, either `Split P Q z` or `5 ≤ D (P.add Q) S.xRay z`. -/
theorem marked_tet_depth_ge_five {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (S : SimplexFacet F) (hb : 1 ≤ S.b) :
    Split P Q z ∨ 5 ≤ D (P.add Q) S.xRay z := by
  by_cases h5 : 5 ≤ D (P.add Q) S.xRay z
  · exact Or.inr h5
  · left
    set Hx := D (P.add Q) S.xRay z
    have hHx1 : 1 ≤ Hx := hpos S.xRay
    have haP := S.a_pos P 0
    have haQ := S.a_pos Q 0
    have hmass_PQ : ∑ k : Fin 4, D (P.add Q) (S.yRay k) z = S.a P + S.a Q + S.b * Hx := by
      have hm := S.mass_sum (P.add Q) z
      have ha : S.a (P.add Q) = S.a P + S.a Q := by
        simp only [SimplexFacet.a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring
      rw [ha] at hm; exact hm
    -- Helper: split `(xP, xQ)` when `xP ≤ 1, xQ ≤ 1` (both layers full).
    have hfull_split : ∀ xP xQ : ℤ, 0 ≤ xP → xP ≤ 1 → 0 ≤ xQ → xQ ≤ 1 → xP + xQ = Hx →
        Split P Q z := by
      intro xP xQ hxP0 hxP1 hxQ0 hxQ1 hsum_x
      have htotP : 0 ≤ S.a P + S.b * xP := by nlinarith
      have htotP_le : S.a P + S.b * xP ≤ ∑ k : Fin 4, D (P.add Q) (S.yRay k) z := by
        rw [hmass_PQ, ← hsum_x]; nlinarith
      obtain ⟨YP, hYP_bd, hYP_sum⟩ := greedy_int_alloc Finset.univ
        (fun k => D (P.add Q) (S.yRay k) z) (fun k _ => hz (S.yRay k)) (S.a P + S.b * xP)
        htotP htotP_le
      let YQ : Fin 4 → ℤ := fun k => D (P.add Q) (S.yRay k) z - YP k
      have hYQ_sum : ∑ k : Fin 4, YQ k = S.a Q + S.b * xQ := by
        dsimp only [YQ]; rw [Finset.sum_sub_distrib, hmass_PQ, hYP_sum, ← hsum_x]; ring
      have hreal : ∀ (L : SmoothPolytopeD F) (xL : ℤ) (YL : Fin 4 → ℤ),
          0 ≤ xL → xL ≤ 1 → (∀ k, 0 ≤ YL k) → ∑ k : Fin 4, YL k = S.a L + S.b * xL →
          ∃ p : Fin 4 → ℤ, InP L p ∧ D L S.xRay p = xL ∧ ∀ k : Fin 4, D L (S.yRay k) p = YL k := by
        intro L xL YL hx0 hx1 hY0 hYs
        refine S.exists_int_of_real_slice L ?_
        have haL := S.a_pos L 0
        have hYs_r : ∑ k : Fin 4, (YL k : ℝ) = (S.a L : ℝ) + (S.b : ℝ) * (xL : ℝ) := by
          have : ((∑ k : Fin 4, YL k : ℤ) : ℝ) = ((S.a L + S.b * xL : ℤ) : ℝ) := by exact_mod_cast hYs
          simpa [Int.cast_sum] using this
        have htot_r : (0 : ℝ) < (S.a L : ℝ) + (S.b : ℝ) * (xL : ℝ) := by
          have : (1 : ℤ) ≤ S.a L + S.b * xL := by nlinarith
          have : (1 : ℝ) ≤ (S.a L : ℝ) + (S.b : ℝ) * (xL : ℝ) := by exact_mod_cast this
          linarith
        exact S.mem_full_layer L (by exact_mod_cast hx0)
          (fun k => by have := S.axisLen_pos L k; exact_mod_cast (by omega : xL ≤ S.axisLen L k))
          htot_r (fun k => (YL k : ℝ)) (fun k => by exact_mod_cast hY0 k) hYs_r
      obtain ⟨p, hpP, hpx, hpy⟩ := hreal P xP YP hxP0 hxP1 (fun k => (hYP_bd k (Finset.mem_univ k)).1) hYP_sum
      obtain ⟨q, hqQ, hqx, hqy⟩ := hreal Q xQ YQ hxQ0 hxQ1
        (fun k => by dsimp only [YQ]; have := (hYP_bd k (Finset.mem_univ k)).2; omega) hYQ_sum
      exact ⟨p, q, hpP, hqQ, eq_of_D_simplex_eq S (P.add Q) 0
        (by rw [D_add_pt, hpx, hqx, hsum_x])
        (fun k _ => by rw [D_add_pt, hpy k, hqy k]; dsimp only [YQ]; ring)⟩
    -- Helper: either `Split P Q z` (via `TwoPlanes4D`), or `sameStopGroup L 1` is nontrivial!
    have hnt_stop : ∀ L : SmoothPolytopeD F,
        Split P Q z ∨ ∃ a b : Fin 4, ¬ S.sameStopGroup L 1 a b := by
      intro L
      by_cases hex : ∃ a b : Fin 4, ¬ S.sameStopGroup L 1 a b
      · exact Or.inr hex
      · left
        push Not at hex
        refine two_planes_split_4d P Q L S.xRay (twoPlanes4D_of_thin S.xRay ?_) z hz
        rintro ⟨σ, hσ⟩
        have h01 := hex 0 1
        have hlen0 : S.axisLen L 0 = 1 := by
          rcases h01 with h | ⟨h0, _, _⟩
          · contradiction
          · exact h0
        have haL := S.a_pos L 0
        have hterm := S.one_step_terminal_facet L 0 (fun k => by rw [hlen0]; exact S.axisLen_pos L k)
          (by rw [hlen0]; omega)
        have hβ0 : ∀ k : Fin 4, S.β 0 k = 0 := fun k => by
          rcases hex 0 k with rfl | ⟨_, hk, hr⟩
          · exact S.β_self 0
          · exact (hterm.2.1 k).mpr ⟨hk.trans hlen0.symm, hr.symm⟩
        have hW := InP.vert L σ (S.termRay 0)
        rw [S.D_termRay_eq, hlen0] at hW
        have hs0 : ∑ k : Fin 4, S.β 0 k * D L (S.yRay k) (L.vertex σ) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hβ0 k, zero_mul]
        omega
    -- Case split on `Hx ∈ {1, 2, 3, 4}`.
    have hcases : Hx = 1 ∨ Hx = 2 ∨ Hx = 3 ∨ Hx = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · exact hfull_split 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hfull_split 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    · -- `Hx = 3`: use `(1, 2)` on `(P, Q)`.
      rcases hnt_stop Q with hsp | ⟨k₁, k₂, hdiff⟩
      · exact hsp
      · have h12 : k₁ ≠ k₂ := fun e => hdiff (Or.inl e)
        let resQ : Fin 4 → ℤ := fun k => if k = k₁ ∨ k = k₂ then 1 else 0
        have hresQ_sum : ∑ k : Fin 4, resQ k = 2 := by
          have hsub : ({k₁, k₂} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub, Finset.sum_pair h12]
          · simp [resQ]
          · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [resQ, hk.1, hk.2]
        let cap : Fin 4 → ℤ := fun k => D (P.add Q) (S.yRay k) z - resQ k
        have hcap_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ cap k := fun k _ => by
          have := hpos (S.yRay k); dsimp only [cap, resQ]; split_ifs <;> omega
        have hcap_sum : ∑ k : Fin 4, cap k = S.a P + S.a Q + 3 * S.b - 2 := by
          dsimp only [cap]; rw [Finset.sum_sub_distrib, hmass_PQ, h3, hresQ_sum]; ring
        have hremQ0 : 0 ≤ S.a Q + 2 * S.b - 2 := by omega
        have hremQ_le : S.a Q + 2 * S.b - 2 ≤ ∑ k : Fin 4, cap k := by rw [hcap_sum]; omega
        obtain ⟨dQ, hdQ_bd, hdQ_sum⟩ := greedy_int_alloc Finset.univ cap hcap_nn
          (S.a Q + 2 * S.b - 2) hremQ0 hremQ_le
        let YQ : Fin 4 → ℤ := fun k => resQ k + dQ k
        let YP : Fin 4 → ℤ := fun k => D (P.add Q) (S.yRay k) z - YQ k
        have hYQ_sum : ∑ k : Fin 4, YQ k = S.a Q + S.b * (1 + 1) := by
          dsimp only [YQ]; rw [Finset.sum_add_distrib, hresQ_sum, hdQ_sum]; ring
        have hYP_sum : ∑ k : Fin 4, YP k = S.a P + S.b * 1 := by
          dsimp only [YP]; rw [Finset.sum_sub_distrib, hmass_PQ, h3, hYQ_sum]; ring
        obtain ⟨q, hqQ, hqx, hqy⟩ := S.one_step_transfer_int Q 1 zero_le_one
          (fun k => S.axisLen_pos Q k) (by omega) YQ
          (fun k => by
            have := (hdQ_bd k (Finset.mem_univ k)).1
            dsimp only [YQ, resQ]; split_ifs <;> omega)
          hYQ_sum
          (by have := (hdQ_bd k₁ (Finset.mem_univ k₁)).1; dsimp only [YQ, resQ]; simp; omega)
          (by have := (hdQ_bd k₂ (Finset.mem_univ k₂)).1; dsimp only [YQ, resQ]; simp; omega)
          hdiff
        have hYP_r : ∑ k : Fin 4, (YP k : ℝ) = (S.a P : ℝ) + (S.b : ℝ) * 1 := by
          have : ((∑ k : Fin 4, YP k : ℤ) : ℝ) = ((S.a P + S.b * 1 : ℤ) : ℝ) := by exact_mod_cast hYP_sum
          simpa [Int.cast_sum] using this
        obtain ⟨ptP, hptPL, hptPx, hptPy⟩ := S.mem_full_layer P zero_le_one
          (fun k => by exact_mod_cast S.axisLen_pos P k)
          (by have : (2 : ℤ) ≤ S.a P + S.b := by omega
              have : (2 : ℝ) ≤ (S.a P : ℝ) + (S.b : ℝ) := by exact_mod_cast this
              linarith)
          (fun k => (YP k : ℝ))
          (fun k => by
            have := (hdQ_bd k (Finset.mem_univ k)).2
            dsimp only [YP, YQ, cap] at *; exact_mod_cast (by omega : (0 : ℤ) ≤ _))
          hYP_r
        obtain ⟨p, hpP, hpx, hpy⟩ := S.exists_int_of_real_slice P (m := 1)
          ⟨ptP, hptPL, by simpa using hptPx, hptPy⟩
        exact ⟨p, q, hpP, hqQ, eq_of_D_simplex_eq S (P.add Q) 0
          (by rw [D_add_pt, hpx, hqx]; dsimp only [Hx] at h3; omega)
          (fun k _ => by rw [D_add_pt, hpy k, hqy k]; dsimp only [YP]; ring)⟩
    · -- `Hx = 4`: use `(2, 2)` via `disjoint_crossing_pairs` + `outside_target_sum_ge_three`!
      rcases hnt_stop P with hsp | ⟨p₁, p₂, hp_diff⟩
      · exact hsp
      rcases hnt_stop Q with hsp | ⟨q₁, q₂, hq_diff⟩
      · exact hsp
      -- Build the finite set of target mass units `U = Σ k : Fin 4, Fin (H_k.toNat)`.
      let cnt : Fin 4 → ℕ := fun k => (D (P.add Q) (S.yRay k) z).toNat
      have hcnt_pos : ∀ k : Fin 4, 0 < cnt k := fun k => by
        have := hpos (S.yRay k); dsimp only [cnt]; omega
      have hcnt_eq : ∀ k : Fin 4, (cnt k : ℤ) = D (P.add Q) (S.yRay k) z := fun k => by
        have := hpos (S.yRay k); dsimp only [cnt]; omega
      let U := Σ k : Fin 4, Fin (cnt k)
      have hU_card : 4 ≤ (Finset.univ : Finset U).card := by
        rw [Finset.card_univ, Fintype.card_sigma]
        simp only [Fintype.card_fin]
        have hsum_z : ((∑ k : Fin 4, cnt k : ℕ) : ℤ) = ∑ k : Fin 4, D (P.add Q) (S.yRay k) z := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun k _ => hcnt_eq k
        rw [hmass_PQ, h4] at hsum_z
        omega
      let r₁ : U → U → Prop := fun u v => S.sameStopGroup P 1 u.1 v.1
      let r₂ : U → U → Prop := fun u v => S.sameStopGroup Q 1 u.1 v.1
      have heq₁ : Equivalence r₁ := by
        have e := sameStopGroup_equivalence S P 1
        exact ⟨fun u => e.refl u.1, fun h => e.symm h, fun h1 h2 => e.trans h1 h2⟩
      have heq₂ : Equivalence r₂ := by
        have e := sameStopGroup_equivalence S Q 1
        exact ⟨fun u => e.refl u.1, fun h => e.symm h, fun h1 h2 => e.trans h1 h2⟩
      have hnt₁ : ∃ a ∈ (Finset.univ : Finset U), ∃ b ∈ (Finset.univ : Finset U), ¬ r₁ a b :=
        ⟨⟨p₁, ⟨0, hcnt_pos p₁⟩⟩, Finset.mem_univ _, ⟨p₂, ⟨0, hcnt_pos p₂⟩⟩, Finset.mem_univ _, hp_diff⟩
      have hnt₂ : ∃ a ∈ (Finset.univ : Finset U), ∃ b ∈ (Finset.univ : Finset U), ¬ r₂ a b :=
        ⟨⟨q₁, ⟨0, hcnt_pos q₁⟩⟩, Finset.mem_univ _, ⟨q₂, ⟨0, hcnt_pos q₂⟩⟩, Finset.mem_univ _, hq_diff⟩
      rcases disjoint_crossing_pairs (Finset.univ : Finset U) hU_card r₁ r₂ heq₁ heq₂ hnt₁ hnt₂ with
        ⟨a, _, b, _, c, _, d, _, hab, hac, had, hbc, hbd, hcd, hab₁, hcd₂⟩ |
        ⟨u, _, hu1_ne, hu1_eq, hu2_ne, hu2_eq⟩
      · -- Disjoint crossing pairs: reserve `{a, b}` for `P` and `{c, d}` for `Q`!
        let resP : Fin 4 → ℤ := fun k => (if a.1 = k then 1 else 0) + (if b.1 = k then 1 else 0)
        let resQ : Fin 4 → ℤ := fun k => (if c.1 = k then 1 else 0) + (if d.1 = k then 1 else 0)
        have hres_le : ∀ k : Fin 4, resP k + resQ k ≤ D (P.add Q) (S.yRay k) z := by
          intro k
          let T4 : Finset U := {a, b, c, d}
          let Tk : Finset U := T4.filter fun x => x.1 = k
          have hTk_sub : Tk ⊆ (Finset.univ : Finset U).filter fun x => x.1 = k :=
            Finset.filter_subset_filter _ (Finset.subset_univ _)
          have hTk_card : Tk.card ≤ cnt k := by
            calc Tk.card ≤ ((Finset.univ : Finset U).filter fun x => x.1 = k).card :=
                  Finset.card_le_card hTk_sub
              _ = cnt k := by
                have hbij : ((Finset.univ : Finset U).filter fun x => x.1 = k).card
                    = (Finset.univ : Finset (Fin (cnt k))).card := by
                  refine Finset.card_bij (fun x hx => cast (congrArg Fin (congrArg cnt (Finset.mem_filter.mp hx).2)) x.2)
                    (fun _ _ => Finset.mem_univ _) ?_ ?_
                  · intro x hx y hy hxy
                    have hxk : x.1 = k := (Finset.mem_filter.mp hx).2
                    have hyk : y.1 = k := (Finset.mem_filter.mp hy).2
                    rcases x with ⟨xk, xm⟩; rcases y with ⟨yk, ym⟩
                    dsimp only at hxk hyk hxy; subst hxk; subst hyk
                    exact Sigma.ext rfl (heq_of_eq (by simpa using hxy))
                  · intro m _
                    exact ⟨⟨k, m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
                simpa using hbij
          have hres_eq_card : resP k + resQ k = (Tk.card : ℤ) := by
            have hsum_ind : (Tk.card : ℤ) = ∑ x ∈ T4, if x.1 = k then (1 : ℤ) else 0 := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hsum_ind]
            dsimp only [T4]
            rw [Finset.sum_insert (by simp [hab, hac, had]),
                Finset.sum_insert (by simp [hbc, hbd]),
                Finset.sum_insert (by simp [hcd]),
                Finset.sum_singleton]
            dsimp only [resP, resQ]; ring
          rw [hres_eq_card, ← hcnt_eq k]; exact_mod_cast hTk_card
        have hresP_sum : ∑ k : Fin 4, resP k = 2 := by
          dsimp only [resP]; rw [Finset.sum_add_distrib]; simp
        have hresQ_sum : ∑ k : Fin 4, resQ k = 2 := by
          dsimp only [resQ]; rw [Finset.sum_add_distrib]; simp
        let cap : Fin 4 → ℤ := fun k => D (P.add Q) (S.yRay k) z - resP k - resQ k
        have hcap_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ cap k := fun k _ => by
          have := hres_le k; dsimp only [cap]; omega
        have hcap_sum : ∑ k : Fin 4, cap k = S.a P + S.a Q + 4 * S.b - 4 := by
          dsimp only [cap]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            hmass_PQ, h4, hresP_sum, hresQ_sum]; ring
        have hremP0 : 0 ≤ S.a P + 2 * S.b - 2 := by omega
        have hremP_le : S.a P + 2 * S.b - 2 ≤ ∑ k : Fin 4, cap k := by rw [hcap_sum]; omega
        obtain ⟨dP, hdP_bd, hdP_sum⟩ := greedy_int_alloc Finset.univ cap hcap_nn
          (S.a P + 2 * S.b - 2) hremP0 hremP_le
        let YP : Fin 4 → ℤ := fun k => resP k + dP k
        let YQ : Fin 4 → ℤ := fun k => D (P.add Q) (S.yRay k) z - YP k
        have hYP_sum : ∑ k : Fin 4, YP k = S.a P + S.b * (1 + 1) := by
          dsimp only [YP]; rw [Finset.sum_add_distrib, hresP_sum, hdP_sum]; ring
        have hYQ_sum : ∑ k : Fin 4, YQ k = S.a Q + S.b * (1 + 1) := by
          dsimp only [YQ]; rw [Finset.sum_sub_distrib, hmass_PQ, h4, hYP_sum]; ring
        obtain ⟨p, hpP, hpx, hpy⟩ := S.one_step_transfer_int P 1 zero_le_one
          (fun k => S.axisLen_pos P k) (by omega) YP
          (fun k => by
            have := (hdP_bd k (Finset.mem_univ k)).1
            dsimp only [YP, resP]; split_ifs <;> omega)
          hYP_sum
          (by have := (hdP_bd a.1 (Finset.mem_univ a.1)).1; dsimp only [YP, resP]; split_ifs <;> omega)
          (by have := (hdP_bd b.1 (Finset.mem_univ b.1)).1; dsimp only [YP, resP]; split_ifs <;> omega)
          hab₁
        obtain ⟨q, hqQ, hqx, hqy⟩ := S.one_step_transfer_int Q 1 zero_le_one
          (fun k => S.axisLen_pos Q k) (by omega) YQ
          (fun k => by
            have h := (hdP_bd k (Finset.mem_univ k)).2
            dsimp only [YQ, YP, cap, resQ] at h ⊢; split_ifs at h <;> omega)
          hYQ_sum
          (by have h := (hdP_bd c.1 (Finset.mem_univ c.1)).2
              dsimp only [YQ, YP, cap, resQ] at h ⊢; split_ifs at h <;> omega)
          (by have h := (hdP_bd d.1 (Finset.mem_univ d.1)).2
              dsimp only [YQ, YP, cap, resQ] at h ⊢; split_ifs at h <;> omega)
          hcd₂
        exact ⟨p, q, hpP, hqQ, eq_of_D_simplex_eq S (P.add Q) 0
          (by rw [D_add_pt, hpx, hqx]; dsimp only [Hx] at h4; omega)
          (fun k _ => by rw [D_add_pt, hpy k, hqy k]; dsimp only [YQ]; ring)⟩
      · -- Common isolated singleton `u ∈ U`: `C = univ.erase u.1` is an active triple with `H_{u.1} = 1`!
        set i : Fin 4 := u.1
        have hHi1 : D (P.add Q) (S.yRay i) z = 1 := by
          have hcnt1 : cnt i = 1 := by
            by_contra hne
            have hge2 : 2 ≤ cnt i := by have := hcnt_pos i; omega
            let u' : U := ⟨i, if u.2.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩⟩
            have hu'_ne : u' ≠ u := by
              intro heq
              have hv := congrArg (fun x : U => x.2.val) heq
              dsimp only [u'] at hv
              split_ifs at hv with h0 <;> simp at hv <;> omega
            exact hu1_ne u' (Finset.mem_univ u') hu'_ne (Or.inl rfl)
          rw [← hcnt_eq i, hcnt1]; norm_num
        obtain ⟨j₀, h₀, k₀, hj₀i, hh₀i, hk₀i, hj₀h, hj₀k, hh₀k⟩ := exists_other_three i
        have hu_j₀ : (⟨j₀, ⟨0, hcnt_pos j₀⟩⟩ : U) ≠ u := fun e => hj₀i (congrArg Sigma.fst e)
        have hu_h₀ : (⟨h₀, ⟨0, hcnt_pos h₀⟩⟩ : U) ≠ u := fun e => hh₀i (congrArg Sigma.fst e)
        have hu_k₀ : (⟨k₀, ⟨0, hcnt_pos k₀⟩⟩ : U) ≠ u := fun e => hk₀i (congrArg Sigma.fst e)
        have hsame_jh := hu1_eq ⟨j₀, ⟨0, hcnt_pos j₀⟩⟩ (Finset.mem_univ _)
          ⟨h₀, ⟨0, hcnt_pos h₀⟩⟩ (Finset.mem_univ _) hu_j₀ hu_h₀
        have hsame_jk := hu1_eq ⟨j₀, ⟨0, hcnt_pos j₀⟩⟩ (Finset.mem_univ _)
          ⟨k₀, ⟨0, hcnt_pos k₀⟩⟩ (Finset.mem_univ _) hu_j₀ hu_k₀
        have hlenP : S.axisLen P j₀ = 1 := by
          rcases hsame_jh with h | ⟨h1, _, _⟩
          · exact (hj₀h h).elim
          · exact h1
        have htermP := S.one_step_terminal_facet P j₀
          (fun k => by rw [hlenP]; exact S.axisLen_pos P k) (by rw [hlenP]; omega)
        have hβ_h₀ : S.β j₀ h₀ = 0 := by
          rcases hsame_jh with h | ⟨_, h2, hr⟩
          · exact (hj₀h h).elim
          · exact (htermP.2.1 h₀).mpr ⟨h2.trans hlenP.symm, hr.symm⟩
        have hβ_k₀ : S.β j₀ k₀ = 0 := by
          rcases hsame_jk with h | ⟨_, h2, hr⟩
          · exact (hj₀k h).elim
          · exact (htermP.2.1 k₀).mpr ⟨h2.trans hlenP.symm, hr.symm⟩
        rcases outside_target_sum_ge_three hz hpos S hb j₀ (Or.inl hlenP) with hsp | hge3
        · exact hsp
        · exfalso
          set C : Finset (Fin 4) := Finset.univ.filter fun r => S.β j₀ r = 0
          have hsub : Finset.univ \ C ⊆ ({i} : Finset (Fin 4)) := by
            intro r hr
            have hrnot : S.β j₀ r ≠ 0 := by simpa [C] using (Finset.mem_sdiff.mp hr).2
            rcases fin4_exhaust_four hj₀i hh₀i hk₀i hj₀h hj₀k hh₀k r with hr' | hr' | hr' | hr'
            · simp [hr']
            · rw [hr'] at hrnot; exact (hrnot (S.β_self j₀)).elim
            · rw [hr'] at hrnot; exact (hrnot hβ_h₀).elim
            · rw [hr'] at hrnot; exact (hrnot hβ_k₀).elim
          have hle1 : ∑ r ∈ Finset.univ \ C, D (P.add Q) (S.yRay r) z ≤ 1 := by
            calc ∑ r ∈ Finset.univ \ C, D (P.add Q) (S.yRay r) z
                ≤ ∑ r ∈ ({i} : Finset (Fin 4)), D (P.add Q) (S.yRay r) z :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hz (S.yRay r)
              _ = 1 := by simp [hHi1]
          omega

/-! ### 3. Missing Unit Square, Terminal Marked Tetrahedron, and Smooth 2-Face Turning -/

/-- Slot of `S.yRay r` inside the top cone `S.topCone l` for `r ≠ l`. -/
def topSlot {F : SmoothFanD 4} (S : SimplexFacet F) (l r : Fin 4) (hrl : r ≠ l) : Fin 4 :=
  Classical.choose (F.adj_shares (S.baseCone l) (S.xIdx l) (S.basePerm l r)
    (fun e => hrl ((S.basePerm l).injective e)))

lemma coneRays_topSlot {F : SmoothFanD 4} (S : SimplexFacet F) (l r : Fin 4) (hrl : r ≠ l) :
    F.coneRays (S.topCone l) (topSlot S l r hrl) = S.yRay r := by
  unfold topSlot SimplexFacet.topCone
  have h := Classical.choose_spec (F.adj_shares (S.baseCone l) (S.xIdx l) (S.basePerm l r)
    (fun e => hrl ((S.basePerm l).injective e)))
  simpa [S.coneRays_yIdx l r hrl] using h

lemma topSlot_ne_oppIdx {F : SmoothFanD 4} (S : SimplexFacet F) (l r : Fin 4) (hrl : r ≠ l) :
    topSlot S l r hrl ≠ oppIdx F (S.baseCone l) (S.xIdx l) := by
  intro heq
  exact oppRay_ne_coneRays F (S.baseCone l) (S.xIdx l) (S.basePerm l r)
    (by rw [S.coneRays_yIdx l r hrl, ← coneRays_topSlot S l r hrl, heq]; rfl)

lemma topSlot_ne_of_ne {F : SmoothFanD 4} (S : SimplexFacet F) {l r₁ r₂ : Fin 4}
    (hr₁ : r₁ ≠ l) (hr₂ : r₂ ≠ l) (hne : r₁ ≠ r₂) :
    topSlot S l r₁ hr₁ ≠ topSlot S l r₂ hr₂ := by
  intro heq
  exact hne (S.yRay_injective ((coneRays_topSlot S l r₁ hr₁).symm.trans
    (heq ▸ coneRays_topSlot S l r₂ hr₂)))

/-- If the `(y_i, y_h)` unit square is missing on `W = 0, y_k = 0` at `S.topCone l` on `L`, then
    `smallcorner_int_bound (k := 2)` forces a unit triangle on `W = 0, y_k = 0`:
    both edge lengths `m_i, m_h` at `S.topCone l` equal `1`, they share the same opposite ray
    `uRay = oppRay F (S.topCone l) m_i = oppRay F (S.topCone l) m_h` with `E uRay e_{m_i} = E uRay e_{m_h} = 1`,
    and `y_i + y_h ≤ 1` on `{W = 0, y_k = 0}`. -/
lemma missing_square_implies_unit_triangle {F : SmoothFanD 4} (S : SimplexFacet F)
    (L : SmoothPolytopeD F) {l i h : Fin 4}
    (hil : i ≠ l) (hhl : h ≠ l) (hih : i ≠ h)
    (hno_sq : ¬ ∃ pt ∈ L.toSet, DR L (S.termRay l) pt = 0 ∧
      DR L (S.yRay i) pt = 1 ∧ DR L (S.yRay h) pt = 1 ∧
      ∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → DR L (S.yRay k) pt = 0) :
    let σ_top := S.topCone l
    let m_i := topSlot S l i hil
    let m_h := topSlot S l h hhl
    let uRay := oppRay F σ_top m_i
    L.edgeLength σ_top m_i = 1 ∧
    L.edgeLength σ_top m_h = 1 ∧
    oppRay F σ_top m_h = uRay ∧
    E F uRay (F.edgeStep σ_top m_i) = 1 ∧
    E F uRay (F.edgeStep σ_top m_h) = 1 ∧
    (∀ pt ∈ L.toSet, DR L (S.termRay l) pt = 0 →
      (∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → DR L (S.yRay k) pt = 0) →
      DR L (S.yRay i) pt + DR L (S.yRay h) pt ≤ 1) := by
  intro σ_top m_i m_h uRay
  let m_W : Fin 4 := oppIdx F (S.baseCone l) (S.xIdx l)
  have hm_W : F.coneRays σ_top m_W = S.termRay l := rfl
  have hm_i : F.coneRays σ_top m_i = S.yRay i := coneRays_topSlot S l i hil
  have hm_h : F.coneRays σ_top m_h = S.yRay h := coneRays_topSlot S l h hhl
  have hm_ih : m_i ≠ m_h := topSlot_ne_of_ne S hil hhl hih
  have hm_iW : m_i ≠ m_W := topSlot_ne_oppIdx S l i hil
  have hm_hW : m_h ≠ m_W := topSlot_ne_oppIdx S l h hhl
  have hother_rays : ∀ m : Fin 4, m ≠ m_W → m ≠ m_i → m ≠ m_h →
      ∃ k : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ h ∧ F.coneRays σ_top m = S.yRay k := by
    intro m hmW hmi hmh
    rcases adj_coneRays_eq_opp_or_shared F (S.baseCone l) (S.xIdx l) m with rfl | ⟨slot, hslot, hray⟩
    · exact False.elim (hmW rfl)
    · set k := (S.basePerm l).symm slot
      have hslot_eq : S.basePerm l k = slot := (S.basePerm l).apply_symm_apply slot
      have hkl : k ≠ l := fun e => hslot (by rw [← hslot_eq, e]; rfl)
      have hray_k : F.coneRays σ_top m = S.yRay k := by
        change F.coneRays (F.adj (S.baseCone l) (S.xIdx l)) m = S.yRay k
        rw [hray, ← hslot_eq, S.coneRays_yIdx l k hkl]
      have hki : k ≠ i := fun e => hmi (F.coneRays_injective σ_top (hray_k.trans (e ▸ hm_i.symm)))
      have hkh : k ≠ h := fun e => hmh (F.coneRays_injective σ_top (hray_k.trans (e ▸ hm_h.symm)))
      exact ⟨k, hkl, hki, hkh, hray_k⟩
  let G : Set (Fin 4 → ℝ) :=
    {pt ∈ L.toSet | ∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → DR L (S.yRay k) pt = 0}
  let G0 : Set (Fin 4 → ℝ) := {pt ∈ G | DR L (S.termRay l) pt = 0}
  let proj : (Fin 4 → ℝ) → (Fin 2 → ℝ) :=
    fun pt a => if a = 0 then DR L (S.yRay i) pt else DR L (S.yRay h) pt
  let R : Set (Fin 2 → ℝ) := proj '' G0
  have hG0_comp : IsCompact G0 := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1.1)
    have hG_cl : IsClosed G := by
      have hG_eq : G = L.toSet ∩
          {pt : Fin 4 → ℝ | ∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → DR L (S.yRay k) pt = 0} := rfl
      rw [hG_eq]
      refine L.isCompact_toSet.isClosed.inter ?_
      have heq : {pt : Fin 4 → ℝ | ∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → DR L (S.yRay k) pt = 0}
          = ⋂ k : Fin 4, ⋂ (_ : k ≠ l), ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ h),
              {pt : Fin 4 → ℝ | DR L (S.yRay k) pt = 0} := by ext pt; simp
      rw [heq]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_eq (continuous_DR L (S.yRay k)) continuous_const
    exact hG_cl.inter (isClosed_eq (continuous_DR L (S.termRay l)) continuous_const)
  have hproj_cont : Continuous proj :=
    continuous_pi fun a => by dsimp only [proj]; split_ifs <;> exact continuous_DR L _
  have hR_closed : IsClosed R := (hG0_comp.image hproj_cont).isClosed
  have hR_conv : Convex ℝ R := by
    rintro _ ⟨x, ⟨⟨hxL, hxG⟩, hxW⟩, rfl⟩ _ ⟨y, ⟨⟨hyL, hyG⟩, hyW⟩, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, ⟨⟨L.convex_toSet hxL hyL ha hb hab, fun k hkl hki hkh => ?_⟩, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, hxG k hkl hki hkh, hyG k hkl hki hkh]; ring
    · rw [DR_convex_comb L _ hab, hxW, hyW]; ring
    · ext u; dsimp only [proj]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> exact DR_convex_comb L _ hab x y
  have hstep_G0 : ∀ (m_step : Fin 4) (t : ℝ),
      (m_step = m_i ∨ m_step = m_h) → 0 ≤ t → t ≤ (L.edgeLength σ_top m_step : ℝ) →
      let pt := toReal (L.vertex σ_top) + t • toReal (F.edgeStep σ_top m_step)
      pt ∈ G0 ∧
      DR L (S.yRay i) pt = (if m_step = m_i then t else 0) ∧
      DR L (S.yRay h) pt = (if m_step = m_h then t else 0) := by
    intro m_step t hm_or ht0 htle pt
    have hptL : pt ∈ L.toSet := edge_point_mem L σ_top m_step ht0 htle
    have hslack : ∀ m : Fin 4, DR L (F.coneRays σ_top m) pt = if m = m_step then t else 0 := by
      intro m; dsimp only [pt]
      rw [DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hptW : DR L (S.termRay l) pt = 0 := by
      rw [← hm_W, hslack m_W]
      have hne : m_W ≠ m_step := by rcases hm_or with rfl | rfl; exact hm_iW.symm; exact hm_hW.symm
      simp [hne]
    have hptk : ∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → DR L (S.yRay k) pt = 0 := by
      intro k hkl hki hkh
      rw [← coneRays_topSlot S l k hkl, hslack (topSlot S l k hkl)]
      have hne : topSlot S l k hkl ≠ m_step := by
        rcases hm_or with rfl | rfl
        · exact topSlot_ne_of_ne S hkl hil hki
        · exact topSlot_ne_of_ne S hkl hhl hkh
      simp [hne]
    refine ⟨⟨⟨hptL, hptk⟩, hptW⟩, ?_, ?_⟩
    · rw [← hm_i, hslack m_i]
      by_cases e : m_step = m_i
      · subst e; simp
      · simp [e, Ne.symm e]
    · rw [← hm_h, hslack m_h]
      by_cases e : m_step = m_h
      · subst e; simp
      · simp [e, Ne.symm e]
  have hR_facets : ∀ a : Fin 2, (fun b : Fin 2 => if b = a then (0 : ℝ) else 1) ∈ R := by
    intro a
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
    · obtain ⟨hmem, hi0, hh1⟩ := hstep_G0 m_h 1 (Or.inr rfl) zero_le_one
        (by exact_mod_cast L.edgeLength_pos σ_top m_h)
      refine ⟨_, hmem, ?_⟩
      ext b
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
      · dsimp only [proj]; rw [ite_eq_left rfl, hi0, ite_eq_right hm_ih.symm]; simp
      · dsimp only [proj]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh1, ite_eq_left rfl]; simp
    · obtain ⟨hmem, hi1, hh0⟩ := hstep_G0 m_i 1 (Or.inl rfl) zero_le_one
        (by exact_mod_cast L.edgeLength_pos σ_top m_i)
      refine ⟨_, hmem, ?_⟩
      ext b
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
      · dsimp only [proj]; rw [ite_eq_left rfl, hi1, ite_eq_left rfl]; simp
      · dsimp only [proj]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh0, ite_eq_right hm_ih]; simp
  have hR_miss : (fun _ : Fin 2 => (1 : ℝ)) ∉ R := by
    rintro ⟨pt, ⟨⟨hptL, hptk⟩, hptW⟩, heq⟩
    have h0 : DR L (S.yRay i) pt = 1 := by simpa [proj] using congrFun heq 0
    have h1 : DR L (S.yRay h) pt = 1 := by simpa [proj] using congrFun heq 1
    exact hno_sq ⟨pt, hptL, hptW, h0, h1, hptk⟩
  obtain ⟨a₀, hbd⟩ := smallcorner_int_bound (k := 2) (le_refl 2) hR_conv hR_closed hR_facets hR_miss
  have hG0_sum_le1 : ∀ pt ∈ G0, DR L (S.yRay i) pt + DR L (S.yRay h) pt ≤ 1 := by
    let m_a0 : Fin 4 := if a₀ = 0 then m_i else m_h
    have hm_a0_or : m_a0 = m_i ∨ m_a0 = m_h := by dsimp only [m_a0]; split_ifs <;> simp
    have hlen_a0 : L.edgeLength σ_top m_a0 = 1 := by
      obtain ⟨hmem, hi_val, hh_val⟩ := hstep_G0 m_a0 (L.edgeLength σ_top m_a0 : ℝ) hm_a0_or
        (by exact_mod_cast (by have := L.edgeLength_pos σ_top m_a0; omega : (0 : ℤ) ≤ _))
        (le_refl _)
      let v : Fin 2 → ℤ := fun b => if b = a₀ then L.edgeLength σ_top m_a0 else 0
      have hv_mem : toReal v ∈ R := by
        refine ⟨_, hmem, ?_⟩
        ext b
        rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with ha0 | ha0 <;>
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
        · dsimp only [proj, v, toReal]; rw [ite_eq_left rfl, hi_val]; simp [m_a0, ha0]
        · dsimp only [proj, v, toReal]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh_val]
          simp [m_a0, ha0, hm_ih]
        · dsimp only [proj, v, toReal]; rw [ite_eq_left rfl, hi_val]; simp [m_a0, ha0, hm_ih.symm]
        · dsimp only [proj, v, toReal]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh_val]
          simp [m_a0, ha0]
      have hv_nn : ∀ b : Fin 2, 0 ≤ v b := fun b => by
        dsimp only [v]; split_ifs
        · have := L.edgeLength_pos σ_top m_a0; omega
        · rfl
      have hle := hbd v hv_nn hv_mem
      have hva0 : v a₀ = L.edgeLength σ_top m_a0 := by simp [v]
      have hpos := L.edgeLength_pos σ_top m_a0
      omega
    let σ_a0 : F.ConeIdx := F.adj σ_top m_a0
    have hv_a0_eq : toReal (L.vertex σ_a0)
        = toReal (L.vertex σ_top) + (1 : ℝ) • toReal (F.edgeStep σ_top m_a0) := by
      dsimp only [σ_a0]; rw [L.vertex_adj_eq, hlen_a0, one_smul, one_smul, toReal_add]
    obtain ⟨hva0_G0, hva0_i, hva0_h⟩ := hstep_G0 m_a0 1 hm_a0_or zero_le_one
      (by rw [hlen_a0]; norm_num)
    rw [← hv_a0_eq] at hva0_G0 hva0_i hva0_h
    have hva0_sum : DR L (S.yRay i) (toReal (L.vertex σ_a0)) +
        DR L (S.yRay h) (toReal (L.vertex σ_a0)) = 1 := by
      rw [hva0_i, hva0_h]; fin_cases a₀ <;> simp [m_a0, hm_ih, hm_ih.symm]
    intro pt hptG0
    have hexp : DR L (S.yRay i) pt + DR L (S.yRay h) pt
        = 1 + ∑ m : Fin 4,
            ((-(E F (S.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
             (-(E F (S.yRay h) (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt := by
      rw [DR_expand_at_cone L σ_a0 (S.yRay i) pt, DR_expand_at_cone L σ_a0 (S.yRay h) pt]
      have h1 : (D L (S.yRay i) (L.vertex σ_a0) : ℝ) + (D L (S.yRay h) (L.vertex σ_a0) : ℝ) = 1 := by
        simpa [DR_toReal] using hva0_sum
      have h2 : ∑ m : Fin 4, (-(E F (S.yRay i) (F.edgeStep σ_a0 m)) : ℝ) * DR L (F.coneRays σ_a0 m) pt +
          ∑ m : Fin 4, (-(E F (S.yRay h) (F.edgeStep σ_a0 m)) : ℝ) * DR L (F.coneRays σ_a0 m) pt
          = ∑ m : Fin 4,
            ((-(E F (S.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
             (-(E F (S.yRay h) (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith
    rw [hexp]
    have hsum_np : ∑ m : Fin 4,
        ((-(E F (S.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
         (-(E F (S.yRay h) (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt ≤ 0 := by
      refine Finset.sum_nonpos fun m _ => ?_
      by_cases hfix : F.coneRays σ_a0 m = S.termRay l ∨
          ∃ k : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ h ∧ F.coneRays σ_a0 m = S.yRay k
      · rcases hfix with hW_eq | ⟨k, hkl, hki, hkh, hk_eq⟩
        · rw [hW_eq, hptG0.2, mul_zero]
        · rw [hk_eq, hptG0.1.2 k hkl hki hkh, mul_zero]
      · push Not at hfix
        let w_pt : Fin 4 → ℤ := L.vertex σ_a0 + F.edgeStep σ_a0 m
        have hw_L : toReal w_pt ∈ L.toSet := L.first_step_mem σ_a0 m
        have hw_zero_of_ne : ∀ r : F.RayIdx, D L r (L.vertex σ_a0) = 0 →
            F.coneRays σ_a0 m ≠ r → D L r w_pt = 0 := by
          intro r hr0 hne
          obtain ⟨m', hm'⟩ := exists_coneRay_of_D_eq_zero hr0
          dsimp only [w_pt]; rw [D_add, hr0, zero_sub, ← hm']
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
          have hne' : m' ≠ m := fun e => hne (e ▸ hm')
          simp [hne']
        have hw_W0 : D L (S.termRay l) w_pt = 0 := by
          have h0 : D L (S.termRay l) (L.vertex σ_a0) = 0 := by
            have h := hva0_G0.2; rw [DR_toReal] at h; exact_mod_cast h
          exact hw_zero_of_ne _ h0 hfix.1
        have hw_k0 : ∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → D L (S.yRay k) w_pt = 0 := by
          intro k hkl hki hkh
          have h0 : D L (S.yRay k) (L.vertex σ_a0) = 0 := by
            have h := hva0_G0.1.2 k hkl hki hkh; rw [DR_toReal] at h; exact_mod_cast h
          exact hw_zero_of_ne _ h0 (hfix.2 k hkl hki hkh)
        have hw_G0 : toReal w_pt ∈ G0 :=
          ⟨⟨hw_L, fun k hkl hki hkh => by rw [DR_toReal, hw_k0 k hkl hki hkh, Int.cast_zero]⟩,
           by rw [DR_toReal, hw_W0, Int.cast_zero]⟩
        let w : Fin 2 → ℤ := fun b => if b = 0 then D L (S.yRay i) w_pt else D L (S.yRay h) w_pt
        have hw_R : toReal w ∈ R := by
          refine ⟨toReal w_pt, hw_G0, ?_⟩
          ext b; fin_cases b <;> simp [proj, w, toReal]
        have hw_nn : ∀ b : Fin 2, 0 ≤ w b := fun b => by
          dsimp only [w]; split_ifs
          · exact (inP_iff.mpr hw_L) (S.yRay i)
          · exact (inP_iff.mpr hw_L) (S.yRay h)
        have hw_bd := hbd w hw_nn hw_R
        have hw_other_le1 : ∀ b : Fin 2, b ≠ a₀ → w b ≤ 1 := by
          intro b hba
          have h0 : D L (if b = 0 then S.yRay i else S.yRay h) (L.vertex σ_a0) = 0 := by
            rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with ha0 | ha0 <;>
              rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
            · exact False.elim (hba ha0.symm)
            · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
              have ht : DR L (S.yRay h) (toReal (L.vertex σ_a0)) = 0 := by
                rw [hva0_h]; simp [m_a0, ha0, hm_ih]
              rw [DR_toReal] at ht; exact_mod_cast ht
            · rw [ite_eq_left rfl]
              have ht : DR L (S.yRay i) (toReal (L.vertex σ_a0)) = 0 := by
                rw [hva0_i]; simp [m_a0, ha0, hm_ih.symm]
              rw [DR_toReal] at ht; exact_mod_cast ht
            · exact False.elim (hba ha0.symm)
          obtain ⟨m', hm'⟩ := exists_coneRay_of_D_eq_zero h0
          have hval : D L (if b = 0 then S.yRay i else S.yRay h) w_pt = if m' = m then 1 else 0 := by
            dsimp only [w_pt]; rw [D_add, h0, zero_sub, ← hm']
            dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> norm_num
          have hwb : w b = D L (if b = 0 then S.yRay i else S.yRay h) w_pt := by
            dsimp only [w]; split_ifs <;> rfl
          rw [hwb, hval]; split_ifs <;> omega
        have hw_sum_le1 : w 0 + w 1 ≤ 1 := by
          rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with ha0 | ha0
          · rw [ha0] at hw_bd hw_other_le1
            have h1 := hw_other_le1 1 (by decide)
            have h0nn := hw_nn 0; have h1nn := hw_nn 1
            by_cases h1pos : 0 < w 1
            · have hcard : 1 ≤ (Finset.univ.filter fun b : Fin 2 => b ≠ 0 ∧ 0 < w b).card :=
                Finset.card_pos.mpr ⟨1, by simp [h1pos]⟩
              omega
            · omega
          · rw [ha0] at hw_bd hw_other_le1
            have h0 := hw_other_le1 0 (by decide)
            have h0nn := hw_nn 0; have h1nn := hw_nn 1
            by_cases h0pos : 0 < w 0
            · have hcard : 1 ≤ (Finset.univ.filter fun b : Fin 2 => b ≠ 1 ∧ 0 < w b).card :=
                Finset.card_pos.mpr ⟨0, by simp [h0pos]⟩
              omega
            · omega
        have hstep_le0 : (-(E F (S.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
            (-(E F (S.yRay h) (F.edgeStep σ_a0 m)) : ℝ) ≤ 0 := by
          have hwi : w 0 = D L (S.yRay i) (L.vertex σ_a0) - E F (S.yRay i) (F.edgeStep σ_a0 m) := by
            simp [w, w_pt, D_add]
          have hwh : w 1 = D L (S.yRay h) (L.vertex σ_a0) - E F (S.yRay h) (F.edgeStep σ_a0 m) := by
            simp [w, w_pt, D_add]
          have h1_int : D L (S.yRay i) (L.vertex σ_a0) + D L (S.yRay h) (L.vertex σ_a0) = 1 := by
            have h : ((D L (S.yRay i) (L.vertex σ_a0) + D L (S.yRay h) (L.vertex σ_a0) : ℤ) : ℝ) = 1 := by
              simpa [DR_toReal] using hva0_sum
            exact_mod_cast h
          have hint : -E F (S.yRay i) (F.edgeStep σ_a0 m) + -E F (S.yRay h) (F.edgeStep σ_a0 m) ≤ 0 := by
            omega
          have hr : (((-E F (S.yRay i) (F.edgeStep σ_a0 m) + -E F (S.yRay h) (F.edgeStep σ_a0 m) : ℤ)) : ℝ) ≤ 0 := by
            exact_mod_cast hint
          simpa using hr
        exact mul_nonpos_of_nonpos_of_nonneg hstep_le0 (mem_toSet_iff_DR.mp hptG0.1.1 _)
    linarith
  have hlen_i : L.edgeLength σ_top m_i = 1 := by
    obtain ⟨hmem, hi_val, hh_val⟩ := hstep_G0 m_i (L.edgeLength σ_top m_i : ℝ) (Or.inl rfl)
      (by exact_mod_cast (by have := L.edgeLength_pos σ_top m_i; omega : (0 : ℤ) ≤ _)) (le_refl _)
    have hle := hG0_sum_le1 _ hmem
    rw [hi_val, hh_val, ite_eq_left rfl, ite_eq_right hm_ih, add_zero] at hle
    have hle_int : L.edgeLength σ_top m_i ≤ 1 := by exact_mod_cast hle
    have := L.edgeLength_pos σ_top m_i; omega
  have hlen_h : L.edgeLength σ_top m_h = 1 := by
    obtain ⟨hmem, hi_val, hh_val⟩ := hstep_G0 m_h (L.edgeLength σ_top m_h : ℝ) (Or.inr rfl)
      (by exact_mod_cast (by have := L.edgeLength_pos σ_top m_h; omega : (0 : ℤ) ≤ _)) (le_refl _)
    have hle := hG0_sum_le1 _ hmem
    rw [hi_val, hh_val, ite_eq_right hm_ih.symm, ite_eq_left rfl, zero_add] at hle
    have hle_int : L.edgeLength σ_top m_h ≤ 1 := by exact_mod_cast hle
    have := L.edgeLength_pos σ_top m_h; omega
  let σ_i : F.ConeIdx := F.adj σ_top m_i
  let σ_h : F.ConeIdx := F.adj σ_top m_h
  have hvi_eq : toReal (L.vertex σ_i)
      = toReal (L.vertex σ_top) + (1 : ℝ) • toReal (F.edgeStep σ_top m_i) := by
    dsimp only [σ_i]; rw [L.vertex_adj_eq, hlen_i, one_smul, one_smul, toReal_add]
  have hvh_eq : toReal (L.vertex σ_h)
      = toReal (L.vertex σ_top) + (1 : ℝ) • toReal (F.edgeStep σ_top m_h) := by
    dsimp only [σ_h]; rw [L.vertex_adj_eq, hlen_h, one_smul, one_smul, toReal_add]
  obtain ⟨hvi_G0, hvi_i, hvi_h⟩ := hstep_G0 m_i 1 (Or.inl rfl) zero_le_one (by rw [hlen_i]; norm_num)
  obtain ⟨hvh_G0, hvh_i, hvh_h⟩ := hstep_G0 m_h 1 (Or.inr rfl) zero_le_one (by rw [hlen_h]; norm_num)
  rw [← hvi_eq] at hvi_G0 hvi_i hvi_h
  rw [← hvh_eq] at hvh_G0 hvh_i hvh_h
  simp only [↓reduceIte, hm_ih, hm_ih.symm] at hvi_i hvi_h hvh_i hvh_h
  let c_h : ℤ := -E F uRay (F.edgeStep σ_top m_h)
  let q : ℤ := -E F uRay (F.edgeStep σ_top m_W)
  have hU_on_G : ∀ pt ∈ G,
      DR L uRay pt = 1 - DR L (S.yRay i) pt + (c_h : ℝ) * DR L (S.yRay h) pt +
        (q : ℝ) * DR L (S.termRay l) pt := by
    intro pt hptG
    dsimp only [uRay]
    rw [DR_oppRay_eq L σ_top m_i pt, hlen_i, hm_i]
    have hsub : ({m_h, m_W} : Finset (Fin 4)) ⊆ Finset.univ.erase m_i := by
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases hm with rfl | rfl; exact hm_ih.symm; exact hm_iW.symm
    rw [← Finset.sum_subset hsub, Finset.sum_pair hm_hW, hm_h, hm_W]
    · dsimp only [c_h, q, uRay]; push_cast; ring
    · intro m hm_er hm_not
      have hmi' : m ≠ m_i := (Finset.mem_erase.mp hm_er).1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
      obtain ⟨k, hkl, hki, hkh, hray⟩ := hother_rays m hm_not.2 hmi' hm_not.1
      rw [hray, hptG.2 k hkl hki hkh, mul_zero]
  have hch_ge : -1 ≤ c_h := by
    have hnn : 0 ≤ DR L uRay (toReal (L.vertex σ_h)) :=
      mem_toSet_iff_DR.mp (L.vertex_mem σ_h) uRay
    rw [hU_on_G _ hvh_G0.1, hvh_i, hvh_h, hvh_G0.2] at hnn
    have : (-1 : ℝ) ≤ (c_h : ℝ) := by linarith
    exact_mod_cast this
  have hch_le : c_h ≤ -1 := by
    obtain ⟨m_h', hm_h'⟩ := F.adj_shares σ_top m_i m_h hm_ih.symm
    rw [hm_h] at hm_h'
    let pt_step : Fin 4 → ℝ := toReal (L.vertex σ_i + F.edgeStep σ_i m_h')
    have hstepL : pt_step ∈ L.toSet := L.first_step_mem σ_i m_h'
    have hslack_step : ∀ m : Fin 4, DR L (F.coneRays σ_i m) pt_step = if m = m_h' then 1 else 0 := by
      intro m; dsimp only [pt_step]
      rw [DR_toReal, D_add, D_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hstep_W : DR L (S.termRay l) pt_step = 0 := by
      obtain ⟨m_W', hm_W'⟩ := F.adj_shares σ_top m_i m_W hm_iW.symm
      rw [hm_W] at hm_W'
      rw [← hm_W', hslack_step m_W']
      have hne : m_W' ≠ m_h' := fun e =>
        oppRay_ne_coneRays F (S.baseCone l) (S.xIdx l) (S.basePerm l h)
          (by rw [S.coneRays_yIdx l h hhl, ← hm_h', ← e, hm_W']; rfl)
      simp [hne]
    have hstep_k : ∀ k : Fin 4, k ≠ l → k ≠ i → k ≠ h → DR L (S.yRay k) pt_step = 0 := by
      intro k hkl hki hkh
      have hmk_ne : topSlot S l k hkl ≠ m_i := topSlot_ne_of_ne S hkl hil hki
      obtain ⟨m_k', hm_k'⟩ := F.adj_shares σ_top m_i (topSlot S l k hkl) hmk_ne
      rw [coneRays_topSlot S l k hkl] at hm_k'
      rw [← hm_k', hslack_step m_k']
      have hne : m_k' ≠ m_h' := fun e => hkh (S.yRay_injective (hm_k'.symm.trans (e ▸ hm_h')))
      simp [hne]
    have hstep_U : DR L uRay pt_step = 0 := by
      dsimp only [uRay, oppRay]
      change DR L (F.coneRays σ_i (oppIdx F σ_top m_i)) pt_step = 0
      rw [hslack_step]
      have hne : oppIdx F σ_top m_i ≠ m_h' := fun e =>
        oppRay_ne_coneRays F σ_top m_i m_h (by rw [hm_h, ← hm_h', ← e]; rfl)
      simp [hne]
    have hstep_h : DR L (S.yRay h) pt_step = 1 := by rw [← hm_h', hslack_step m_h']; simp
    have hstep_G0 : pt_step ∈ G0 := ⟨⟨hstepL, hstep_k⟩, hstep_W⟩
    have hU0 := hU_on_G pt_step hstep_G0.1
    rw [hstep_U, hstep_h, hstep_W] at hU0
    have hsum1 := hG0_sum_le1 pt_step hstep_G0
    rw [hstep_h] at hsum1
    have : (c_h : ℝ) ≤ -1 := by linarith
    exact_mod_cast this
  have hch : c_h = -1 := le_antisymm hch_le hch_ge
  have hEu_h : E F uRay (F.edgeStep σ_top m_h) = 1 := by dsimp only [c_h] at hch; omega
  have hU_vh0 : D L uRay (L.vertex σ_h) = 0 := by
    have h := hU_on_G (toReal (L.vertex σ_h)) hvh_G0.1
    rw [hch, hvh_i, hvh_h, hvh_G0.2, DR_toReal] at h
    have h0 : ((D L uRay (L.vertex σ_h) : ℤ) : ℝ) = 0 := by push_cast at h; linarith
    exact_mod_cast h0
  have hU_vtop : 0 < D L uRay (L.vertex σ_top) := by
    rw [D_oppRay_eq_edgeLength, hlen_i]; omega
  have hopp_h : oppRay F σ_top m_h = uRay :=
    (eq_oppRay_of_tight_adj hU_vtop hU_vh0).symm
  exact ⟨hlen_i, hlen_h, hopp_h, E_oppRay_edgeStep F σ_top m_i, hEu_h,
    fun pt hptL hptW hptk => hG0_sum_le1 pt ⟨⟨hptL, hptk⟩, hptW⟩⟩

/-- **Shared-edge unit triangles force `W = 0` (`S.termRay l`) to be a terminal marked tetrahedron `S'`:**
    Given missing `(i, h)`-square on `L₁` and missing `(i, k)`-square on `L₂` on `S.termRay l = 0`,
    build `S' : SimplexFacet F` with `S'.xRay = S.termRay l`, `S'.yRay = ![uRay, yRay i, yRay h, yRay k]`,
    `S'.a L = L.edgeLength (S.topCone l) (topSlot S l i hil)` (so `S'.a L₁ = 1` and `S'.a L₂ = 1`),
    and `S'.baseCone 0 = S.topCone l`. -/
lemma terminal_marked_tetrahedron_of_two_missing_squares {F : SmoothFanD 4} (S : SimplexFacet F)
    (L₁ L₂ : SmoothPolytopeD F) {l i h k : Fin 4}
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    (hno1 : ¬ ∃ pt ∈ L₁.toSet, DR L₁ (S.termRay l) pt = 0 ∧
      DR L₁ (S.yRay i) pt = 1 ∧ DR L₁ (S.yRay h) pt = 1 ∧
      ∀ r : Fin 4, r ≠ l → r ≠ i → r ≠ h → DR L₁ (S.yRay r) pt = 0)
    (hno2 : ¬ ∃ pt ∈ L₂.toSet, DR L₂ (S.termRay l) pt = 0 ∧
      DR L₂ (S.yRay i) pt = 1 ∧ DR L₂ (S.yRay k) pt = 1 ∧
      ∀ r : Fin 4, r ≠ l → r ≠ i → r ≠ k → DR L₂ (S.yRay r) pt = 0) :
    let σ_top := S.topCone l
    let m_i := topSlot S l i hil
    let uRay := oppRay F σ_top m_i
    ∃ S' : SimplexFacet F,
      S'.xRay = S.termRay l ∧
      S'.yRay = ![uRay, S.yRay i, S.yRay h, S.yRay k] ∧
      S'.baseCone 0 = σ_top ∧
      (∀ L : SmoothPolytopeD F, S'.a L = L.edgeLength σ_top m_i) ∧
      S'.a L₁ = 1 ∧ S'.a L₂ = 1 := by
  intro σ_top m_i uRay
  let m_W : Fin 4 := oppIdx F (S.baseCone l) (S.xIdx l)
  let m_h : Fin 4 := topSlot S l h hhl
  let m_k : Fin 4 := topSlot S l k hkl
  have hm_W : F.coneRays σ_top m_W = S.termRay l := rfl
  have hm_i : F.coneRays σ_top m_i = S.yRay i := coneRays_topSlot S l i hil
  have hm_h : F.coneRays σ_top m_h = S.yRay h := coneRays_topSlot S l h hhl
  have hm_k : F.coneRays σ_top m_k = S.yRay k := coneRays_topSlot S l k hkl
  have hm_iW : m_i ≠ m_W := topSlot_ne_oppIdx S l i hil
  have hm_hW : m_h ≠ m_W := topSlot_ne_oppIdx S l h hhl
  have hm_kW : m_k ≠ m_W := topSlot_ne_oppIdx S l k hkl
  have hm_ih : m_i ≠ m_h := topSlot_ne_of_ne S hil hhl hih
  have hm_ik : m_i ≠ m_k := topSlot_ne_of_ne S hil hkl hik
  have hm_hk : m_h ≠ m_k := topSlot_ne_of_ne S hhl hkl hhk
  obtain ⟨hlen1_i, _, hopp_h, hEu_i, hEu_h, _⟩ :=
    missing_square_implies_unit_triangle S L₁ hil hhl hih hno1
  obtain ⟨hlen2_i, _, hopp_k, _, hEu_k, _⟩ :=
    missing_square_implies_unit_triangle S L₂ hil hkl hik hno2
  let q : ℤ := -E F uRay (F.edgeStep σ_top m_W)
  let yRay' : Fin 4 → F.RayIdx := ![uRay, S.yRay i, S.yRay h, S.yRay k]
  -- Prove ray sum identity by pairing with the unimodular edge basis at `σ_top`.
  have hray_sum : ∑ r : Fin 4, F.ray (yRay' r) = q • F.ray (S.termRay l) := by
    have hpair_eq : ∀ m : Fin 4,
        intPairing (∑ r : Fin 4, F.ray (yRay' r)) (F.edgeStep σ_top m) =
        intPairing (q • F.ray (S.termRay l)) (F.edgeStep σ_top m) := by
      intro m
      have hlhs : intPairing (∑ r : Fin 4, F.ray (yRay' r)) (F.edgeStep σ_top m)
          = E F uRay (F.edgeStep σ_top m) + E F (S.yRay i) (F.edgeStep σ_top m) +
            E F (S.yRay h) (F.edgeStep σ_top m) + E F (S.yRay k) (F.edgeStep σ_top m) := by
        simp only [intPairing, Fin.sum_univ_four, yRay', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Finset.sum_apply, add_mul, Finset.sum_add_distrib, E]
      have hrhs : intPairing (q • F.ray (S.termRay l)) (F.edgeStep σ_top m)
          = q * E F (S.termRay l) (F.edgeStep σ_top m) := by
        simp only [intPairing, Pi.smul_apply, smul_eq_mul, E, mul_assoc, ← Finset.mul_sum]
      rw [hlhs, hrhs, ← hm_i, ← hm_h, ← hm_k, ← hm_W]
      change E F uRay (F.edgeStep σ_top m_i) = 1 at hEu_i
      change E F uRay (F.edgeStep σ_top m_h) = 1 at hEu_h
      change E F uRay (F.edgeStep σ_top m_k) = 1 at hEu_k
      rcases fin4_exhaust_four hm_iW hm_hW hm_kW hm_ih hm_ik hm_hk m with rfl | rfl | rfl | rfl
      · dsimp only [E, q]
        simp only [F.intPairing_coneRay_edgeStep, hm_iW, hm_hW, hm_kW, ↓reduceIte]; ring
      · rw [hEu_i]; dsimp only [E]
        simp only [F.intPairing_coneRay_edgeStep, hm_iW.symm, hm_ih.symm, hm_ik.symm, ↓reduceIte]; ring
      · rw [hEu_h]; dsimp only [E]
        simp only [F.intPairing_coneRay_edgeStep, hm_hW.symm, hm_ih, hm_hk.symm, ↓reduceIte]; ring
      · rw [hEu_k]; dsimp only [E]
        simp only [F.intPairing_coneRay_edgeStep, hm_kW.symm, hm_ik, hm_hk, ↓reduceIte]; ring
    -- Since `F.edgeStep σ_top` is a unimodular basis, equal pairings with all edge steps imply equality.
    have hdiff_zero : ∀ v : Fin 4 → ℤ,
        (∀ m : Fin 4, intPairing v (F.edgeStep σ_top m) = 0) → v = 0 := by
      intro v hv
      ext a
      have hexp := F.expand_in_edgeBasis σ_top (Pi.single a (1 : ℤ))
      have hp : intPairing v (Pi.single a (1 : ℤ)) = 0 := by
        conv_lhs => rw [hexp]
        rw [intPairing_sum_right]
        exact Finset.sum_eq_zero fun m _ => by rw [intPairing_smul_right, hv m, mul_zero]
      simpa [intPairing, Pi.single_apply] using hp
    have hsub : (∑ r : Fin 4, F.ray (yRay' r)) - q • F.ray (S.termRay l) = 0 := by
      refine hdiff_zero _ fun m => ?_
      have h1 : intPairing ((∑ r : Fin 4, F.ray (yRay' r)) - q • F.ray (S.termRay l)) (F.edgeStep σ_top m)
          = intPairing (∑ r : Fin 4, F.ray (yRay' r)) (F.edgeStep σ_top m) -
            intPairing (q • F.ray (S.termRay l)) (F.edgeStep σ_top m) := by
        simp [intPairing, sub_mul, Finset.sum_sub_distrib]
      rw [h1, hpair_eq m, sub_self]
    exact sub_eq_zero.mp hsub
  -- Construct adjacent cone slots for `j = 1, 2, 3`.
  let slotIn (m_drop m_keep : Fin 4) (hne : m_keep ≠ m_drop) : Fin 4 :=
    Classical.choose (F.adj_shares σ_top m_drop m_keep hne)
  have hslotIn : ∀ m_drop m_keep (hne : m_keep ≠ m_drop),
      F.coneRays (F.adj σ_top m_drop) (slotIn m_drop m_keep hne) = F.coneRays σ_top m_keep :=
    fun m_drop m_keep hne => Classical.choose_spec (F.adj_shares σ_top m_drop m_keep hne)
  have hslotIn_ne : ∀ m_drop m₁ m₂ (h1 : m₁ ≠ m_drop) (h2 : m₂ ≠ m_drop), m₁ ≠ m₂ →
      slotIn m_drop m₁ h1 ≠ slotIn m_drop m₂ h2 := by
    intro m_drop m₁ m₂ h1 h2 h12 heq
    exact h12 (F.coneRays_injective σ_top ((hslotIn m_drop m₁ h1).symm.trans
      (heq ▸ hslotIn m_drop m₂ h2)))
  have hslotIn_ne_opp : ∀ m_drop m_keep (h1 : m_keep ≠ m_drop),
      oppIdx F σ_top m_drop ≠ slotIn m_drop m_keep h1 := by
    intro m_drop m_keep h1 heq
    exact oppRay_ne_coneRays F σ_top m_drop m_keep
      ((hslotIn m_drop m_keep h1).symm.trans (heq ▸ rfl))
  let baseCone' : Fin 4 → F.ConeIdx := ![σ_top, F.adj σ_top m_i, F.adj σ_top m_h, F.adj σ_top m_k]
  let p0 : Equiv.Perm (Fin 4) := equivOfFour m_W m_i m_h m_k hm_iW.symm hm_hW.symm hm_kW.symm hm_ih hm_ik hm_hk
  let p1 : Equiv.Perm (Fin 4) := equivOfFour
    (oppIdx F σ_top m_i) (slotIn m_i m_W hm_iW.symm) (slotIn m_i m_h hm_ih.symm) (slotIn m_i m_k hm_ik.symm)
    (hslotIn_ne_opp m_i m_W hm_iW.symm) (hslotIn_ne_opp m_i m_h hm_ih.symm) (hslotIn_ne_opp m_i m_k hm_ik.symm)
    (hslotIn_ne m_i m_W m_h hm_iW.symm hm_ih.symm hm_hW.symm)
    (hslotIn_ne m_i m_W m_k hm_iW.symm hm_ik.symm hm_kW.symm)
    (hslotIn_ne m_i m_h m_k hm_ih.symm hm_ik.symm hm_hk)
  let p2 : Equiv.Perm (Fin 4) := equivOfFour
    (oppIdx F σ_top m_h) (slotIn m_h m_i hm_ih) (slotIn m_h m_W hm_hW.symm) (slotIn m_h m_k hm_hk.symm)
    (hslotIn_ne_opp m_h m_i hm_ih) (hslotIn_ne_opp m_h m_W hm_hW.symm) (hslotIn_ne_opp m_h m_k hm_hk.symm)
    (hslotIn_ne m_h m_i m_W hm_ih hm_hW.symm hm_iW)
    (hslotIn_ne m_h m_i m_k hm_ih hm_hk.symm hm_ik)
    (hslotIn_ne m_h m_W m_k hm_hW.symm hm_hk.symm hm_kW.symm)
  let p3 : Equiv.Perm (Fin 4) := equivOfFour
    (oppIdx F σ_top m_k) (slotIn m_k m_i hm_ik) (slotIn m_k m_h hm_hk) (slotIn m_k m_W hm_kW.symm)
    (hslotIn_ne_opp m_k m_i hm_ik) (hslotIn_ne_opp m_k m_h hm_hk) (hslotIn_ne_opp m_k m_W hm_kW.symm)
    (hslotIn_ne m_k m_i m_h hm_ik hm_hk hm_ih)
    (hslotIn_ne m_k m_i m_W hm_ik hm_kW.symm hm_iW)
    (hslotIn_ne m_k m_h m_W hm_hk hm_kW.symm hm_hW)
  let basePerm' : Fin 4 → Equiv.Perm (Fin 4) := ![p0, p1, p2, p3]
  let S' : SimplexFacet F := {
    xRay := S.termRay l
    yRay := yRay'
    b := q
    ray_sum := hray_sum
    baseCone := baseCone'
    basePerm := basePerm'
    baseCone_ray := fun a b => by
      fin_cases a <;> fin_cases b
      · simp [baseCone', basePerm', p0, hm_W]
      · simp [baseCone', basePerm', p0, yRay', hm_i]
      · simp [baseCone', basePerm', p0, yRay', hm_h]
      · simp [baseCone', basePerm', p0, yRay', hm_k]
      · simp [baseCone', basePerm', p1, yRay', uRay, oppRay]
      · simp [baseCone', basePerm', p1, hslotIn, hm_W]
      · simp [baseCone', basePerm', p1, yRay', hslotIn, hm_h]
      · simp [baseCone', basePerm', p1, yRay', hslotIn, hm_k]
      · simp [baseCone', basePerm', p2, yRay']; exact hopp_h
      · simp [baseCone', basePerm', p2, yRay', hslotIn, hm_i]
      · simp [baseCone', basePerm', p2, hslotIn, hm_W]
      · simp [baseCone', basePerm', p2, yRay', hslotIn, hm_k]
      · simp [baseCone', basePerm', p3, yRay']; exact hopp_k
      · simp [baseCone', basePerm', p3, yRay', hslotIn, hm_i]
      · simp [baseCone', basePerm', p3, yRay', hslotIn, hm_h]
      · simp [baseCone', basePerm', p3, hslotIn, hm_W]
    yRay_not_mem := fun a m => by
      fin_cases a
      · simpa [baseCone', yRay', uRay] using oppRay_ne_coneRays F σ_top m_i m
      · simpa [baseCone', yRay', hm_i] using F.adj_not_mem σ_top m_i m
      · simpa [baseCone', yRay', hm_h] using F.adj_not_mem σ_top m_h m
      · simpa [baseCone', yRay', hm_k] using F.adj_not_mem σ_top m_k m }
  have ha_eq : ∀ L : SmoothPolytopeD F, S'.a L = L.edgeLength σ_top m_i := by
    intro L
    have hms := S'.mass_sum L (L.vertex σ_top)
    have hx0 : D L S'.xRay (L.vertex σ_top) = 0 := by
      change D L (S.termRay l) (L.vertex σ_top) = 0; rw [← hm_W]; exact D_tight L σ_top m_W
    have hy1 : D L (S'.yRay 1) (L.vertex σ_top) = 0 := by
      change D L (S.yRay i) (L.vertex σ_top) = 0; rw [← hm_i]; exact D_tight L σ_top m_i
    have hy2 : D L (S'.yRay 2) (L.vertex σ_top) = 0 := by
      change D L (S.yRay h) (L.vertex σ_top) = 0; rw [← hm_h]; exact D_tight L σ_top m_h
    have hy3 : D L (S'.yRay 3) (L.vertex σ_top) = 0 := by
      change D L (S.yRay k) (L.vertex σ_top) = 0; rw [← hm_k]; exact D_tight L σ_top m_k
    have hy0 : D L (S'.yRay 0) (L.vertex σ_top) = L.edgeLength σ_top m_i := by
      change D L uRay (L.vertex σ_top) = _; exact D_oppRay_eq_edgeLength L σ_top m_i
    rw [Fin.sum_univ_four, hy0, hy1, hy2, hy3, hx0] at hms
    omega
  exact ⟨S', rfl, rfl, rfl, ha_eq, by rw [ha_eq, hlen1_i], by rw [ha_eq, hlen2_i]⟩

/-- Returning along the opposite ray of `F.adj σ j` negates the edge step `F.edgeStep σ j`. -/
lemma tet_edgeStep_adj_oppIdx {d : ℕ} (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) :
    F.edgeStep (F.adj σ j) (oppIdx F σ j) = -F.edgeStep σ j := by
  have hexp := F.expand_in_edgeBasis (F.adj σ j) (-F.edgeStep σ j)
  have hcoeff : ∀ m : Fin d,
      -intPairing (F.ray (F.coneRays (F.adj σ j) m)) (-F.edgeStep σ j)
        = if m = oppIdx F σ j then 1 else 0 := by
    intro m
    rw [intPairing_neg_right, neg_neg]
    rcases adj_coneRays_eq_opp_or_shared F σ j m with rfl | ⟨l, hlj, hml⟩
    · simp only [↓reduceIte]; exact E_oppRay_edgeStep F σ j
    · have hne : m ≠ oppIdx F σ j := fun e =>
        oppRay_ne_coneRays F σ j l (hml.symm.trans (by rw [e]; rfl))
      simp only [hne, ↓reduceIte, hml]
      have h0 := F.intPairing_coneRay_edgeStep σ l j
      simpa [hlj] using h0
  simpa [hcoeff] using hexp.symm

/-- **Universal Smooth 2-Face Turning Theorem (Lemma `turn` on any smooth 2-face of `L`):**
    On a 2-face `G = {r_a = 0, r_b = 0}` of a smooth 4-polytope `L`, suppose `σ_0` is a vertex of `G`
    with incident rays `(r_a, r_b, r_0, vRay)` and the affine relation
    `r_0 = B + d * v - u` holds on `{r_a = 0, r_b = 0}`.
    If `G` contains a point with `v ≥ m` (`m : ℕ`, `1 ≤ m`), then `G` contains a point at `v = m`
    with `u ≥ B + d * m - m * (m - 1) / 2`. -/
theorem smooth_twoface_turning {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (r_a r_b uRay vRay r_0 : F.RayIdx)
    (σ_0 : F.ConeIdx) (j_a j_b j_0 j_v : Fin 4)
    (hab : j_a ≠ j_b) (ha0 : j_a ≠ j_0) (hav : j_a ≠ j_v)
    (hb0 : j_b ≠ j_0) (hbv : j_b ≠ j_v) (h0v : j_0 ≠ j_v)
    (hra : F.coneRays σ_0 j_a = r_a) (hrb : F.coneRays σ_0 j_b = r_b)
    (hr0 : F.coneRays σ_0 j_0 = r_0) (hrv : F.coneRays σ_0 j_v = vRay)
    (B d : ℤ)
    (hformula : ∀ pt : Fin 4 → ℝ, DR L r_a pt = 0 → DR L r_b pt = 0 →
      DR L r_0 pt = (B : ℝ) + (d : ℝ) * DR L vRay pt - DR L uRay pt)
    (m : ℕ) (hm : 1 ≤ m)
    (hreach : ∃ pt_hi ∈ L.toSet, DR L r_a pt_hi = 0 ∧ DR L r_b pt_hi = 0 ∧
      (m : ℝ) ≤ DR L vRay pt_hi) :
    ∃ pt ∈ L.toSet, DR L r_a pt = 0 ∧ DR L r_b pt = 0 ∧
      DR L vRay pt = (m : ℝ) ∧
      (B : ℝ) + (d : ℝ) * (m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ DR L uRay pt := by
  obtain ⟨pt_hi, hhiL, hhi_a, hhi_b, hhi_v⟩ := hreach
  -- Strong induction on the remaining vertical distance `gap = (m - v_0).toNat`.
  suffices hwalk : ∀ (gap : ℕ) (ρ : F.ConeIdx) (ja jb jprev jcur : Fin 4),
      ja ≠ jb → ja ≠ jprev → ja ≠ jcur → jb ≠ jprev → jb ≠ jcur → jprev ≠ jcur →
      F.coneRays ρ ja = r_a → F.coneRays ρ jb = r_b →
      let u0 : ℤ := D L uRay (L.vertex ρ)
      let v0 : ℤ := D L vRay (L.vertex ρ)
      let a : ℤ := -E F uRay (F.edgeStep ρ jprev)
      let b : ℤ := -E F vRay (F.edgeStep ρ jprev)
      let a_bk : ℤ := -E F uRay (F.edgeStep ρ jcur)
      let b_bk : ℤ := -E F vRay (F.edgeStep ρ jcur)
      0 ≤ v0 → v0 < (m : ℤ) → ((m : ℤ) - v0).toNat ≤ gap →
      1 ≤ b → a * b_bk - a_bk * b = 1 →
      (B : ℝ) + (d : ℝ) * (v0 : ℝ) - (v0 : ℝ) * ((v0 : ℝ) - 1) / 2 ≤ (u0 : ℝ) →
      (d : ℝ) - (v0 : ℝ) ≤ (a : ℝ) / (b : ℝ) →
      ∃ pt ∈ L.toSet, DR L r_a pt = 0 ∧ DR L r_b pt = 0 ∧
        DR L vRay pt = (m : ℝ) ∧
        (B : ℝ) + (d : ℝ) * (m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ DR L uRay pt by
    -- Verify the base invariants at `σ_0` with `jprev = j_v`, `jcur = j_0`.
    have hv0 : D L vRay (L.vertex σ_0) = 0 := by rw [← hrv]; exact D_tight L σ_0 j_v
    have hu0 : D L uRay (L.vertex σ_0) = B := by
      have hf := hformula (toReal (L.vertex σ_0))
        (by rw [← hra]; exact DR_tight L σ_0 j_a) (by rw [← hrb]; exact DR_tight L σ_0 j_b)
      rw [← hr0, DR_tight, ← hrv, DR_tight, DR_toReal] at hf
      have : (D L uRay (L.vertex σ_0) : ℝ) = (B : ℝ) := by linarith
      exact_mod_cast this
    have hb_init : -E F vRay (F.edgeStep σ_0 j_v) = 1 := by
      dsimp only [E]; rw [← hrv, F.intPairing_coneRay_edgeStep]; simp
    have hbbk_init : -E F vRay (F.edgeStep σ_0 j_0) = 0 := by
      dsimp only [E]; rw [← hrv, F.intPairing_coneRay_edgeStep]; simp [h0v.symm]
    have ha_init : -E F uRay (F.edgeStep σ_0 j_v) = d := by
      let p1 : Fin 4 → ℤ := L.vertex σ_0 + F.edgeStep σ_0 j_v
      have hp_slack : ∀ j : Fin 4, D L (F.coneRays σ_0 j) p1 = if j = j_v then 1 else 0 := by
        intro j; dsimp only [p1]; rw [D_add, D_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> norm_num
      have hf := hformula (toReal p1)
        (by rw [DR_toReal, ← hra, hp_slack j_a, ite_eq_right hav]; norm_num)
        (by rw [DR_toReal, ← hrb, hp_slack j_b, ite_eq_right hbv]; norm_num)
      rw [DR_toReal, ← hr0, hp_slack j_0, ite_eq_right h0v,
          DR_toReal, ← hrv, hp_slack j_v, ite_eq_left rfl, DR_toReal] at hf
      have hu1 : D L uRay p1 = B + (-E F uRay (F.edgeStep σ_0 j_v)) := by
        dsimp only [p1]; rw [D_add, hu0]; ring
      rw [hu1] at hf
      have : ((B + (-E F uRay (F.edgeStep σ_0 j_v)) : ℤ) : ℝ) = ((B + d : ℤ) : ℝ) := by
        push_cast at hf ⊢; linarith
      have : B + (-E F uRay (F.edgeStep σ_0 j_v)) = B + d := by exact_mod_cast this
      omega
    have habk_init : -E F uRay (F.edgeStep σ_0 j_0) = -1 := by
      let p1 : Fin 4 → ℤ := L.vertex σ_0 + F.edgeStep σ_0 j_0
      have hp_slack : ∀ j : Fin 4, D L (F.coneRays σ_0 j) p1 = if j = j_0 then 1 else 0 := by
        intro j; dsimp only [p1]; rw [D_add, D_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> norm_num
      have hf := hformula (toReal p1)
        (by rw [DR_toReal, ← hra, hp_slack j_a, ite_eq_right ha0]; norm_num)
        (by rw [DR_toReal, ← hrb, hp_slack j_b, ite_eq_right hb0]; norm_num)
      rw [DR_toReal, ← hr0, hp_slack j_0, ite_eq_left rfl,
          DR_toReal, ← hrv, hp_slack j_v, ite_eq_right h0v.symm, DR_toReal] at hf
      have hu1 : D L uRay p1 = B + (-E F uRay (F.edgeStep σ_0 j_0)) := by
        dsimp only [p1]; rw [D_add, hu0]; ring
      rw [hu1] at hf
      have : ((B + (-E F uRay (F.edgeStep σ_0 j_0)) : ℤ) : ℝ) = ((B - 1 : ℤ) : ℝ) := by
        push_cast at hf ⊢; linarith
      have : B + (-E F uRay (F.edgeStep σ_0 j_0)) = B - 1 := by exact_mod_cast this
      omega
    exact hwalk m σ_0 j_a j_b j_v j_0 hab hav ha0 hbv hb0 h0v.symm hra hrb
      (by omega) (by omega) (by omega) (by omega)
      (by rw [ha_init, hb_init, habk_init, hbbk_init]; ring)
      (by rw [hu0, hv0]; push_cast; linarith)
      (by rw [ha_init, hb_init, hv0]; push_cast; linarith)
  intro gap
  induction gap with
  | zero =>
    intro ρ ja jb jprev jcur _ _ _ _ _ _ _ _ u0 v0 a b a_bk b_bk hv0_nn hv0_lt hgap
    omega
  | succ gap ih =>
    intro ρ ja jb jprev jcur hab hap hac hbp hbc hpc hra hrb u0 v0 a b a_bk b_bk
      hv0_nn hv0_lt hgap hb1 hdet hu0_bd hslope
    let L_edge : ℤ := L.edgeLength ρ jprev
    have hL_pos : 1 ≤ L_edge := L.edgeLength_pos ρ jprev
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      linarith
    have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
    -- Check if the edge leaving `ρ` along `jprev` already reaches or crosses `v = m`.
    by_cases hreach_m : (m : ℤ) ≤ v0 + L_edge * b
    · let t : ℝ := ((m : ℝ) - (v0 : ℝ)) / (b : ℝ)
      have ht0 : 0 ≤ t := div_nonneg (by
        have hlt : (v0 : ℝ) < (m : ℝ) := by exact_mod_cast hv0_lt
        linarith) (le_of_lt hb_pos)
      have htle : t ≤ (L_edge : ℝ) := by
        rw [div_le_iff₀ hb_pos]
        have : (m : ℝ) ≤ (v0 : ℝ) + (L_edge : ℝ) * (b : ℝ) := by exact_mod_cast hreach_m
        linarith
      let pt : Fin 4 → ℝ := toReal (L.vertex ρ) + t • toReal (F.edgeStep ρ jprev)
      have hptL : pt ∈ L.toSet := edge_point_mem L ρ jprev ht0 htle
      have hpt_a : DR L r_a pt = 0 := by
        dsimp only [pt]; rw [← hra, DR_add_smul_int, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hap]
      have hpt_b : DR L r_b pt = 0 := by
        dsimp only [pt]; rw [← hrb, DR_add_smul_int, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hbp]
      have hpt_v : DR L vRay pt = (m : ℝ) := by
        dsimp only [pt]; rw [DR_add_smul_int, DR_toReal]
        have hb_eq : (-(E F vRay (F.edgeStep ρ jprev)) : ℝ) = (b : ℝ) := by dsimp [b]; push_cast; ring
        have hstep : DR L vRay (toReal (L.vertex ρ)) = (v0 : ℝ) := by rw [DR_toReal]
        have : (v0 : ℝ) - t * (E F vRay (F.edgeStep ρ jprev) : ℝ) = (v0 : ℝ) + t * (b : ℝ) := by
          dsimp [b]; push_cast; ring
        rw [this]; dsimp only [t]; rw [div_mul_cancel₀ _ hb_ne]; ring
      have hpt_u : (B : ℝ) + (d : ℝ) * (m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ DR L uRay pt := by
        have hu_eq : DR L uRay pt = (u0 : ℝ) + ((m : ℝ) - (v0 : ℝ)) * ((a : ℝ) / (b : ℝ)) := by
          dsimp only [pt]; rw [DR_add_smul_int, DR_toReal]
          have : (u0 : ℝ) - t * (E F uRay (F.edgeStep ρ jprev) : ℝ) = (u0 : ℝ) + t * (a : ℝ) := by
            dsimp [a]; push_cast; ring
          rw [this]; dsimp only [t]; ring
        rw [hu_eq]
        have hdm_ge1 : (1 : ℝ) ≤ (m : ℝ) - (v0 : ℝ) := by
          have : (1 : ℤ) ≤ (m : ℤ) - v0 := by omega
          exact_mod_cast this
        have hmul_le : ((m : ℝ) - (v0 : ℝ)) * ((d : ℝ) - (v0 : ℝ))
            ≤ ((m : ℝ) - (v0 : ℝ)) * ((a : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hslope (by linarith)
        have hquad : 0 ≤ ((m : ℝ) - (v0 : ℝ)) * (((m : ℝ) - (v0 : ℝ)) - 1) / 2 := by
          nlinarith
        linarith
      exact ⟨pt, hptL, hpt_a, hpt_b, hpt_v, hpt_u⟩
    · -- Otherwise `v0' = v0 + L_edge * b < m`; advance to `ρ' = F.adj ρ jprev`!
      let ρ' : F.ConeIdx := F.adj ρ jprev
      obtain ⟨ja', hja'⟩ := F.adj_shares ρ jprev ja hap
      obtain ⟨jb', hjb'⟩ := F.adj_shares ρ jprev jb hbp
      obtain ⟨jprev', hjprev'⟩ := F.adj_shares ρ jprev jcur hpc.symm
      let jcur' : Fin 4 := oppIdx F ρ jprev
      have hja'_eq : F.coneRays ρ' ja' = r_a := hja'.trans hra
      have hjb'_eq : F.coneRays ρ' jb' = r_b := hjb'.trans hrb
      have hjprev'_eq : F.coneRays ρ' jprev' = F.coneRays ρ jcur := hjprev'
      have hab' : ja' ≠ jb' := fun e => hab (F.coneRays_injective ρ (hja'.symm.trans (e ▸ hjb')))
      have hap' : ja' ≠ jprev' := fun e => hac (F.coneRays_injective ρ (hja'.symm.trans (e ▸ hjprev')))
      have hbp' : jb' ≠ jprev' := fun e => hbc (F.coneRays_injective ρ (hjb'.symm.trans (e ▸ hjprev')))
      have hac' : ja' ≠ jcur' := fun e => oppRay_ne_coneRays F ρ jprev ja (hja'.symm.trans (e ▸ rfl))
      have hbc' : jb' ≠ jcur' := fun e => oppRay_ne_coneRays F ρ jprev jb (hjb'.symm.trans (e ▸ rfl))
      have hpc' : jprev' ≠ jcur' := fun e => oppRay_ne_coneRays F ρ jprev jcur (hjprev'.symm.trans (e ▸ rfl))
      -- Compute `(u0', v0')` and `(a', b', a_bk', b_bk')` at `ρ'`.
      let u0' : ℤ := D L uRay (L.vertex ρ')
      let v0' : ℤ := D L vRay (L.vertex ρ')
      let a' : ℤ := -E F uRay (F.edgeStep ρ' jprev')
      let b' : ℤ := -E F vRay (F.edgeStep ρ' jprev')
      let a_bk' : ℤ := -E F uRay (F.edgeStep ρ' jcur')
      let b_bk' : ℤ := -E F vRay (F.edgeStep ρ' jcur')
      have hu0'_eq : u0' = u0 + L_edge * a := by
        dsimp only [u0', ρ', u0, L_edge, a]; rw [L.vertex_adj_eq, D_add, E_smul]; ring
      have hv0'_eq : v0' = v0 + L_edge * b := by
        dsimp only [v0', ρ', v0, L_edge, b]; rw [L.vertex_adj_eq, D_add, E_smul]; ring
      have habk'_eq : a_bk' = -a := by
        dsimp only [a_bk', ρ', jcur', a, E]; rw [tet_edgeStep_adj_oppIdx, intPairing_neg_right]
      have hbbk'_eq : b_bk' = -b := by
        dsimp only [b_bk', ρ', jcur', b, E]; rw [tet_edgeStep_adj_oppIdx, intPairing_neg_right]
      -- Prove `a * b' - a' * b = 1` by testing `D L (F.coneRays ρ jcur) p = a*(v - v0) - b*(u - u0)`
      -- at `p = L.vertex ρ' + F.edgeStep ρ' jprev'`!
      have hdet' : a * b' - a' * b = 1 := by
        let p_step : Fin 4 → ℤ := L.vertex ρ' + F.edgeStep ρ' jprev'
        have hp_slack' : ∀ m : Fin 4, D L (F.coneRays ρ' m) p_step = if m = jprev' then 1 else 0 := by
          intro m; dsimp only [p_step]; rw [D_add, D_tight]
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> norm_num
        have hp_a : D L (F.coneRays ρ ja) p_step = 0 := by
          rw [← hja', hp_slack' ja', ite_eq_right hap']
        have hp_b : D L (F.coneRays ρ jb) p_step = 0 := by
          rw [← hjb', hp_slack' jb', ite_eq_right hbp']
        have hp_cur : D L (F.coneRays ρ jcur) p_step = 1 := by
          rw [← hjprev', hp_slack' jprev', ite_eq_left rfl]
        have hu_exp : D L uRay p_step = u0 + a * D L (F.coneRays ρ jprev) p_step + a_bk * 1 := by
          rw [D_expand_at_cone L ρ uRay p_step, sum_fin4_four hab.symm hap.symm hac.symm hbp hbc hpc,
              hp_a, hp_b, hp_cur]
          dsimp only [u0, a, a_bk]; ring
        have hv_exp : D L vRay p_step = v0 + b * D L (F.coneRays ρ jprev) p_step + b_bk * 1 := by
          rw [D_expand_at_cone L ρ vRay p_step, sum_fin4_four hab.symm hap.symm hac.symm hbp hbc hpc,
              hp_a, hp_b, hp_cur]
          dsimp only [v0, b, b_bk]; ring
        have hu_step : D L uRay p_step = u0' + a' := by
          dsimp only [p_step, u0', a']; rw [D_add]; ring
        have hv_step : D L vRay p_step = v0' + b' := by
          dsimp only [p_step, v0', b']; rw [D_add]; ring
        -- Eliminate `D L (F.coneRays ρ jprev) p_step` using `a * b_bk - a_bk * b = 1`!
        have hcomb : a * (D L vRay p_step - v0) - b * (D L uRay p_step - u0) = 1 := by
          rw [hu_exp, hv_exp]
          calc a * (v0 + b * D L (F.coneRays ρ jprev) p_step + b_bk * 1 - v0) -
                  b * (u0 + a * D L (F.coneRays ρ jprev) p_step + a_bk * 1 - u0)
              = a * b_bk - a_bk * b := by ring
            _ = 1 := hdet
        rw [hu_step, hv_step, hu0'_eq, hv0'_eq] at hcomb
        linarith
      -- Prove `1 ≤ b'` from `DR_expand_at_cone L ρ' vRay pt_hi`.
      have hb'1 : 1 ≤ b' := by
        have hv_hi := DR_expand_at_cone L ρ' vRay pt_hi
        rw [sum_fin4_four hab'.symm hap'.symm hac'.symm hbp' hbc' hpc',
            hja'_eq, hjb'_eq, hhi_a, hhi_b] at hv_hi
        have hr_cur'_nn : 0 ≤ DR L (F.coneRays ρ' jcur') pt_hi := mem_toSet_iff_DR.mp hhiL _
        have hr_prev'_nn : 0 ≤ DR L (F.coneRays ρ' jprev') pt_hi := mem_toSet_iff_DR.mp hhiL _
        have hmul_pos : 0 < (b' : ℝ) * DR L (F.coneRays ρ' jprev') pt_hi := by
          have hv0'_lt_r : (v0' : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : v0' < (m : ℤ))
          have h1 : (-(E F vRay (F.edgeStep ρ' jprev')) : ℝ) = (b' : ℝ) := by dsimp [b']; push_cast; ring
          have h2 : (-(E F vRay (F.edgeStep ρ' jcur')) : ℝ) = -(b : ℝ) := by
            have := hbbk'_eq; dsimp only [b_bk'] at this
            have : (-(E F vRay (F.edgeStep ρ' jcur')) : ℤ) = -b := this
            exact_mod_cast this
          have h3 : (b : ℝ) * DR L (F.coneRays ρ' jcur') pt_hi ≥ 0 := mul_nonneg (le_of_lt hb_pos) hr_cur'_nn
          rw [h1, h2] at hv_hi
          change DR L vRay pt_hi = (v0' : ℝ) + _ at hv_hi
          linarith
        have hb'_pos_r : (0 : ℝ) < (b' : ℝ) := by
          by_contra hle; push Not at hle
          have := mul_nonpos_of_nonpos_of_nonneg hle hr_prev'_nn
          linarith
        have hb'_pos : (0 : ℤ) < b' := by exact_mod_cast hb'_pos_r
        omega
      -- Prove the updated lower bounds at `ρ'`.
      have hv0'_ge : v0 + 1 ≤ v0' := by nlinarith
      have hu0'_bd : (B : ℝ) + (d : ℝ) * (v0' : ℝ) - (v0' : ℝ) * ((v0' : ℝ) - 1) / 2 ≤ (u0' : ℝ) := by
        have hu0'_r : (u0' : ℝ) = (u0 : ℝ) + ((v0' : ℝ) - (v0 : ℝ)) * ((a : ℝ) / (b : ℝ)) := by
          have h1 : (u0' : ℝ) = (u0 : ℝ) + (L_edge : ℝ) * (a : ℝ) := by exact_mod_cast hu0'_eq
          have h2 : (v0' : ℝ) - (v0 : ℝ) = (L_edge : ℝ) * (b : ℝ) := by
            have : v0' - v0 = L_edge * b := by omega
            exact_mod_cast this
          rw [h1, h2]; field_simp [hb_ne]
        rw [hu0'_r]
        have hdv_ge1 : (1 : ℝ) ≤ (v0' : ℝ) - (v0 : ℝ) := by
          have : (1 : ℤ) ≤ v0' - v0 := by omega
          exact_mod_cast this
        have hmul_le : ((v0' : ℝ) - (v0 : ℝ)) * ((d : ℝ) - (v0 : ℝ))
            ≤ ((v0' : ℝ) - (v0 : ℝ)) * ((a : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hslope (by linarith)
        have hquad : 0 ≤ ((v0' : ℝ) - (v0 : ℝ)) * (((v0' : ℝ) - (v0 : ℝ)) - 1) / 2 := by nlinarith
        linarith
      have hslope' : (d : ℝ) - (v0' : ℝ) ≤ (a' : ℝ) / (b' : ℝ) := by
        have hdrop := smooth_slope_drop hb1 hb'1 hdet'
        have hv_r : (v0 : ℝ) + 1 ≤ (v0' : ℝ) := by exact_mod_cast hv0'_ge
        linarith
      exact ih ρ' ja' jb' jprev' jcur' hab' hap' hac' hbp' hbc' hpc' hja'_eq hjb'_eq
        (by omega) (by omega) (by omega) hb'1
        (by change a' * b_bk' - a_bk' * b' = 1; rw [habk'_eq, hbbk'_eq]; linarith) hu0'_bd hslope'

/-! ### 4. Smooth 2-Face Fan `faceFan2` and "An Exceptional Tetrahedron" (Section 7.2) -/

/-- The two indices of `Fin 4` distinct from distinct `a, b : Fin 4`. -/
private def otherTwo (a b : Fin 4) (hab : a ≠ b) : Fin 2 → Fin 4 :=
  let h := exists_other_two hab.symm
  ![Classical.choose h, Classical.choose (Classical.choose_spec h)]

private lemma otherTwo_spec (a b : Fin 4) (hab : a ≠ b) :
    let f := otherTwo a b hab
    f 0 ≠ a ∧ f 1 ≠ a ∧ f 0 ≠ b ∧ f 1 ≠ b ∧ f 0 ≠ f 1 := by
  dsimp only [otherTwo]
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_other_two hab.symm))
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1.symm, hspec.2.2.2.1.symm, hspec.2.2.2.2⟩

private lemma otherTwo_ne_left (a b : Fin 4) (hab : a ≠ b) (k : Fin 2) :
    otherTwo a b hab k ≠ a := by
  have h := otherTwo_spec a b hab
  fin_cases k; exact h.1; exact h.2.1

private lemma otherTwo_ne_right (a b : Fin 4) (hab : a ≠ b) (k : Fin 2) :
    otherTwo a b hab k ≠ b := by
  have h := otherTwo_spec a b hab
  fin_cases k; exact h.2.2.1; exact h.2.2.2.1

private lemma otherTwo_injective (a b : Fin 4) (hab : a ≠ b) :
    Function.Injective (otherTwo a b hab) := by
  have h := otherTwo_spec a b hab
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact (h.2.2.2.2 hxy).elim
  · exact (h.2.2.2.2 hxy.symm).elim
  · rfl

private lemma otherTwo_exhaust (a b : Fin 4) (hab : a ≠ b) (x : Fin 4) :
    x = a ∨ x = b ∨ ∃ k : Fin 2, otherTwo a b hab k = x := by
  have h := otherTwo_spec a b hab
  rcases fin4_exhaust_four hab.symm h.1 h.2.1 h.2.2.1.symm h.2.2.2.1.symm h.2.2.2.2 x with
    rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)

private lemma sum_univ_otherTwo {M : Type*} [AddCommMonoid M] (a b : Fin 4) (hab : a ≠ b)
    (f : Fin 4 → M) :
    ∑ x : Fin 4, f x = f a + f b + ∑ k : Fin 2, f (otherTwo a b hab k) := by
  have h := otherTwo_spec a b hab
  rw [sum_fin4_four hab.symm h.1 h.2.1 h.2.2.1.symm h.2.2.2.1.symm h.2.2.2.2, Fin.sum_univ_two]
  ac_rfl

private lemma vec_eq_neg_unimodInv2_col (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : |M.det| = 1)
    (j : Fin 2) (v : Fin 2 → ℤ)
    (hrow : ∀ a : Fin 2, ∑ b : Fin 2, M a b * v b = if a = j then -1 else 0) :
    v = fun k => -(CommonFan.unimodInv2 M k j) := by
  have hmul := CommonFan.unimodInv2_mul hM
  ext k
  calc v k = ∑ b : Fin 2, (if k = b then (1 : ℤ) else 0) * v b := by simp
    _ = ∑ b : Fin 2, (∑ a : Fin 2, CommonFan.unimodInv2 M k a * M a b) * v b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hkb := congrFun (congrFun hmul k) b
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * v b) hkb.symm
    _ = ∑ a : Fin 2, CommonFan.unimodInv2 M k a * (∑ b : Fin 2, M a b * v b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
    _ = ∑ a : Fin 2, CommonFan.unimodInv2 M k a * (if a = j then -1 else 0) :=
          Finset.sum_congr rfl fun a _ => by rw [hrow a]
    _ = -(CommonFan.unimodInv2 M k j) := by simp

private lemma abs_det_submatrix_perm_4d (σ : Equiv.Perm (Fin 4))
    (M : Matrix (Fin 4) (Fin 4) ℤ) :
    |(M.submatrix σ id).det| = |M.det| := by
  rw [Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Complete smooth 2D fan induced on the 2-face `{r_a = 0, r_b = 0}` of a complete smooth 4D
    fan `F`, in the incident-edge basis `(e_{j0}, e_{j1})` at a reference cone `σ0` containing
    `r_a, r_b`. -/
def faceFan2 {F : SmoothFanD 4} (P : SmoothPolytopeD F)
    (r_a r_b : F.RayIdx) (hrab : r_a ≠ r_b)
    (σ0 : F.ConeIdx) (ja0 jb0 j0 j1 : Fin 4)
    (hab0 : ja0 ≠ jb0) (ha0 : ja0 ≠ j0) (ha1 : ja0 ≠ j1)
    (hb0 : jb0 ≠ j0) (hb1 : jb0 ≠ j1) (h01 : j0 ≠ j1)
    (hσa : F.coneRays σ0 ja0 = r_a) (hσb : F.coneRays σ0 jb0 = r_b) : CommonFan.SmoothFan2D :=
  let ConeIdx2 := { σ : F.ConeIdx // (∃ ja : Fin 4, F.coneRays σ ja = r_a) ∧
    (∃ jb : Fin 4, F.coneRays σ jb = r_b) }
  let RayIdx2 := { r : F.RayIdx // r ≠ r_a ∧ r ≠ r_b ∧
    ∃ σ : ConeIdx2, ∃ l : Fin 4, F.coneRays σ.1 l = r }
  let idxA (σ : ConeIdx2) : Fin 4 := Classical.choose σ.2.1
  have hidxA : ∀ σ : ConeIdx2, F.coneRays σ.1 (idxA σ) = r_a :=
    fun σ => Classical.choose_spec σ.2.1
  let idxB (σ : ConeIdx2) : Fin 4 := Classical.choose σ.2.2
  have hidxB : ∀ σ : ConeIdx2, F.coneRays σ.1 (idxB σ) = r_b :=
    fun σ => Classical.choose_spec σ.2.2
  have hidxAB : ∀ σ : ConeIdx2, idxA σ ≠ idxB σ := fun σ h =>
    hrab ((hidxA σ).symm.trans (h ▸ hidxB σ))
  let idx2 (σ : ConeIdx2) (k : Fin 2) : Fin 4 := otherTwo (idxA σ) (idxB σ) (hidxAB σ) k
  have hidx2_neA : ∀ (σ : ConeIdx2) (k : Fin 2), idx2 σ k ≠ idxA σ :=
    fun σ k => otherTwo_ne_left (idxA σ) (idxB σ) (hidxAB σ) k
  have hidx2_neB : ∀ (σ : ConeIdx2) (k : Fin 2), idx2 σ k ≠ idxB σ :=
    fun σ k => otherTwo_ne_right (idxA σ) (idxB σ) (hidxAB σ) k
  have hidx2_inj : ∀ σ : ConeIdx2, Function.Injective (idx2 σ) :=
    fun σ => otherTwo_injective (idxA σ) (idxB σ) (hidxAB σ)
  let baseIdx : Fin 2 → Fin 4 := ![j0, j1]
  have hbase_neA : ∀ k : Fin 2, baseIdx k ≠ ja0 := fun k => by
    fin_cases k; exact ha0.symm; exact ha1.symm
  have hbase_neB : ∀ k : Fin 2, baseIdx k ≠ jb0 := fun k => by
    fin_cases k; exact hb0.symm; exact hb1.symm
  have hbase_inj : Function.Injective baseIdx := fun a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (h01 hab).elim
    · exact (h01 hab.symm).elim
    · rfl
  let rayFn : RayIdx2 → (Fin 2 → ℤ) :=
    fun r k => intPairing (F.ray r.1) (F.edgeStep σ0 (baseIdx k))
  let coneRaysFn : ConeIdx2 → Fin 2 → RayIdx2 := fun σ k =>
    ⟨F.coneRays σ.1 (idx2 σ k),
      ⟨fun heq => hidx2_neA σ k (F.coneRays_injective σ.1 (heq.trans (hidxA σ).symm)),
       fun heq => hidx2_neB σ k (F.coneRays_injective σ.1 (heq.trans (hidxB σ).symm)),
       σ, idx2 σ k, rfl⟩⟩
  have hcone_unimod : ∀ σ : ConeIdx2,
      |(Matrix.of (fun a b => rayFn (coneRaysFn σ a) b)).det| = 1 := fun σ => by
    let pσ : Equiv.Perm (Fin 4) := equivOfFour (idxA σ) (idxB σ) (idx2 σ 0) (idx2 σ 1)
      (hidxAB σ) (hidx2_neA σ 0).symm (hidx2_neA σ 1).symm
      (hidx2_neB σ 0).symm (hidx2_neB σ 1).symm
      (fun h => by have := hidx2_inj σ h; contradiction)
    let p0 : Equiv.Perm (Fin 4) := equivOfFour ja0 jb0 j0 j1 hab0 ha0 ha1 hb0 hb1 h01
    let R : Matrix (Fin 4) (Fin 4) ℤ := (F.coneMatrix σ.1).submatrix pσ id
    let Emat : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun r c => F.edgeStep σ0 r c)
    let E : Matrix (Fin 4) (Fin 4) ℤ := (Emat.submatrix p0 id)ᵀ
    have hRE_det : |(R * E).det| = 1 := by
      have hR_det : |R.det| = 1 := by rw [abs_det_submatrix_perm_4d]; exact F.cone_unimod σ.1
      have hE_det : |E.det| = 1 := by
        rw [Matrix.det_transpose, abs_det_submatrix_perm_4d]; exact F.edgeBasis_unimod σ0
      rw [Matrix.det_mul, abs_mul, hR_det, hE_det, one_mul]
    have hRE_row0 : ∀ c : Fin 4, (R * E) 0 c = if c = 0 then -1 else 0 := fun c => by
      change intPairing (F.ray (F.coneRays σ.1 (idxA σ))) (F.edgeStep σ0 (p0 c)) = _
      rw [hidxA σ, ← hσa]
      have hpair := F.intPairing_coneRay_edgeStep σ0 ja0 (p0 c)
      rw [hpair]
      fin_cases c <;> simp [p0, hab0, ha0, ha1]
    have hRE_row1 : ∀ c : Fin 4, (R * E) 1 c = if c = 1 then -1 else 0 := fun c => by
      change intPairing (F.ray (F.coneRays σ.1 (idxB σ))) (F.edgeStep σ0 (p0 c)) = _
      rw [hidxB σ, ← hσb]
      have hpair := F.intPairing_coneRay_edgeStep σ0 jb0 (p0 c)
      rw [hpair]
      fin_cases c <;> simp [p0, hab0.symm, hb0, hb1]
    have hdet_eq : (R * E).det = (Matrix.of (fun a b : Fin 2 => rayFn (coneRaysFn σ a) b)).det := by
      let M := R * E
      have hM0 : ∀ c : Fin 4, M 0 c = if c = 0 then -1 else 0 := hRE_row0
      have hM1 : ∀ c : Fin 4, M 1 c = if c = 1 then -1 else 0 := hRE_row1
      rw [Matrix.det_succ_row_zero M, Fin.sum_univ_four]
      have h01' : M 0 1 = 0 := by simpa using hM0 1
      have h02' : M 0 2 = 0 := by simpa using hM0 2
      have h03' : M 0 3 = 0 := by simpa using hM0 3
      have h00' : M 0 0 = -1 := by simpa using hM0 0
      rw [h00', h01', h02', h03']
      simp only [Fin.val_zero, pow_zero, mul_zero, zero_mul, add_zero, one_mul, neg_one_mul]
      rw [Matrix.det_succ_row_zero (M.submatrix Fin.succ (0 : Fin 4).succAbove), Fin.sum_univ_three]
      have h10' : (M.submatrix Fin.succ (0 : Fin 4).succAbove) 0 0 = -1 := by
        simpa [Matrix.submatrix_apply] using hM1 1
      have h11' : (M.submatrix Fin.succ (0 : Fin 4).succAbove) 0 1 = 0 := by
        simpa [Matrix.submatrix_apply] using hM1 2
      have h12' : (M.submatrix Fin.succ (0 : Fin 4).succAbove) 0 2 = 0 := by
        simpa [Matrix.submatrix_apply] using hM1 3
      rw [h10', h11', h12']
      simp only [Fin.val_zero, pow_zero, mul_zero, zero_mul, add_zero, one_mul, neg_one_mul, neg_neg]
      refine congrArg Matrix.det ?_
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [M, R, E, Emat, pσ, p0, SmoothFanD.coneMatrix, rayFn, coneRaysFn, baseIdx,
          Matrix.mul_apply, intPairing]
    rwa [hdet_eq] at hRE_det
  have hray_in_cone : ∀ r : RayIdx2, ∃ σ : ConeIdx2, ∃ k : Fin 2, coneRaysFn σ k = r := fun r => by
    obtain ⟨σ, l, hl⟩ := r.2.2.2
    rcases otherTwo_exhaust (idxA σ) (idxB σ) (hidxAB σ) l with rfl | rfl | ⟨k, hk⟩
    · exact (r.2.1 (hl.symm.trans (hidxA σ))).elim
    · exact (r.2.2.1 (hl.symm.trans (hidxB σ))).elim
    · exact ⟨σ, k, Subtype.ext (by simp [coneRaysFn, idx2, hk, hl])⟩
  let adjFn : ConeIdx2 → Fin 2 → ConeIdx2 := fun σ j =>
    ⟨F.adj σ.1 (idx2 σ j),
      ⟨by obtain ⟨ma, hma⟩ := F.adj_shares σ.1 (idx2 σ j) (idxA σ) (hidx2_neA σ j).symm
          exact ⟨ma, hma.trans (hidxA σ)⟩,
       by obtain ⟨mb, hmb⟩ := F.adj_shares σ.1 (idx2 σ j) (idxB σ) (hidx2_neB σ j).symm
          exact ⟨mb, hmb.trans (hidxB σ)⟩⟩⟩
  { RayIdx := RayIdx2
    ConeIdx := ConeIdx2
    rayFintype := Subtype.fintype _
    coneFintype := Subtype.fintype _
    rayDecEq := inferInstance
    coneDecEq := inferInstance
    coneNonempty := ⟨⟨σ0, ⟨ja0, hσa⟩, ⟨jb0, hσb⟩⟩⟩
    ray := rayFn
    coneRays := coneRaysFn
    cone_unimod := hcone_unimod
    complete := fun w2 => by
      let w_lift : Fin 4 → ℝ :=
        ∑ k : Fin 2, (-w2 k) • toReal (F.ray (F.coneRays σ0 (baseIdx k)))
      let M : ℝ := 1 + ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))|
      have hM_pos : 0 < M := by
        have hsum : 0 ≤ ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [M]; linarith
      let W : Fin 4 → ℝ := M • (toReal (F.ray r_a) + toReal (F.ray r_b)) + w_lift
      obtain ⟨σ, c, hc_nonneg, hW_eq⟩ := F.complete W
      have hσ_both : (∃ ja : Fin 4, F.coneRays σ ja = r_a) ∧ (∃ jb : Fin 4, F.coneRays σ jb = r_b) := by
        by_contra hnot
        have hsum_pos : 1 ≤ D P r_a (P.vertex σ) + D P r_b (P.vertex σ) := by
          have ha_nn : 0 ≤ D P r_a (P.vertex σ) := InP.vert P σ r_a
          have hb_nn : 0 ≤ D P r_b (P.vertex σ) := InP.vert P σ r_b
          by_cases ha : ∃ ja : Fin 4, F.coneRays σ ja = r_a
          · have hnb : ¬ ∃ jb : Fin 4, F.coneRays σ jb = r_b := fun hb => hnot ⟨ha, hb⟩
            push Not at hnb
            have hlt := P.vertex_strict σ r_b hnb
            unfold D at ha_nn hb_nn ⊢; omega
          · push Not at ha
            have hlt := P.vertex_strict σ r_a ha
            unfold D at ha_nn hb_nn ⊢; omega
        have hle0 : pairing W (toReal (P.vertex σ0) - toReal (P.vertex σ)) ≤ 0 := by
          rw [hW_eq, pairing_sum_left]
          refine Finset.sum_nonpos fun j _ => ?_
          rw [pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ j]
          have hle : (intPairing (F.ray (F.coneRays σ j)) (P.vertex σ0) : ℝ)
              ≤ (P.h (F.coneRays σ j) : ℝ) := by exact_mod_cast P.vertex_le σ0 (F.coneRays σ j)
          exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg j) (by linarith)
        have hgt0 : 0 < pairing W (toReal (P.vertex σ0) - toReal (P.vertex σ)) := by
          dsimp only [W]
          rw [pairing_add_left, pairing_smul_left, pairing_add_left, pairing_sub_right,
              pairing_sub_right, pairing_toReal, pairing_toReal, pairing_toReal, pairing_toReal,
              ← hσa, P.vertex_tight σ0 ja0, hσa, ← hσb, P.vertex_tight σ0 jb0, hσb]
          have hsum_r : (1 : ℝ) ≤ ((P.h r_a : ℝ) - (intPairing (F.ray r_a) (P.vertex σ) : ℝ)) +
              ((P.h r_b : ℝ) - (intPairing (F.ray r_b) (P.vertex σ) : ℝ)) := by
            have : (1 : ℝ) ≤ ((D P r_a (P.vertex σ) + D P r_b (P.vertex σ) : ℤ) : ℝ) := by
              exact_mod_cast hsum_pos
            simpa [D] using this
          have habs_le : |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex σ))| ≤ M - 1 := by
            have hle_sum := Finset.single_le_sum
              (f := fun ρ : F.ConeIdx => |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
            dsimp [M]; linarith
          have hneg_le := neg_abs_le (pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex σ)))
          nlinarith
        linarith
      let σ2 : ConeIdx2 := ⟨σ, hσ_both⟩
      refine ⟨σ2, fun k => c (idx2 σ2 k), fun k => hc_nonneg (idx2 σ2 k), ?_⟩
      have hpair_W : ∀ m : Fin 2, pairing W (toReal (F.edgeStep σ0 (baseIdx m))) = w2 m := by
        intro m
        dsimp only [W, w_lift]
        rw [pairing_add_left, pairing_smul_left, pairing_add_left, pairing_toReal, pairing_toReal,
            pairing_sum_left]
        have ha_pair : intPairing (F.ray r_a) (F.edgeStep σ0 (baseIdx m)) = 0 := by
          rw [← hσa]; simpa [(hbase_neA m).symm] using F.intPairing_coneRay_edgeStep σ0 ja0 (baseIdx m)
        have hb_pair : intPairing (F.ray r_b) (F.edgeStep σ0 (baseIdx m)) = 0 := by
          rw [← hσb]; simpa [(hbase_neB m).symm] using F.intPairing_coneRay_edgeStep σ0 jb0 (baseIdx m)
        rw [ha_pair, hb_pair, Int.cast_zero, add_zero, mul_zero, zero_add]
        have hterm : ∀ k : Fin 2,
            pairing ((-w2 k) • toReal (F.ray (F.coneRays σ0 (baseIdx k))))
              (toReal (F.edgeStep σ0 (baseIdx m))) = if k = m then w2 m else 0 := fun k => by
          rw [pairing_smul_left, pairing_toReal, F.intPairing_coneRay_edgeStep]
          by_cases hkm : k = m
          · subst hkm; simp
          · have hne : baseIdx k ≠ baseIdx m := fun e => hkm (hbase_inj e)
            simp [hkm, hne]
        rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
      ext m
      rw [← hpair_W m, hW_eq, pairing_sum_left, sum_univ_otherTwo (idxA σ2) (idxB σ2) (hidxAB σ2)]
      have hA0 : pairing (c (idxA σ2) • toReal (F.ray (F.coneRays σ (idxA σ2))))
          (toReal (F.edgeStep σ0 (baseIdx m))) = 0 := by
        rw [pairing_smul_left, pairing_toReal, hidxA σ2, ← hσa]
        have h0 := F.intPairing_coneRay_edgeStep σ0 ja0 (baseIdx m)
        simp [(hbase_neA m).symm] at h0; simp [h0]
      have hB0 : pairing (c (idxB σ2) • toReal (F.ray (F.coneRays σ (idxB σ2))))
          (toReal (F.edgeStep σ0 (baseIdx m))) = 0 := by
        rw [pairing_smul_left, pairing_toReal, hidxB σ2, ← hσb]
        have h0 := F.intPairing_coneRay_edgeStep σ0 jb0 (baseIdx m)
        simp [(hbase_neB m).symm] at h0; simp [h0]
      rw [hA0, hB0, zero_add, zero_add]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal, pairing_smul_left,
        pairing_toReal, rayFn, coneRaysFn, idx2, σ2]
    ray_in_cone := hray_in_cone
    adj := adjFn
    adj_shares := fun σ j l hlj => by
      have hij : idx2 σ l ≠ idx2 σ j := fun heq => hlj (hidx2_inj σ heq)
      obtain ⟨m4, hm4⟩ := F.adj_shares σ.1 (idx2 σ j) (idx2 σ l) hij
      rcases otherTwo_exhaust (idxA (adjFn σ j)) (idxB (adjFn σ j)) (hidxAB (adjFn σ j)) m4 with
        rfl | rfl | ⟨m2, hm2⟩
      · exfalso
        exact hidx2_neA σ l (F.coneRays_injective σ.1 (hm4.symm.trans ((hidxA (adjFn σ j)).trans (hidxA σ).symm)))
      · exfalso
        exact hidx2_neB σ l (F.coneRays_injective σ.1 (hm4.symm.trans ((hidxB (adjFn σ j)).trans (hidxB σ).symm)))
      · exact ⟨m2, Subtype.ext (by simp only [coneRaysFn, idx2, hm2]; exact hm4)⟩
    adj_not_mem := fun σ j m hm =>
      F.adj_not_mem σ.1 (idx2 σ j) (idx2 (adjFn σ j) m) (congrArg Subtype.val hm)
    adj_opp_pairing := fun σ j => by
      obtain ⟨opp4, hopp_ne, hopp_pair⟩ := F.adj_opp_pairing σ.1 (idx2 σ j)
      have hopp2_ex : ∃ opp2 : Fin 2, idx2 (adjFn σ j) opp2 = opp4 := by
        rcases otherTwo_exhaust (idxA (adjFn σ j)) (idxB (adjFn σ j)) (hidxAB (adjFn σ j)) opp4 with
          h | h | ⟨opp2, hopp2⟩
        · exfalso
          exact hopp_ne (idxA σ)
            ((hidxA σ).trans ((hidxA (adjFn σ j)).symm.trans (congrArg _ h.symm)))
        · exfalso
          exact hopp_ne (idxB σ)
            ((hidxB σ).trans ((hidxB (adjFn σ j)).symm.trans (congrArg _ h.symm)))
        · exact ⟨opp2, hopp2⟩
      obtain ⟨opp2, hopp2⟩ := hopp2_ex
      refine ⟨opp2, fun l hl =>
        hopp_ne (idx2 σ l) ((congrArg Subtype.val hl).trans (congrArg _ hopp2)), ?_⟩
      let v4 : Fin 4 → ℤ := F.edgeStep σ.1 (idx2 σ j)
      let v2 : Fin 2 → ℤ := fun m => -intPairing (F.ray (F.coneRays σ0 (baseIdx m))) v4
      have hv4_eq : v4 = ∑ m : Fin 2, v2 m • F.edgeStep σ0 (baseIdx m) := by
        have hexp := F.expand_in_edgeBasis σ0 v4
        rw [sum_fin4_four hab0.symm ha0.symm ha1.symm hb0 hb1 h01] at hexp
        have hca : -intPairing (F.ray (F.coneRays σ0 ja0)) v4 = 0 := by
          rw [hσa, ← hidxA σ]; dsimp only [v4]
          simpa [(hidx2_neA σ j).symm] using F.intPairing_coneRay_edgeStep σ.1 (idxA σ) (idx2 σ j)
        have hcb : -intPairing (F.ray (F.coneRays σ0 jb0)) v4 = 0 := by
          rw [hσb, ← hidxB σ]; dsimp only [v4]
          simpa [(hidx2_neB σ j).symm] using F.intPairing_coneRay_edgeStep σ.1 (idxB σ) (idx2 σ j)
        rw [hca, hcb, zero_smul, zero_smul, zero_add, zero_add] at hexp
        rw [Fin.sum_univ_two]; exact hexp
      have hrow : ∀ a : Fin 2,
          ∑ b : Fin 2, (Matrix.of (fun r c => rayFn (coneRaysFn σ r) c)) a b * v2 b
            = if a = j then -1 else 0 := by
        intro a
        have hpair : intPairing (F.ray (F.coneRays σ.1 (idx2 σ a))) v4
            = ∑ b : Fin 2, rayFn (coneRaysFn σ a) b * v2 b := by
          conv_lhs => rw [hv4_eq]
          rw [intPairing_sum_right]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [intPairing_smul_right, mul_comm]
        have hdelta : intPairing (F.ray (F.coneRays σ.1 (idx2 σ a))) v4 = if a = j then -1 else 0 := by
          dsimp only [v4]
          rw [F.intPairing_coneRay_edgeStep]
          by_cases haj : a = j
          · subst haj; simp
          · have hne : idx2 σ a ≠ idx2 σ j := fun e => haj (hidx2_inj σ e)
            simp [haj, hne]
        simpa [Matrix.of_apply] using hpair.symm.trans hdelta
      have hv2_eq := vec_eq_neg_unimodInv2_col
        (Matrix.of (fun a b => rayFn (coneRaysFn σ a) b)) (hcone_unimod σ) j v2 hrow
      rw [← hv2_eq]
      have hpair_opp : intPairing (rayFn (coneRaysFn (adjFn σ j) opp2)) v2
          = intPairing (F.ray (F.coneRays (F.adj σ.1 (idx2 σ j)) opp4)) v4 := by
        conv_rhs => rw [hv4_eq]
        rw [intPairing_sum_right]
        conv_lhs => unfold intPairing
        dsimp only [rayFn, coneRaysFn, adjFn]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hopp2, intPairing_smul_right, mul_comm]
      rw [hpair_opp]
      exact hopp_pair }

/-- Smooth 2D polygon on `faceFan2` obtained by restricting a smooth 4D polytope `L` to the
    2-face `{r_a = 0, r_b = 0}` in the incident coordinates `(D L (coneRays σ0 j0), D L (coneRays σ0 j1))`. -/
def facePolygon2 {F : SmoothFanD 4} {P : SmoothPolytopeD F}
    {r_a r_b : F.RayIdx} {hrab : r_a ≠ r_b}
    {σ0 : F.ConeIdx} {ja0 jb0 j0 j1 : Fin 4}
    {hab0 : ja0 ≠ jb0} {ha0 : ja0 ≠ j0} {ha1 : ja0 ≠ j1}
    {hb0 : jb0 ≠ j0} {hb1 : jb0 ≠ j1} {h01 : j0 ≠ j1}
    {hσa : F.coneRays σ0 ja0 = r_a} {hσb : F.coneRays σ0 jb0 = r_b}
    (L : SmoothPolytopeD F) :
    CommonFan.SmoothPolygon2D (faceFan2 P r_a r_b hrab σ0 ja0 jb0 j0 j1 hab0 ha0 ha1 hb0 hb1 h01 hσa hσb) where
  h r := D L r.1 (L.vertex σ0)
  vertex σ := ![D L (F.coneRays σ0 j0) (L.vertex σ.1), D L (F.coneRays σ0 j1) (L.vertex σ.1)]
  vertex_le σ r := by
    rcases σ with ⟨σ4, ⟨ja, hja⟩, ⟨jb, hjb⟩⟩
    have hexp := D_expand_at_cone L σ0 r.1 (L.vertex σ4)
    rw [sum_fin4_four hab0.symm ha0.symm ha1.symm hb0 hb1 h01] at hexp
    have ha0_v : D L (F.coneRays σ0 ja0) (L.vertex σ4) = 0 := by
      rw [hσa, ← hja]; exact D_tight L σ4 ja
    have hb0_v : D L (F.coneRays σ0 jb0) (L.vertex σ4) = 0 := by
      rw [hσb, ← hjb]; exact D_tight L σ4 jb
    rw [ha0_v, hb0_v] at hexp
    have hnn := InP.vert L σ4 r.1
    change ∑ k : Fin 2, E F r.1 (F.edgeStep σ0 ((![j0, j1]) k)) *
      (![D L (F.coneRays σ0 j0) (L.vertex σ4), D L (F.coneRays σ0 j1) (L.vertex σ4)] k) ≤
      D L r.1 (L.vertex σ0)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  vertex_tight σ k := by
    rcases σ with ⟨σ4, hσa4, hσb4⟩
    have ⟨ja, hja⟩ := hσa4
    have ⟨jb, hjb⟩ := hσb4
    set m : Fin 4 := otherTwo (Classical.choose hσa4) (Classical.choose hσb4)
      (fun h => hrab ((Classical.choose_spec hσa4).symm.trans (h ▸ Classical.choose_spec hσb4))) k
    have hexp := D_expand_at_cone L σ0 (F.coneRays σ4 m) (L.vertex σ4)
    rw [D_tight, sum_fin4_four hab0.symm ha0.symm ha1.symm hb0 hb1 h01] at hexp
    have ha0_v : D L (F.coneRays σ0 ja0) (L.vertex σ4) = 0 := by
      rw [hσa, ← hja]; exact D_tight L σ4 ja
    have hb0_v : D L (F.coneRays σ0 jb0) (L.vertex σ4) = 0 := by
      rw [hσb, ← hjb]; exact D_tight L σ4 jb
    rw [ha0_v, hb0_v] at hexp
    change ∑ u : Fin 2, E F (F.coneRays σ4 m) (F.edgeStep σ0 ((![j0, j1]) u)) *
      (![D L (F.coneRays σ0 j0) (L.vertex σ4), D L (F.coneRays σ0 j1) (L.vertex σ4)] u) =
      D L (F.coneRays σ4 m) (L.vertex σ0)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  vertex_strict σ r hr := by
    rcases σ with ⟨σ4, hσa4, hσb4⟩
    have ⟨ja, hja⟩ := hσa4
    have ⟨jb, hjb⟩ := hσb4
    have hexp := D_expand_at_cone L σ0 r.1 (L.vertex σ4)
    rw [sum_fin4_four hab0.symm ha0.symm ha1.symm hb0 hb1 h01] at hexp
    have ha0_v : D L (F.coneRays σ0 ja0) (L.vertex σ4) = 0 := by
      rw [hσa, ← hja]; exact D_tight L σ4 ja
    have hb0_v : D L (F.coneRays σ0 jb0) (L.vertex σ4) = 0 := by
      rw [hσb, ← hjb]; exact D_tight L σ4 jb
    rw [ha0_v, hb0_v] at hexp
    have hnot : ∀ l : Fin 4, F.coneRays σ4 l ≠ r.1 := fun l hl => by
      have hab_ne : Classical.choose hσa4 ≠ Classical.choose hσb4 :=
        fun h => hrab ((Classical.choose_spec hσa4).symm.trans (h ▸ Classical.choose_spec hσb4))
      rcases otherTwo_exhaust (Classical.choose hσa4) (Classical.choose hσb4) hab_ne l with
        rfl | rfl | ⟨k, hk⟩
      · exact r.2.1 (hl.symm.trans (Classical.choose_spec hσa4))
      · exact r.2.2.1 (hl.symm.trans (Classical.choose_spec hσb4))
      · exact hr k (Subtype.ext (by change F.coneRays σ4 (otherTwo _ _ _ k) = r.1; rw [hk, hl]))
    have hpos : 0 < D L r.1 (L.vertex σ4) := by
      have hlt := L.vertex_strict σ4 r.1 hnot; unfold D; omega
    change ∑ u : Fin 2, E F r.1 (F.edgeStep σ0 ((![j0, j1]) u)) *
      (![D L (F.coneRays σ0 j0) (L.vertex σ4), D L (F.coneRays σ0 j1) (L.vertex σ4)] u) <
      D L r.1 (L.vertex σ0)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- **Section 7.2 ("An exceptional tetrahedron"):**
    In the all-one active-triple case (`b = 1`, `C = {j, h, k}` stops at `1` on `P`, `α = (1, 1, 1)`
    at `i`, and `R = S.termRay i = 0` is a terminal marked tetrahedron `S'` with `1 ≤ S'.b`),
    if some witnessing side `L_w ∈ {P, Q}` satisfies `S'.a L_w = 1` and `S.a L_w + E_{L_w} = 3`,
    then `Split P Q z` holds directly via `CommonFan.oda_2d_smooth` on the 2-face `F_j = {y_h = y_k = 0}`! -/
theorem exceptional_tetrahedron_split {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z)
    (S : SimplexFacet F) (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP : S.axisLen P j = 1)
    (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi : 1 ≤ S.β j i)
    (hαj : S.β i j = 1) (hαh : S.β i h = 1) (hαk : S.β i k = 1)
    (S' : SimplexFacet F) (uRay : F.RayIdx)
    (hS'x : S'.xRay = S.termRay i)
    (hS'y : S'.yRay = ![uRay, S.yRay j, S.yRay h, S.yRay k])
    (hS'b : 1 ≤ S'.b)
    (L_w : SmoothPolytopeD F) (hLw_a : S'.a L_w = 1)
    (hLw_sum3 : S.a L_w + S.axisLen L_w i = 3) :
    Split P Q z := by
  have hb : 1 ≤ S.b := by omega
  -- Step 1: On `L_w`, `R = S.termRay i` satisfies `DR L_w R pt = 3 - DR L_w (S.yRay i) pt`.
  have hR_real : ∀ pt : Fin 4 → ℝ, DR L_w (S.termRay i) pt = 3 - DR L_w (S.yRay i) pt := by
    intro pt
    have h1 := S.DR_termRay_eq L_w i pt
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, S.β_self, hαj, hαh, hαk] at h1
    have h2 := S.mass_sum_real L_w pt
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at h2
    have h3 : (S.a L_w : ℝ) + (S.axisLen L_w i : ℝ) = 3 := by exact_mod_cast hLw_sum3
    push_cast at h1 h2
    linarith
  have hR_int : ∀ p : Fin 4 → ℤ, D L_w (S.termRay i) p = 3 - D L_w (S.yRay i) p := fun p => by
    have h := hR_real (toReal p); simp only [DR_toReal] at h
    have : ((D L_w (S.termRay i) p : ℤ) : ℝ) = ((3 - D L_w (S.yRay i) p : ℤ) : ℝ) := by
      push_cast; exact h
    exact_mod_cast this
  -- Step 2: Every vertex `v = L_w.vertex σ` has pure-in-`C` lifts for each `r ∈ {j, h, k}`.
  have hpure_vert : ∀ (σ : F.ConeIdx) (r : Fin 4), (r = j ∨ r = h ∨ r = k) →
      ∃ pt ∈ L_w.toSet,
        DR L_w S.xRay pt = (D L_w S.xRay (L_w.vertex σ) : ℝ) ∧
        DR L_w (S.yRay i) pt = (D L_w (S.yRay i) (L_w.vertex σ) : ℝ) ∧
        DR L_w (S.yRay r) pt = ((D L_w (S.yRay j) (L_w.vertex σ) +
          D L_w (S.yRay h) (L_w.vertex σ) + D L_w (S.yRay k) (L_w.vertex σ) : ℤ) : ℝ) ∧
        (∀ s : Fin 4, s ≠ i → s ≠ r → DR L_w (S.yRay s) pt = 0) := by
    intro σ r hr_in
    set v := L_w.vertex σ
    set xv := D L_w S.xRay v
    set uv := D L_w (S.yRay i) v
    set Yv := D L_w (S.yRay j) v + D L_w (S.yRay h) v + D L_w (S.yRay k) v
    have hxv0 : 0 ≤ xv := InP.vert L_w σ S.xRay
    have huv0 : 0 ≤ uv := InP.vert L_w σ (S.yRay i)
    have hRv0 : 0 ≤ 3 - uv := by rw [← hR_int v]; exact InP.vert L_w σ (S.termRay i)
    have hYv0 : 0 ≤ Yv := by
      have := InP.vert L_w σ (S.yRay j); have := InP.vert L_w σ (S.yRay h); have := InP.vert L_w σ (S.yRay k)
      dsimp only [Yv, v]; omega
    have hmass_v : uv + Yv = S.a L_w + xv := by
      have hm := S.mass_sum L_w v
      rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at hm
      dsimp only [uv, Yv, xv]; linarith
    have hri : r ≠ i := by rcases hr_in with rfl | rfl | rfl; exact hij.symm; exact hih.symm; exact hik.symm
    have hucases : uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 := by omega
    rcases hucases with hu0 | hu1 | hu2 | hu3
    · -- `uv = 0`: `full_simplex_on_group_zero`
      have hxle : xv ≤ S.axisLen L_w j := by
        have hW := InP.vert L_w σ (S.termRay j)
        rw [S.D_termRay_eq, sum_fin4_four hij hjh.symm hjk.symm hih hik hhk, S.β_self, hβh, hβk] at hW
        have : D L_w (S.yRay i) (L_w.vertex σ) = 0 := hu0
        dsimp only [xv, v]; rw [this] at hW; omega
      let Y : Fin 4 → ℝ := fun s => if s = r then (Yv : ℝ) else 0
      obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_zero S P L_w hb j hDP (t := (xv : ℝ))
        (by exact_mod_cast hxv0) (by exact_mod_cast hxle) Y
        (fun s => by dsimp only [Y]; split_ifs; exact_mod_cast hYv0; rfl)
        (fun s hs => by
          have hsr : s ≠ r := by
            intro e; subst e
            rcases hr_in with hr' | hr' | hr'
            · rw [hr'] at hs; exact hs (S.β_self j)
            · rw [hr'] at hs; exact hs hβh
            · rw [hr'] at hs; exact hs hβk
          simp [Y, hsr])
        (by rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1]
            have hsum_r : (Yv : ℝ) = (S.a L_w : ℝ) + (xv : ℝ) := by
              exact_mod_cast (by omega : Yv = S.a L_w + xv)
            dsimp only [Y]
            rcases hr_in with hr' | hr' | hr'
            · rw [hr']; simp [hij, hjh.symm, hjk.symm]; linarith
            · rw [hr']; simp [hih, hjh, hhk.symm]; linarith
            · rw [hr']; simp [hik, hjk, hhk]; linarith)
      refine ⟨pt, hptL, hptx, ?_, ?_, fun s hsi hsr => by rw [hpty s]; simp [Y, hsr]⟩
      · rw [hpty i, hu0]; simp [Y, hri.symm]
      · rw [hpty r]; simp [Y]
    · -- `uv = 1`: `full_simplex_on_group_one`
      have hxle : xv ≤ S.axisLen L_w j + S.β j i := by
        have hW := InP.vert L_w σ (S.termRay j)
        rw [S.D_termRay_eq, sum_fin4_four hij hjh.symm hjk.symm hih hik hhk, S.β_self, hβh, hβk] at hW
        have : D L_w (S.yRay i) (L_w.vertex σ) = 1 := hu1
        dsimp only [xv, v]; rw [this] at hW; omega
      let Y : Fin 4 → ℝ := fun s => if s = i then 1 else if s = r then (Yv : ℝ) else 0
      obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S P L_w hb j i hDP hβi (t := (xv : ℝ))
        (by exact_mod_cast hxv0)
        (by have : (xv : ℝ) ≤ ((S.axisLen L_w j + S.β j i : ℤ) : ℝ) := by exact_mod_cast hxle
            simpa using this)
        Y (fun s => by dsimp only [Y]; split_ifs; norm_num; exact_mod_cast hYv0; rfl)
        (by simp [Y])
        (fun s hs hsi => by
          have hsr : s ≠ r := by
            intro e; subst e
            rcases hr_in with hr' | hr' | hr'
            · rw [hr'] at hs; exact hs (S.β_self j)
            · rw [hr'] at hs; exact hs hβh
            · rw [hr'] at hs; exact hs hβk
          simp [Y, hsi, hsr])
        (by rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1]
            have hsum_r : (1 : ℝ) + (Yv : ℝ) = (S.a L_w : ℝ) + (xv : ℝ) := by
              exact_mod_cast (by omega : 1 + Yv = S.a L_w + xv)
            dsimp only [Y]
            rcases hr_in with hr' | hr' | hr'
            · rw [hr']; simp [hij.symm, hih.symm, hik.symm, hjh.symm, hjk.symm]; linarith
            · rw [hr']; simp [hij.symm, hih.symm, hik.symm, hjh, hhk.symm]; linarith
            · rw [hr']; simp [hij.symm, hih.symm, hik.symm, hjk, hhk]; linarith)
      refine ⟨pt, hptL, hptx, ?_, ?_, fun s hsi hsr => by rw [hpty s]; simp [Y, hsi, hsr]⟩
      · rw [hpty i, hu1]; simp [Y]
      · rw [hpty r]; simp [Y, hri]
    · -- `uv = 2` (`R = 1`): `S'.mem_full_layer L_w` at `t = 1`!
      have hYv_le : Yv ≤ 1 + S'.b := by
        have hm' := S'.mass_sum L_w v
        have hu2' : D L_w (S.yRay i) v = 2 := hu2
        rw [Fin.sum_univ_four, hS'y, hS'x, hLw_a, hR_int v, hu2'] at hm'
        change D L_w uRay v + D L_w (S.yRay j) v + D L_w (S.yRay h) v + D L_w (S.yRay k) v =
          1 + S'.b * (3 - 2) at hm'
        have hu_nn : 0 ≤ D L_w uRay v := InP.vert L_w σ uRay
        dsimp only [Yv]; omega
      let idx_r : Fin 4 := if r = j then 1 else if r = h then 2 else 3
      have hidx_r0 : idx_r ≠ 0 := by dsimp only [idx_r]; split_ifs <;> decide
      have hY_r_ray : S'.yRay idx_r = S.yRay r := by
        rw [hS'y]; dsimp only [idx_r]
        rcases hr_in with rfl | rfl | rfl
        · simp
        · simp [hjh.symm]
        · simp [hjk.symm, hhk.symm]
      let Y' : Fin 4 → ℝ := fun a =>
        if a = 0 then ((1 + S'.b - Yv : ℤ) : ℝ) else if a = idx_r then (Yv : ℝ) else 0
      obtain ⟨pt, hptL, hptR, hpty'⟩ := S'.mem_full_layer L_w zero_le_one
        (fun a => by exact_mod_cast S'.axisLen_pos L_w a)
        (by rw [hLw_a]; have h1 : (1 : ℝ) ≤ (S'.b : ℝ) := by exact_mod_cast hS'b
            push_cast; linarith)
        Y'
        (fun a => by dsimp only [Y']; split_ifs
                     · exact_mod_cast (by omega : (0 : ℤ) ≤ 1 + S'.b - Yv)
                     · exact_mod_cast hYv0
                     · rfl)
        (by rw [Fin.sum_univ_four, hLw_a]
            dsimp only [Y', idx_r]
            rcases hr_in with rfl | rfl | rfl <;>
              simp [hjh.symm, hjk.symm, hhk.symm])
      have hpt_u : DR L_w (S.yRay i) pt = 2 := by
        have h := hR_real pt; rw [hS'x] at hptR; linarith
      have hpt_other : ∀ s : Fin 4, s ≠ i → s ≠ r → DR L_w (S.yRay s) pt = 0 := by
        intro s hsi hsr
        rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk s with rfl | rfl | rfl | rfl
        · exact (hsi rfl).elim
        · have hne : (1 : Fin 4) ≠ idx_r := by
            dsimp only [idx_r]; rcases hr_in with rfl | rfl | rfl
            · exact (hsr rfl).elim
            · simp [hjh.symm]
            · simp [hjk.symm, hhk.symm]
          have h1 := hpty' 1; rw [hS'y] at h1; simpa [Y', hne] using h1
        · have hne : (2 : Fin 4) ≠ idx_r := by
            dsimp only [idx_r]; rcases hr_in with rfl | rfl | rfl
            · simp
            · exact (hsr rfl).elim
            · simp [hjk.symm, hhk.symm]
          have h2 := hpty' 2; rw [hS'y] at h2; simpa [Y', hne] using h2
        · have hne : (3 : Fin 4) ≠ idx_r := by
            dsimp only [idx_r]; rcases hr_in with rfl | rfl | rfl
            · simp
            · simp [hjh.symm]
            · exact (hsr rfl).elim
          have h3 := hpty' 3; rw [hS'y] at h3; simpa [Y', hne] using h3
      have hpt_r : DR L_w (S.yRay r) pt = (Yv : ℝ) := by
        have h := hpty' idx_r; rw [hY_r_ray] at h; simpa [Y', hidx_r0] using h
      have hpt_x : DR L_w S.xRay pt = (xv : ℝ) := by
        have hm := S.mass_sum_real L_w pt
        rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at hm
        have hsum_C : DR L_w (S.yRay j) pt + DR L_w (S.yRay h) pt + DR L_w (S.yRay k) pt = (Yv : ℝ) := by
          rcases hr_in with rfl | rfl | rfl
          · rw [hpt_r, hpt_other h hih.symm hjh.symm, hpt_other k hik.symm hjk.symm]; ring
          · rw [hpt_other j hij.symm hjh, hpt_r, hpt_other k hik.symm hhk.symm]; ring
          · rw [hpt_other j hij.symm hjk, hpt_other h hih.symm hhk, hpt_r]; ring
        have hmv_r : (2 : ℝ) + (Yv : ℝ) = (S.a L_w : ℝ) + (xv : ℝ) := by
          exact_mod_cast (by omega : 2 + Yv = S.a L_w + xv)
        push_cast at hm; linarith
      exact ⟨pt, hptL, hpt_x, by rw [hpt_u, hu2]; norm_num, hpt_r, hpt_other⟩
    · -- `uv = 3` (`R = 0`): `S'.mem_full_layer L_w` at `t = 0`!
      have hYv_le : Yv ≤ 1 := by
        have hm' := S'.mass_sum L_w v
        have hu3' : D L_w (S.yRay i) v = 3 := hu3
        rw [Fin.sum_univ_four, hS'y, hS'x, hLw_a, hR_int v, hu3'] at hm'
        change D L_w uRay v + D L_w (S.yRay j) v + D L_w (S.yRay h) v + D L_w (S.yRay k) v =
          1 + S'.b * (3 - 3) at hm'
        have hu_nn : 0 ≤ D L_w uRay v := InP.vert L_w σ uRay
        dsimp only [Yv]; omega
      let idx_r : Fin 4 := if r = j then 1 else if r = h then 2 else 3
      have hidx_r0 : idx_r ≠ 0 := by dsimp only [idx_r]; split_ifs <;> decide
      have hY_r_ray : S'.yRay idx_r = S.yRay r := by
        rw [hS'y]; dsimp only [idx_r]
        rcases hr_in with rfl | rfl | rfl
        · simp
        · simp [hjh.symm]
        · simp [hjk.symm, hhk.symm]
      let Y' : Fin 4 → ℝ := fun a =>
        if a = 0 then ((1 - Yv : ℤ) : ℝ) else if a = idx_r then (Yv : ℝ) else 0
      obtain ⟨pt, hptL, hptR, hpty'⟩ := S'.mem_full_layer L_w le_rfl
        (fun a => by have := S'.axisLen_pos L_w a; exact_mod_cast (by omega : (0 : ℤ) ≤ _))
        (by rw [hLw_a]; norm_num)
        Y'
        (fun a => by dsimp only [Y']; split_ifs
                     · exact_mod_cast (by omega : (0 : ℤ) ≤ 1 - Yv)
                     · exact_mod_cast hYv0
                     · rfl)
        (by rw [Fin.sum_univ_four, hLw_a]
            dsimp only [Y', idx_r]
            rcases hr_in with rfl | rfl | rfl <;>
              simp [hjh.symm, hjk.symm, hhk.symm])
      have hpt_u : DR L_w (S.yRay i) pt = 3 := by
        have h := hR_real pt; rw [hS'x] at hptR; linarith
      have hpt_other : ∀ s : Fin 4, s ≠ i → s ≠ r → DR L_w (S.yRay s) pt = 0 := by
        intro s hsi hsr
        rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk s with rfl | rfl | rfl | rfl
        · exact (hsi rfl).elim
        · have hne : (1 : Fin 4) ≠ idx_r := by
            dsimp only [idx_r]; rcases hr_in with rfl | rfl | rfl
            · exact (hsr rfl).elim
            · simp [hjh.symm]
            · simp [hjk.symm, hhk.symm]
          have h1 := hpty' 1; rw [hS'y] at h1; simpa [Y', hne] using h1
        · have hne : (2 : Fin 4) ≠ idx_r := by
            dsimp only [idx_r]; rcases hr_in with rfl | rfl | rfl
            · simp
            · exact (hsr rfl).elim
            · simp [hjk.symm, hhk.symm]
          have h2 := hpty' 2; rw [hS'y] at h2; simpa [Y', hne] using h2
        · have hne : (3 : Fin 4) ≠ idx_r := by
            dsimp only [idx_r]; rcases hr_in with rfl | rfl | rfl
            · simp
            · simp [hjh.symm]
            · exact (hsr rfl).elim
          have h3 := hpty' 3; rw [hS'y] at h3; simpa [Y', hne] using h3
      have hpt_r : DR L_w (S.yRay r) pt = (Yv : ℝ) := by
        have h := hpty' idx_r; rw [hY_r_ray] at h; simpa [Y', hidx_r0] using h
      have hpt_x : DR L_w S.xRay pt = (xv : ℝ) := by
        have hm := S.mass_sum_real L_w pt
        rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at hm
        have hsum_C : DR L_w (S.yRay j) pt + DR L_w (S.yRay h) pt + DR L_w (S.yRay k) pt = (Yv : ℝ) := by
          rcases hr_in with rfl | rfl | rfl
          · rw [hpt_r, hpt_other h hih.symm hjh.symm, hpt_other k hik.symm hjk.symm]; ring
          · rw [hpt_other j hij.symm hjh, hpt_r, hpt_other k hik.symm hhk.symm]; ring
          · rw [hpt_other j hij.symm hjk, hpt_other h hih.symm hhk, hpt_r]; ring
        have hmv_r : (3 : ℝ) + (Yv : ℝ) = (S.a L_w : ℝ) + (xv : ℝ) := by
          exact_mod_cast (by omega : 3 + Yv = S.a L_w + xv)
        push_cast at hm; linarith
      exact ⟨pt, hptL, hpt_x, by rw [hpt_u, hu3]; norm_num, hpt_r, hpt_other⟩
  -- Step 3: Extend pure lifts to ALL `pt ∈ L_w.toSet` by convexity!
  have hpure_all : ∀ pt ∈ L_w.toSet, ∀ r : Fin 4, (r = j ∨ r = h ∨ r = k) →
      ∃ pt_r ∈ L_w.toSet,
        DR L_w S.xRay pt_r = DR L_w S.xRay pt ∧
        DR L_w (S.yRay i) pt_r = DR L_w (S.yRay i) pt ∧
        DR L_w (S.yRay r) pt_r = DR L_w (S.yRay j) pt + DR L_w (S.yRay h) pt + DR L_w (S.yRay k) pt ∧
        (∀ s : Fin 4, s ≠ i → s ≠ r → DR L_w (S.yRay s) pt_r = 0) := by
    intro pt hptL r hr_in
    obtain ⟨w, hw0, hw1, hpt_eq⟩ :=
      mem_convexHull_range_iff_exists_weights (fun σ : F.ConeIdx => toReal (L_w.vertex σ))
        (L_w.toSet_eq_convexHull_vertices ▸ hptL)
    have hall : ∀ σ : F.ConeIdx, ∃ p ∈ L_w.toSet,
        DR L_w S.xRay p = (D L_w S.xRay (L_w.vertex σ) : ℝ) ∧
        DR L_w (S.yRay i) p = (D L_w (S.yRay i) (L_w.vertex σ) : ℝ) ∧
        DR L_w (S.yRay r) p = ((D L_w (S.yRay j) (L_w.vertex σ) +
          D L_w (S.yRay h) (L_w.vertex σ) + D L_w (S.yRay k) (L_w.vertex σ) : ℤ) : ℝ) ∧
        (∀ s : Fin 4, s ≠ i → s ≠ r → DR L_w (S.yRay s) p = 0) :=
      fun σ => hpure_vert σ r hr_in
    choose pv hpvL hpvx hpvi hpvr hpvs using hall
    let pt_r : Fin 4 → ℝ := ∑ σ : F.ConeIdx, w σ • pv σ
    refine ⟨pt_r, L_w.convex_toSet.sum_mem (fun σ _ => hw0 σ) hw1 (fun σ _ => hpvL σ), ?_, ?_, ?_, ?_⟩
    · dsimp only [pt_r]; rw [DR_sum_convex Finset.univ L_w S.xRay w hw1, ← hpt_eq,
        DR_sum_convex Finset.univ L_w S.xRay w hw1]
      exact Finset.sum_congr rfl fun σ _ => by rw [hpvx σ, DR_toReal]
    · dsimp only [pt_r]; rw [DR_sum_convex Finset.univ L_w (S.yRay i) w hw1, ← hpt_eq,
        DR_sum_convex Finset.univ L_w (S.yRay i) w hw1]
      exact Finset.sum_congr rfl fun σ _ => by rw [hpvi σ, DR_toReal]
    · dsimp only [pt_r]; rw [DR_sum_convex Finset.univ L_w (S.yRay r) w hw1, ← hpt_eq,
        DR_sum_convex Finset.univ L_w (S.yRay j) w hw1,
        DR_sum_convex Finset.univ L_w (S.yRay h) w hw1,
        DR_sum_convex Finset.univ L_w (S.yRay k) w hw1,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hpvr σ, DR_toReal, DR_toReal, DR_toReal]; push_cast; ring
    · intro s hsi hsr
      dsimp only [pt_r]; rw [DR_sum_convex Finset.univ L_w (S.yRay s) w hw1]
      exact Finset.sum_eq_zero fun σ _ => by rw [hpvs σ s hsi hsr, mul_zero]
  -- Step 4: Every ray `g ∉ {y_j, y_h, y_k}` satisfies `E g e_h = 0`, `E g e_k = 0`, AND lies in
  -- some cone containing both `y_h` and `y_k`!
  let σ0 := S.baseCone j
  let ja0 := S.basePerm j h
  let jb0 := S.basePerm j k
  let j0 := S.xIdx j
  let j1 := S.basePerm j i
  have hab0 : ja0 ≠ jb0 := fun e => hhk ((S.basePerm j).injective e)
  have ha0 : ja0 ≠ j0 := fun e => hjh.symm ((S.basePerm j).injective e)
  have ha1 : ja0 ≠ j1 := fun e => hih.symm ((S.basePerm j).injective e)
  have hb0 : jb0 ≠ j0 := fun e => hjk.symm ((S.basePerm j).injective e)
  have hb1' : jb0 ≠ j1 := fun e => hik.symm ((S.basePerm j).injective e)
  have h01 : j0 ≠ j1 := fun e => hij.symm ((S.basePerm j).injective e)
  have hσa : F.coneRays σ0 ja0 = S.yRay h := S.coneRays_yIdx j h hjh.symm
  have hσb : F.coneRays σ0 jb0 = S.yRay k := S.coneRays_yIdx j k hjk.symm
  have hσ0 : F.coneRays σ0 j0 = S.xRay := S.coneRays_xIdx j
  have hσ1 : F.coneRays σ0 j1 = S.yRay i := S.coneRays_yIdx j i hij
  have hhk_ray : S.yRay h ≠ S.yRay k := fun e => hhk (S.yRay_injective e)
  have hray_inv : ∀ g : F.RayIdx, g ≠ S.yRay j → g ≠ S.yRay h → g ≠ S.yRay k →
      E F g (F.edgeStep σ0 ja0) = 0 ∧
      E F g (F.edgeStep σ0 jb0) = 0 ∧
      ∃ ρ : F.ConeIdx, (∃ ma, F.coneRays ρ ma = S.yRay h) ∧
        (∃ mb, F.coneRays ρ mb = S.yRay k) ∧ ∃ mg, F.coneRays ρ mg = g := by
    intro g hgj hgh hgk
    obtain ⟨σ, l₀, hl₀⟩ := F.ray_in_cone g
    -- Facet-interior point `pt_int` on `g = 0` with strictly positive slack on EVERY ray `r ≠ g`.
    let f_pts : Fin 4 → Fin 4 → ℝ := fun l =>
      if l = l₀ then toReal (L_w.vertex σ) else toReal (L_w.vertex σ + F.edgeStep σ l)
    let pt_int : Fin 4 → ℝ := ∑ l : Fin 4, ((1 : ℝ) / 4) • f_pts l
    have hsum_quarter : ∑ _l : Fin 4, ((1 : ℝ) / 4) = 1 := by simp
    have hpt_int_L : pt_int ∈ L_w.toSet := by
      refine L_w.convex_toSet.sum_mem (fun _ _ => by norm_num) hsum_quarter fun l _ => ?_
      dsimp only [f_pts]; split_ifs
      · exact L_w.vertex_mem σ
      · exact L_w.first_step_mem σ l
    have hpt_int_g : DR L_w g pt_int = 0 := by
      dsimp only [pt_int]; rw [DR_sum_convex Finset.univ L_w g _ hsum_quarter]
      refine Finset.sum_eq_zero fun l _ => ?_
      dsimp only [f_pts]; split_ifs with hl
      · rw [← hl₀, DR_tight, mul_zero]
      · rw [← hl₀, DR_toReal, D_add, D_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
        have hne : l₀ ≠ l := Ne.symm hl
        simp [hne]
    have hpt_int_pos : ∀ r : F.RayIdx, r ≠ g → 0 < DR L_w r pt_int := by
      intro r hrg
      dsimp only [pt_int]; rw [DR_sum_convex Finset.univ L_w r _ hsum_quarter]
      by_cases hmem : ∃ l : Fin 4, F.coneRays σ l = r
      · obtain ⟨l₁, hl₁⟩ := hmem
        have hl₁_ne : l₁ ≠ l₀ := fun e => hrg (hl₁.symm.trans (e ▸ hl₀))
        have hterm1 : (0 : ℝ) < ((1 : ℝ) / 4) * DR L_w r (f_pts l₁) := by
          dsimp only [f_pts]; rw [ite_eq_right hl₁_ne, DR_toReal, D_add, ← hl₁, D_tight]
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; norm_num
        have hle := Finset.single_le_sum
          (f := fun l => ((1 : ℝ) / 4) * DR L_w r (f_pts l))
          (fun l _ => mul_nonneg (by norm_num) (mem_toSet_iff_DR.mp (by
            dsimp only [f_pts]; split_ifs; exact L_w.vertex_mem σ; exact L_w.first_step_mem σ l) r))
          (Finset.mem_univ l₁)
        linarith
      · push Not at hmem
        have hterm0 : (0 : ℝ) < ((1 : ℝ) / 4) * DR L_w r (f_pts l₀) := by
          dsimp only [f_pts]; rw [ite_eq_left rfl, DR_toReal]
          have hlt := L_w.vertex_strict σ r hmem
          have h1 : (1 : ℝ) ≤ (D L_w r (L_w.vertex σ) : ℝ) := by exact_mod_cast (by unfold D; omega : (1 : ℤ) ≤ _)
          linarith
        have hle := Finset.single_le_sum
          (f := fun l => ((1 : ℝ) / 4) * DR L_w r (f_pts l))
          (fun l _ => mul_nonneg (by norm_num) (mem_toSet_iff_DR.mp (by
            dsimp only [f_pts]; split_ifs; exact L_w.vertex_mem σ; exact L_w.first_step_mem σ l) r))
          (Finset.mem_univ l₀)
        linarith
    have hyj_pos : 0 < DR L_w (S.yRay j) pt_int := hpt_int_pos (S.yRay j) hgj.symm
    have hyh_pos : 0 < DR L_w (S.yRay h) pt_int := hpt_int_pos (S.yRay h) hgh.symm
    have hyk_pos : 0 < DR L_w (S.yRay k) pt_int := hpt_int_pos (S.yRay k) hgk.symm
    set Ytot : ℝ := DR L_w (S.yRay j) pt_int + DR L_w (S.yRay h) pt_int + DR L_w (S.yRay k) pt_int
    have hYtot_pos : 0 < Ytot := by dsimp [Ytot]; linarith
    have hYtot_ne : Ytot ≠ 0 := ne_of_gt hYtot_pos
    obtain ⟨pt_j, hptjL, hptjx, hptji, hptjj, hptjs⟩ := hpure_all pt_int hpt_int_L j (Or.inl rfl)
    obtain ⟨pt_h, hpthL, hpthx, hpthi, hpthh, hpths⟩ := hpure_all pt_int hpt_int_L h (Or.inr (Or.inl rfl))
    obtain ⟨pt_k, hptkL, hptkx, hptki, hptkk, hptks⟩ := hpure_all pt_int hpt_int_L k (Or.inr (Or.inr rfl))
    -- Express `pt_int` as a strictly positive convex combination of `pt_j, pt_h, pt_k`!
    let wj : ℝ := DR L_w (S.yRay j) pt_int / Ytot
    let wh : ℝ := DR L_w (S.yRay h) pt_int / Ytot
    let wk : ℝ := DR L_w (S.yRay k) pt_int / Ytot
    have hw_sum : wj + wh + wk = 1 := by
      dsimp only [wj, wh, wk, Ytot]; field_simp [hYtot_ne]
    have hpt_comb : pt_int = wj • pt_j + (wh • pt_h + wk • pt_k) := by
      refine eq_of_DR_simplex_eq S L_w i ?_ ?_
      · have h1 := DR_convex_comb L_w S.xRay (by linarith : wj + (wh + wk) = 1) pt_j
          ((wh / (wh + wk)) • pt_h + (wk / (wh + wk)) • pt_k)
        have hwhk_pos : 0 < wh + wk := add_pos (div_pos hyh_pos hYtot_pos) (div_pos hyk_pos hYtot_pos)
        have hwhk_ne : wh + wk ≠ 0 := ne_of_gt hwhk_pos
        have hrhs : wj • pt_j + (wh • pt_h + wk • pt_k)
            = wj • pt_j + (wh + wk) • ((wh / (wh + wk)) • pt_h + (wk / (wh + wk)) • pt_k) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwhk_ne, mul_div_cancel₀ _ hwhk_ne]
        rw [hrhs, h1, DR_convex_comb L_w S.xRay (by field_simp [hwhk_ne]), hptjx, hpthx, hptkx]
        calc DR L_w S.xRay pt_int = (wj + (wh + wk)) * DR L_w S.xRay pt_int := by rw [← add_assoc, hw_sum, one_mul]
          _ = wj * DR L_w S.xRay pt_int + (wh + wk) * (wh / (wh + wk) * DR L_w S.xRay pt_int +
                wk / (wh + wk) * DR L_w S.xRay pt_int) := by field_simp [hwhk_ne]
      · intro r hri
        have hwhk_pos : 0 < wh + wk := add_pos (div_pos hyh_pos hYtot_pos) (div_pos hyk_pos hYtot_pos)
        have hwhk_ne : wh + wk ≠ 0 := ne_of_gt hwhk_pos
        have hrhs : wj • pt_j + (wh • pt_h + wk • pt_k)
            = wj • pt_j + (wh + wk) • ((wh / (wh + wk)) • pt_h + (wk / (wh + wk)) • pt_k) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwhk_ne, mul_div_cancel₀ _ hwhk_ne]
        rw [hrhs, DR_convex_comb L_w (S.yRay r) (by linarith : wj + (wh + wk) = 1),
            DR_convex_comb L_w (S.yRay r) (by field_simp [hwhk_ne])]
        rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
        · exact (hri hr').elim
        · rw [hr', hptjj, hpths j hij.symm hjh, hptks j hij.symm hjk]
          change DR L_w (S.yRay j) pt_int = wj * Ytot + (wh + wk) * (wh / (wh + wk) * 0 + wk / (wh + wk) * 0)
          dsimp only [wj]; rw [div_mul_cancel₀ _ hYtot_ne]; ring
        · rw [hr', hptjs h hih.symm hjh.symm, hpthh, hptks h hih.symm hhk]
          change DR L_w (S.yRay h) pt_int = wj * 0 + (wh + wk) * (wh / (wh + wk) * Ytot + wk / (wh + wk) * 0)
          rw [mul_zero, zero_add, mul_zero, add_zero, ← mul_assoc, mul_div_cancel₀ _ hwhk_ne]
          dsimp only [wh]; rw [div_mul_cancel₀ _ hYtot_ne]
        · rw [hr', hptjs k hik.symm hjk.symm, hpths k hik.symm hhk.symm, hptkk]
          change DR L_w (S.yRay k) pt_int = wj * 0 + (wh + wk) * (wh / (wh + wk) * 0 + wk / (wh + wk) * Ytot)
          rw [mul_zero, zero_add, mul_zero, zero_add, ← mul_assoc, mul_div_cancel₀ _ hwhk_ne]
          dsimp only [wk]; rw [div_mul_cancel₀ _ hYtot_ne]
    have hg_all0 : DR L_w g pt_j = 0 ∧ DR L_w g pt_h = 0 ∧ DR L_w g pt_k = 0 := by
      have hwhk_pos : 0 < wh + wk := add_pos (div_pos hyh_pos hYtot_pos) (div_pos hyk_pos hYtot_pos)
      have hwhk_ne : wh + wk ≠ 0 := ne_of_gt hwhk_pos
      have hrhs : wj • pt_j + (wh • pt_h + wk • pt_k)
          = wj • pt_j + (wh + wk) • ((wh / (wh + wk)) • pt_h + (wk / (wh + wk)) • pt_k) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwhk_ne, mul_div_cancel₀ _ hwhk_ne]
      have hsum0 : wj * DR L_w g pt_j + wh * DR L_w g pt_h + wk * DR L_w g pt_k = 0 := by
        have h := hpt_int_g
        rw [hpt_comb, hrhs, DR_convex_comb L_w g (by linarith : wj + (wh + wk) = 1),
            DR_convex_comb L_w g (by field_simp [hwhk_ne])] at h
        have : (wh + wk) * (wh / (wh + wk) * DR L_w g pt_h + wk / (wh + wk) * DR L_w g pt_k)
            = wh * DR L_w g pt_h + wk * DR L_w g pt_k := by field_simp [hwhk_ne]
        linarith
      have hwj_pos : 0 < wj := div_pos hyj_pos hYtot_pos
      have hwh_pos : 0 < wh := div_pos hyh_pos hYtot_pos
      have hwk_pos : 0 < wk := div_pos hyk_pos hYtot_pos
      have ht1 : 0 ≤ wj * DR L_w g pt_j := mul_nonneg (le_of_lt hwj_pos) (mem_toSet_iff_DR.mp hptjL g)
      have ht2 : 0 ≤ wh * DR L_w g pt_h := mul_nonneg (le_of_lt hwh_pos) (mem_toSet_iff_DR.mp hpthL g)
      have ht3 : 0 ≤ wk * DR L_w g pt_k := mul_nonneg (le_of_lt hwk_pos) (mem_toSet_iff_DR.mp hptkL g)
      exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hwj_pos),
             (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hwh_pos),
             (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hwk_pos)⟩
    -- Subtracting `pt_h - pt_j = Ytot • e_h` and `pt_k - pt_j = Ytot • e_k` forces `E g e_h = E g e_k = 0`!
    have hEh0 : E F g (F.edgeStep σ0 ja0) = 0 := by
      have hdiff : pt_h = pt_j + Ytot • toReal (F.edgeStep σ0 ja0) := by
        refine eq_of_DR_simplex_eq S L_w j ?_ ?_
        · rw [DR_add_smul_int, hpthx, hptjx, ← hσ0]
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [ha0.symm]
        · intro r hrj
          rw [DR_add_smul_int]
          rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
          · rw [hr', hpthi, hptji, ← hσ1]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [ha1.symm]
          · exact (hrj hr').elim
          · rw [hr', hpthh, hptjs h hih.symm hjh.symm]
            have hE : E F (S.yRay h) (F.edgeStep σ0 ja0) = -1 := by
              rw [← hσa]; dsimp only [E]; simpa using F.intPairing_coneRay_edgeStep σ0 ja0 ja0
            rw [hE]; dsimp only [Ytot]; push_cast; ring
          · rw [hr', hpths k hik.symm hhk.symm, hptjs k hik.symm hjk.symm, ← hσb]
            dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hab0.symm]
      have h0 := hg_all0.2.1
      rw [hdiff, DR_add_smul_int, hg_all0.1] at h0
      have hEr : (E F g (F.edgeStep σ0 ja0) : ℝ) = 0 :=
        (mul_eq_zero.mp (by linarith : Ytot * (E F g (F.edgeStep σ0 ja0) : ℝ) = 0)).resolve_left hYtot_ne
      exact_mod_cast hEr
    have hEk0 : E F g (F.edgeStep σ0 jb0) = 0 := by
      have hdiff : pt_k = pt_j + Ytot • toReal (F.edgeStep σ0 jb0) := by
        refine eq_of_DR_simplex_eq S L_w j ?_ ?_
        · rw [DR_add_smul_int, hptkx, hptjx, ← hσ0]
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hb0.symm]
        · intro r hrj
          rw [DR_add_smul_int]
          rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
          · rw [hr', hptki, hptji, ← hσ1]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hb1'.symm]
          · exact (hrj hr').elim
          · rw [hr', hptks h hih.symm hhk, hptjs h hih.symm hjh.symm, ← hσa]
            dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hab0]
          · rw [hr', hptkk, hptjs k hik.symm hjk.symm]
            have hE : E F (S.yRay k) (F.edgeStep σ0 jb0) = -1 := by
              rw [← hσb]; dsimp only [E]; simpa using F.intPairing_coneRay_edgeStep σ0 jb0 jb0
            rw [hE]; dsimp only [Ytot]; push_cast; ring
      have h0 := hg_all0.2.2
      rw [hdiff, DR_add_smul_int, hg_all0.1] at h0
      have hEr : (E F g (F.edgeStep σ0 jb0) : ℝ) = 0 :=
        (mul_eq_zero.mp (by linarith : Ytot * (E F g (F.edgeStep σ0 jb0) : ℝ) = 0)).resolve_left hYtot_ne
      exact_mod_cast hEr
    -- Any vertex `ρ` with positive weight in `pt_j` has `y_h = y_k = g = 0`, so `g ∈ RayIdx2`!
    obtain ⟨w, hw0, hw1, hptj_eq⟩ :=
      mem_convexHull_range_iff_exists_weights (fun σ : F.ConeIdx => toReal (L_w.vertex σ))
        (L_w.toSet_eq_convexHull_vertices ▸ hptjL)
    have hex_ρ : ∃ ρ : F.ConeIdx, 0 < w ρ := by
      by_contra hno; push Not at hno
      have hle : ∑ ρ : F.ConeIdx, w ρ ≤ 0 := Finset.sum_nonpos fun ρ _ => hno ρ
      linarith
    obtain ⟨ρ, hwρ⟩ := hex_ρ
    have hvanish : ∀ r : F.RayIdx, DR L_w r pt_j = 0 → ∃ m : Fin 4, F.coneRays ρ m = r := by
      intro r hr0
      rw [← hptj_eq, DR_sum_convex Finset.univ L_w r w hw1] at hr0
      have hterm0 : w ρ * DR L_w r (toReal (L_w.vertex ρ)) = 0 := by
        have hle := Finset.single_le_sum (f := fun σ => w σ * DR L_w r (toReal (L_w.vertex σ)))
          (fun σ _ => mul_nonneg (hw0 σ) (mem_toSet_iff_DR.mp (L_w.vertex_mem σ) r)) (Finset.mem_univ ρ)
        have hnn : 0 ≤ w ρ * DR L_w r (toReal (L_w.vertex ρ)) :=
          mul_nonneg (hw0 ρ) (mem_toSet_iff_DR.mp (L_w.vertex_mem ρ) r)
        linarith
      have hDR0 : DR L_w r (toReal (L_w.vertex ρ)) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwρ)
      rw [DR_toReal] at hDR0
      exact exists_coneRay_of_D_eq_zero (by exact_mod_cast hDR0)
    exact ⟨hEh0, hEk0, ρ, hvanish (S.yRay h) (hptjs h hih.symm hjh.symm),
      hvanish (S.yRay k) (hptjs k hik.symm hjk.symm), hvanish g hg_all0.1⟩
  -- Step 5: Build the 2D fan `Γ2` and polygons `P2, Q2` on `F_j = {y_h = 0, y_k = 0}`!
  let Γ2 := faceFan2 P (S.yRay h) (S.yRay k) hhk_ray σ0 ja0 jb0 j0 j1 hab0 ha0 ha1 hb0 hb1' h01 hσa hσb
  let P2 : CommonFan.SmoothPolygon2D Γ2 := facePolygon2 P
  let Q2 : CommonFan.SmoothPolygon2D Γ2 := facePolygon2 Q
  -- Show `S.yRay j` belongs to `Γ2.RayIdx` (via `S.baseCone i`), and evaluate its 2D slack!
  have hyj_mem : S.yRay j ≠ S.yRay h ∧ S.yRay j ≠ S.yRay k ∧
      ∃ σ : Γ2.ConeIdx, ∃ l : Fin 4, F.coneRays σ.1 l = S.yRay j := by
    refine ⟨fun e => hjh (S.yRay_injective e), fun e => hjk (S.yRay_injective e), ?_⟩
    exact ⟨⟨S.baseCone i, ⟨S.basePerm i h, S.coneRays_yIdx i h hih.symm⟩,
      ⟨S.basePerm i k, S.coneRays_yIdx i k hik.symm⟩⟩, S.basePerm i j, S.coneRays_yIdx i j hij.symm⟩
  let r_yj : Γ2.RayIdx := ⟨S.yRay j, hyj_mem⟩
  have hr_yj_eval : ∀ (L : SmoothPolytopeD F) (x2 : Fin 2 → ℤ),
      (facePolygon2 (P := P) (hrab := hhk_ray) (hab0 := hab0) (ha0 := ha0) (ha1 := ha1)
        (hb0 := hb0) (hb1 := hb1') (h01 := h01) (hσa := hσa) (hσb := hσb) L).h r_yj -
      intPairing (Γ2.ray r_yj) x2 = S.a L + x2 0 - x2 1 := by
    intro L x2
    have hv0 : D L (S.yRay j) (L.vertex σ0) = S.a L := by
      have hm := S.mass_sum L (L.vertex σ0)
      rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1,
          ← hσ0, ← hσ1, ← hσa, ← hσb, D_tight, D_tight, D_tight, D_tight] at hm
      linarith
    have hE0 : intPairing (F.ray (S.yRay j)) (F.edgeStep σ0 j0) = -1 := by
      let p1 := L.vertex σ0 + F.edgeStep σ0 j0
      have hm := S.mass_sum L p1
      rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at hm
      have hps : ∀ m : Fin 4, D L (F.coneRays σ0 m) p1 = if m = j0 then 1 else 0 := by
        intro m; dsimp only [p1]; rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
        split_ifs <;> norm_num
      have hx1 : D L S.xRay p1 = 1 := by rw [← hσ0, hps j0]; simp
      have hi0 : D L (S.yRay i) p1 = 0 := by rw [← hσ1, hps j1, ite_eq_right h01.symm]
      have hh0 : D L (S.yRay h) p1 = 0 := by rw [← hσa, hps ja0, ite_eq_right ha0]
      have hk0 : D L (S.yRay k) p1 = 0 := by rw [← hσb, hps jb0, ite_eq_right hb0]
      have hj1 : D L (S.yRay j) p1 = S.a L - intPairing (F.ray (S.yRay j)) (F.edgeStep σ0 j0) := by
        dsimp only [p1]; rw [D_add, hv0]; rfl
      rw [hx1, hi0, hh0, hk0, hj1] at hm; omega
    have hE1 : intPairing (F.ray (S.yRay j)) (F.edgeStep σ0 j1) = 1 := by
      let p1 := L.vertex σ0 + F.edgeStep σ0 j1
      have hm := S.mass_sum L p1
      rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at hm
      have hps : ∀ m : Fin 4, D L (F.coneRays σ0 m) p1 = if m = j1 then 1 else 0 := by
        intro m; dsimp only [p1]; rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
        split_ifs <;> norm_num
      have hx0 : D L S.xRay p1 = 0 := by rw [← hσ0, hps j0, ite_eq_right h01]
      have hi1 : D L (S.yRay i) p1 = 1 := by rw [← hσ1, hps j1]; simp
      have hh0 : D L (S.yRay h) p1 = 0 := by rw [← hσa, hps ja0, ite_eq_right ha1]
      have hk0 : D L (S.yRay k) p1 = 0 := by rw [← hσb, hps jb0, ite_eq_right hb1']
      have hj1 : D L (S.yRay j) p1 = S.a L - intPairing (F.ray (S.yRay j)) (F.edgeStep σ0 j1) := by
        dsimp only [p1]; rw [D_add, hv0]; rfl
      rw [hx0, hi1, hh0, hk0, hj1] at hm; omega
    change D L (S.yRay j) (L.vertex σ0) -
      ∑ m : Fin 2, intPairing (F.ray (S.yRay j)) (F.edgeStep σ0 ((![j0, j1]) m)) * x2 m = _
    rw [hv0, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hE0, hE1]
    ring
  -- For every other ray `g ∉ {y_j, y_h, y_k}`, its 4D slack on ANY `L` equals its 2D slack!
  have hother_eval : ∀ (L : SmoothPolytopeD F) (r : Γ2.RayIdx) (p : Fin 4 → ℤ),
      r.1 ≠ S.yRay j →
      D L r.1 p = (facePolygon2 (P := P) (hrab := hhk_ray) (hab0 := hab0) (ha0 := ha0) (ha1 := ha1)
        (hb0 := hb0) (hb1 := hb1') (h01 := h01) (hσa := hσa) (hσb := hσb) L).h r -
        intPairing (Γ2.ray r) ![D L S.xRay p, D L (S.yRay i) p] := by
    intro L r p hne_j
    obtain ⟨hEh0, hEk0, _⟩ := hray_inv r.1 hne_j r.2.1 r.2.2.1
    have hexp := D_expand_at_cone L σ0 r.1 p
    rw [sum_fin4_four hab0.symm ha0.symm ha1.symm hb0 hb1' h01, hEh0, hEk0, hσ0, hσ1] at hexp
    change D L r.1 p = D L r.1 (L.vertex σ0) -
      ∑ m : Fin 2, E F r.1 (F.edgeStep σ0 ((![j0, j1]) m)) *
        (![D L S.xRay p, D L (S.yRay i) p] m)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  -- Step 6: Apply `CommonFan.oda_2d_smooth` at `z2 = ![H_x, H_i]`!
  let z2 : Fin 2 → ℤ := ![D (P.add Q) S.xRay z, D (P.add Q) (S.yRay i) z]
  have hz2_in : CommonFan.InP2 (P2.add Q2) z2 := by
    intro r
    have hadd_h : (P2.add Q2).h r = D (P.add Q) r.1 ((P.add Q).vertex σ0) := by
      simp only [CommonFan.SmoothPolygon2D.add, P2, Q2, facePolygon2, SmoothPolytopeD.add,
        D, intPairing_add_right]
      ring
    by_cases hrj : r.1 = S.yRay j
    · have hr_eq : r = r_yj := Subtype.ext hrj
      subst hr_eq
      have hm := S.mass_sum (P.add Q) z
      rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at hm
      have ha_add : S.a (P.add Q) = S.a P + S.a Q := by
        simp only [SimplexFacet.a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring
      rw [ha_add] at hm
      have hnn := add_nonneg (add_nonneg (hz (S.yRay j)) (hz (S.yRay h))) (hz (S.yRay k))
      have hP2Q2 : CommonFan.D2 (P2.add Q2) r_yj z2 = (S.a P + S.a Q) + z2 0 - z2 1 := by
        unfold CommonFan.D2
        have hPQ := hr_yj_eval (P.add Q) z2
        have h_eq : (P2.add Q2).h r_yj = (facePolygon2 (P := P) (hrab := hhk_ray) (hab0 := hab0)
          (ha0 := ha0) (ha1 := ha1) (hb0 := hb0) (hb1 := hb1') (h01 := h01) (hσa := hσa) (hσb := hσb)
          (P.add Q)).h r_yj := hadd_h
        rw [h_eq, hPQ, ha_add]
      rw [hP2Q2]
      dsimp only [z2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    · unfold CommonFan.D2
      have hPQ := hother_eval (P.add Q) r z hrj
      have h_eq : (P2.add Q2).h r = (facePolygon2 (P := P) (hrab := hhk_ray) (hab0 := hab0)
          (ha0 := ha0) (ha1 := ha1) (hb0 := hb0) (hb1 := hb1') (h01 := h01) (hσa := hσa) (hσb := hσb)
          (P.add Q)).h r := hadd_h
      have hnn := hz r.1
      rw [h_eq]
      dsimp only [z2]
      linarith
  obtain ⟨p2, q2, hp2_in, hq2_in, hpq2⟩ := CommonFan.oda_2d_smooth P2 Q2 z2 hz2_in
  -- Step 7: Distribute the `C`-masses integrally via `greedy_int_alloc`!
  have hp2_0_add : p2 0 + q2 0 = D (P.add Q) S.xRay z := by
    simpa [z2] using congrFun hpq2 0
  have hp2_1_add : p2 1 + q2 1 = D (P.add Q) (S.yRay i) z := by
    simpa [z2] using congrFun hpq2 1
  set YP_tot : ℤ := S.a P + p2 0 - p2 1
  set YQ_tot : ℤ := S.a Q + q2 0 - q2 1
  have hYP_nn : 0 ≤ YP_tot := by
    have h := hp2_in r_yj; unfold CommonFan.D2 at h; have hev := hr_yj_eval P p2; dsimp only [P2] at h; omega
  have hYQ_nn : 0 ≤ YQ_tot := by
    have h := hq2_in r_yj; unfold CommonFan.D2 at h; have hev := hr_yj_eval Q q2; dsimp only [Q2] at h; omega
  let Cset : Finset (Fin 4) := {j, h, k}
  have hCsum : YP_tot + YQ_tot = ∑ r ∈ Cset, D (P.add Q) (S.yRay r) z := by
    have hm := S.mass_sum (P.add Q) z
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1] at hm
    have ha_add : S.a (P.add Q) = S.a P + S.a Q := by
      simp only [SimplexFacet.a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring
    rw [ha_add] at hm
    dsimp only [Cset]
    rw [Finset.sum_insert (by simp [hjh, hjk]), Finset.sum_insert (by simp [hhk]), Finset.sum_singleton]
    dsimp only [YP_tot, YQ_tot]; omega
  obtain ⟨yP_C, hyP_bd, hyP_sum⟩ := greedy_int_alloc Cset (fun r => D (P.add Q) (S.yRay r) z)
    (fun r _ => hz (S.yRay r)) YP_tot hYP_nn (by omega)
  let π := baseChartPerm S j i h k hij hjh.symm hjk.symm hih hik hhk
  have hπ := coneRays_baseChartPerm S j i h k hij hjh.symm hjk.symm hih hik hhk
  let cp : Fin 4 → ℤ := ![p2 0, p2 1, yP_C h, yP_C k]
  let cq : Fin 4 → ℤ := ![q2 0, q2 1, D (P.add Q) (S.yRay h) z - yP_C h, D (P.add Q) (S.yRay k) z - yP_C k]
  let p : Fin 4 → ℤ := chartPt P σ0 (fun m => cp (π.symm m))
  let q : Fin 4 → ℤ := chartPt Q σ0 (fun m => cq (π.symm m))
  have hp_slacks : D P S.xRay p = p2 0 ∧ D P (S.yRay i) p = p2 1 ∧
      D P (S.yRay h) p = yP_C h ∧ D P (S.yRay k) p = yP_C k := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← show F.coneRays σ0 (π 0) = S.xRay from hπ.1]; exact D_chartPt_permuted P σ0 π cp 0
    · rw [← show F.coneRays σ0 (π 1) = S.yRay i from hπ.2.1]; exact D_chartPt_permuted P σ0 π cp 1
    · rw [← show F.coneRays σ0 (π 2) = S.yRay h from hπ.2.2.1]; exact D_chartPt_permuted P σ0 π cp 2
    · rw [← show F.coneRays σ0 (π 3) = S.yRay k from hπ.2.2.2]; exact D_chartPt_permuted P σ0 π cp 3
  have hq_slacks : D Q S.xRay q = q2 0 ∧ D Q (S.yRay i) q = q2 1 ∧
      D Q (S.yRay h) q = D (P.add Q) (S.yRay h) z - yP_C h ∧
      D Q (S.yRay k) q = D (P.add Q) (S.yRay k) z - yP_C k := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← show F.coneRays σ0 (π 0) = S.xRay from hπ.1]; exact D_chartPt_permuted Q σ0 π cq 0
    · rw [← show F.coneRays σ0 (π 1) = S.yRay i from hπ.2.1]; exact D_chartPt_permuted Q σ0 π cq 1
    · have h2 := D_chartPt_permuted Q σ0 π cq 2
      rw [show F.coneRays σ0 (π 2) = S.yRay h from hπ.2.2.1] at h2; exact h2
    · have h3 := D_chartPt_permuted Q σ0 π cq 3
      rw [show F.coneRays σ0 (π 3) = S.yRay k from hπ.2.2.2] at h3; exact h3
  have hCsum_yP : yP_C j + yP_C h + yP_C k = YP_tot := by
    have h := hyP_sum
    dsimp only [Cset] at h
    rw [Finset.sum_insert (by simp [hjh, hjk]), Finset.sum_insert (by simp [hhk]), Finset.sum_singleton] at h
    linarith
  have hp_inP : InP P p := by
    intro g
    by_cases hgh : g = S.yRay h
    · rw [hgh, hp_slacks.2.2.1]; exact (hyP_bd h (by simp [Cset])).1
    · by_cases hgk : g = S.yRay k
      · rw [hgk, hp_slacks.2.2.2]; exact (hyP_bd k (by simp [Cset])).1
      · by_cases hgj : g = S.yRay j
        · rw [hgj]
          have hm := S.mass_sum P p
          rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1,
              hp_slacks.1, hp_slacks.2.1, hp_slacks.2.2.1, hp_slacks.2.2.2] at hm
          have hnn := (hyP_bd j (by simp [Cset])).1
          dsimp only [YP_tot] at hCsum_yP; omega
        · obtain ⟨_, _, ρ, hρh, hρk, mg, hmg⟩ := hray_inv g hgj hgh hgk
          let r_g : Γ2.RayIdx := ⟨g, ⟨hgh, hgk, ⟨ρ, hρh, hρk⟩, mg, hmg⟩⟩
          have hev := hother_eval P r_g p hgj
          have hp2_eq : ![D P S.xRay p, D P (S.yRay i) p] = p2 := by
            ext m; fin_cases m
            · simpa using hp_slacks.1
            · simpa using hp_slacks.2.1
          rw [hp2_eq] at hev
          have h := hp2_in r_g
          unfold CommonFan.D2 at h
          dsimp only [P2] at h; dsimp only [r_g] at hev h
          linarith
  have hq_inQ : InP Q q := by
    intro g
    by_cases hgh : g = S.yRay h
    · rw [hgh, hq_slacks.2.2.1]; have := (hyP_bd h (by simp [Cset])).2; omega
    · by_cases hgk : g = S.yRay k
      · rw [hgk, hq_slacks.2.2.2]; have := (hyP_bd k (by simp [Cset])).2; omega
      · by_cases hgj : g = S.yRay j
        · rw [hgj]
          have hm := S.mass_sum Q q
          rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hb1,
              hq_slacks.1, hq_slacks.2.1, hq_slacks.2.2.1, hq_slacks.2.2.2] at hm
          have hbd := (hyP_bd j (by simp [Cset])).2
          have hCsum' : YP_tot + YQ_tot = D (P.add Q) (S.yRay j) z + D (P.add Q) (S.yRay h) z +
              D (P.add Q) (S.yRay k) z := by
            have h := hCsum; dsimp only [Cset] at h
            rw [Finset.sum_insert (by simp [hjh, hjk]), Finset.sum_insert (by simp [hhk]),
                Finset.sum_singleton] at h; linarith
          dsimp only [YQ_tot] at hCsum' ⊢; omega
        · obtain ⟨_, _, ρ, hρh, hρk, mg, hmg⟩ := hray_inv g hgj hgh hgk
          let r_g : Γ2.RayIdx := ⟨g, ⟨hgh, hgk, ⟨ρ, hρh, hρk⟩, mg, hmg⟩⟩
          have hev := hother_eval Q r_g q hgj
          have hq2_eq : ![D Q S.xRay q, D Q (S.yRay i) q] = q2 := by
            ext m; fin_cases m
            · simpa using hq_slacks.1
            · simpa using hq_slacks.2.1
          rw [hq2_eq] at hev
          have h := hq2_in r_g
          unfold CommonFan.D2 at h
          dsimp only [Q2] at h; dsimp only [r_g] at hev h
          linarith
  refine ⟨p, q, hp_inP, hq_inQ, eq_of_D_simplex_eq S (P.add Q) j ?_ ?_⟩
  · rw [D_add_pt, hp_slacks.1, hq_slacks.1, hp2_0_add]
  · intro r hrj
    rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
    · rw [hr', D_add_pt, hp_slacks.2.1, hq_slacks.2.1, hp2_1_add]
    · exact (hrj hr').elim
    · rw [hr', D_add_pt, hp_slacks.2.2.1, hq_slacks.2.2.1]; ring
    · rw [hr', D_add_pt, hp_slacks.2.2.2, hq_slacks.2.2.2]; ring

/-! ### 5. Section 6: Marked Tetrahedra with `b ≥ 2` or `b = 1` Without an Active Triple -/

/-- Helper to verify the cost inequalities for a `BoxTemplate4` under `baseChartPerm`. -/
lemma cost_baseChartPerm {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (S : SimplexFacet F) (T : BoxTemplate4) (l i h k : Fin 4)
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    (h0 : T.cost 0 ≤ D (P.add Q) S.xRay z)
    (h1 : T.cost 1 ≤ D (P.add Q) (S.yRay i) z)
    (h2 : T.cost 2 ≤ D (P.add Q) (S.yRay h) z)
    (h3 : T.cost 3 ≤ D (P.add Q) (S.yRay k) z) :
    ∀ m : Fin 4, T.cost m ≤ D (P.add Q) (F.coneRays (S.baseCone l)
      (baseChartPerm S l i h k hil hhl hkl hih hik hhk m)) z := by
  have hπ := coneRays_baseChartPerm S l i h k hil hhl hkl hih hik hhk
  intro m
  rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · rw [hπ.1]; exact h0
  · rw [hπ.2.1]; exact h1
  · rw [hπ.2.2.1]; exact h2
  · rw [hπ.2.2.2]; exact h3

/-- An active triple exists on `S`: some label `j₀` stops at `1` on `P` or `Q` and its zero-slope
    stopping group `{r | S.β j₀ r = 0}` has cardinality at least `3`. -/
def HasActiveTriple {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (S : SimplexFacet F) : Prop :=
  ∃ j₀ : Fin 4, (S.axisLen P j₀ = 1 ∨ S.axisLen Q j₀ = 1) ∧
    3 ≤ (Finset.univ.filter fun r => S.β j₀ r = 0).card

/-- Under `¬ HasActiveTriple P Q S`, among any three distinct labels `a, b, c`, some pair lies in
    different height-1 stopping groups on `L ∈ {P, Q}`. -/
lemma exists_diff_stop_of_three_no_triple {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {S : SimplexFacet F} (hno3 : ¬ HasActiveTriple P Q S)
    {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q) (hb : 1 ≤ S.b)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ S.sameStopGroup L 1 a b ∨ ¬ S.sameStopGroup L 1 a c := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have h1' : S.axisLen L a = 1 ∧ S.axisLen L b = 1 ∧ S.termRay a = S.termRay b :=
    h1.resolve_left hab
  have h2' : S.axisLen L a = 1 ∧ S.axisLen L c = 1 ∧ S.termRay a = S.termRay c :=
    h2.resolve_left hac
  have haL := S.a_pos L a
  have hterm := S.one_step_terminal_facet L a
    (fun r => by rw [h1'.1]; exact S.axisLen_pos L r) (by rw [h1'.1]; omega)
  have hβa : S.β a a = 0 := S.β_self a
  have hβb : S.β a b = 0 := (hterm.2.1 b).mpr ⟨h1'.2.1.trans h1'.1.symm, h1'.2.2.symm⟩
  have hβc : S.β a c = 0 := (hterm.2.1 c).mpr ⟨h2'.2.1.trans h2'.1.symm, h2'.2.2.symm⟩
  have hsub : ({a, b, c} : Finset (Fin 4)) ⊆ Finset.univ.filter fun r => S.β a r = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
    rcases hr with rfl | rfl | rfl <;> assumption
  have hcard : 3 ≤ (Finset.univ.filter fun r => S.β a r = 0).card := by
    calc 3 = ({a, b, c} : Finset (Fin 4)).card := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      _ ≤ (Finset.univ.filter fun r => S.β a r = 0).card := Finset.card_le_card hsub
  have hact : S.axisLen P a = 1 ∨ S.axisLen Q a = 1 := by
    rcases hL with rfl | rfl; exact Or.inl h1'.1; exact Or.inr h1'.1
  exact hno3 ⟨a, hact, hcard⟩

/-- Convenience wrapper for realizing a height-2 integer slice `(2; ci, ch, ck)` on `L` using
    `S.one_step_transfer_int L 1`. -/
lemma baseCone_height_two_of_diff {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (_hb : 1 ≤ S.b) (l i h k : Fin 4)
    (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    {ci ch ck : ℤ} (hci : 0 ≤ ci) (hch : 0 ≤ ch) (hck : 0 ≤ ck)
    (hsum : ci + ch + ck ≤ S.a L + S.b * 2)
    (k₁ k₂ : Fin 4)
    (h1 : 1 ≤ (if k₁ = i then ci else if k₁ = h then ch else if k₁ = k then ck else S.a L + S.b * 2 - ci - ch - ck))
    (h2 : 1 ≤ (if k₂ = i then ci else if k₂ = h then ch else if k₂ = k then ck else S.a L + S.b * 2 - ci - ch - ck))
    (hdiff : ¬ S.sameStopGroup L 1 k₁ k₂) :
    ∃ pt ∈ L.toSet,
      DR L S.xRay pt = 2 ∧
      DR L (S.yRay i) pt = (ci : ℝ) ∧
      DR L (S.yRay h) pt = (ch : ℝ) ∧
      DR L (S.yRay k) pt = (ck : ℝ) := by
  let Y : Fin 4 → ℤ := fun r =>
    if r = i then ci else if r = h then ch else if r = k then ck else S.a L + S.b * 2 - ci - ch - ck
  have haL := S.a_pos L l
  obtain ⟨p, hpL, hpx, hpy⟩ := S.one_step_transfer_int L 1 zero_le_one
    (fun r => S.axisLen_pos L r) (by omega) Y
    (fun r => by dsimp only [Y]; split_ifs <;> omega)
    (by rw [sum_fin4_four hil hhl hkl hih hik hhk]; dsimp only [Y]
        simp only [hil.symm, hhl.symm, hkl.symm, hih.symm, hik.symm, hhk.symm, ↓reduceIte]; ring)
    h1 h2 hdiff
  refine ⟨toReal p, inP_iff.mp hpL, by rw [DR_toReal, hpx]; norm_num, ?_, ?_, ?_⟩
  · rw [DR_toReal, hpy i]; simp [Y]
  · rw [DR_toReal, hpy h]; simp [Y, hih.symm]
  · rw [DR_toReal, hpy k]; simp [Y, hik.symm, hhk.symm]

/-- At any pure axis `l` ending at height `2` on `L` (with `1 ≤ S.b` and `max_L x ≥ 3`), every
    coefficient `S.β l r` is nonnegative and some receiver `r ≠ l` has `1 ≤ S.β l r`. -/
lemma len_two_axis_receivers {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (hb : 1 ≤ S.b) (l : Fin 4) (hlen2 : S.axisLen L l = 2)
    (hreach3 : ∃ σ : F.ConeIdx, 3 ≤ D L S.xRay (L.vertex σ)) :
    (∀ r : Fin 4, 0 ≤ S.β l r) ∧ ∃ r : Fin 4, r ≠ l ∧ 1 ≤ S.β l r := by
  have hβ_nn : ∀ r : Fin 4, 0 ≤ S.β l r := by
    intro r
    by_cases hrl : r = l
    · subst hrl; rw [S.β_self]
    · have hrl' : r ≠ l := hrl
      obtain ⟨h, k, hhl, hkl, hrh, hrk, hhk⟩ := exists_other_two hrl'
      have haL := S.a_pos L l
      have hdiff : ¬ S.sameStopGroup L 1 l r := by
        rintro (h1 | ⟨h1, _, _⟩); exact hrl' h1.symm; omega
      obtain ⟨pt, hptL, hptx, hptr, hpth, hptk⟩ :=
        baseCone_height_two_of_diff S L hb l r h k hrl' hhl hkl hrh hrk hhk
          (ci := 1) (ch := 0) (ck := 0) (by omega) (by omega) (by omega) (by omega) l r
          (by simp [hrl'.symm, hhl.symm, hkl.symm]; omega) (by simp) hdiff
      have hW := mem_toSet_iff_DR.mp hptL (S.termRay l)
      rw [S.DR_termRay_eq, hlen2, hptx, sum_fin4_four hrl hhl hkl hrh hrk hhk,
          S.β_self, hptr, hpth, hptk] at hW
      have hβr : (0 : ℝ) ≤ (S.β l r : ℝ) := by push_cast at hW; linarith
      exact_mod_cast hβr
  refine ⟨hβ_nn, ?_⟩
  by_contra hno; push Not at hno
  obtain ⟨σ, hσ3⟩ := hreach3
  have hW := InP.vert L σ (S.termRay l)
  rw [S.D_termRay_eq, hlen2] at hW
  have hsum0 : ∑ r : Fin 4, S.β l r * D L (S.yRay r) (L.vertex σ) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      by_cases hrl : r = l
      · subst hrl; rw [S.β_self, zero_mul]
      · have h1 := hβ_nn r; have h2 := hno r hrl
        have h0 : S.β l r = 0 := by omega
        rw [h0, zero_mul]
  omega

/-- **Pair exclusion (`b = 1`)**: If a pair `{j₀, m}` stops at `1` on `L ∈ {P, Q}` with both
    outside coefficients equal to `1`, then either `Split P Q z` (via `TetNarrowSumTwo L`) or `2 ≤ S.a L`. -/
lemma pair_stop_one_base_ge_two {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1)
    {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q)
    {j₀ m u v : Fin 4} (hjm : j₀ ≠ m) (hju : j₀ ≠ u) (hjv : j₀ ≠ v)
    (hmu : m ≠ u) (hmv : m ≠ v) (huv : u ≠ v)
    (hstop : S.axisLen L j₀ = 1) (hβm : S.β j₀ m = 0)
    (hβu : S.β j₀ u = 1) (hβv : S.β j₀ v = 1) :
    Split P Q z ∨ 2 ≤ S.a L := by
  by_cases ha2 : 2 ≤ S.a L
  · exact Or.inr ha2
  · left
    have ha1 : S.a L = 1 := by have := S.a_pos L j₀; omega
    have hterm := S.one_step_terminal_facet L j₀
      (fun r => by rw [hstop]; exact S.axisLen_pos L r) (by rw [hstop, hb1]; omega)
    have hray_eq : S.termRay m = S.termRay j₀ := ((hterm.2.1 m).mp hβm).2
    have hne_ym : S.termRay j₀ ≠ S.yRay m := fun e =>
      oppRay_ne_coneRays F (S.baseCone j₀) (S.xIdx j₀) (S.basePerm j₀ m)
        (by rw [S.coneRays_yIdx j₀ m hjm.symm, ← e]; rfl)
    have hne_yj : S.termRay j₀ ≠ S.yRay j₀ := fun e =>
      oppRay_ne_coneRays F (S.baseCone m) (S.xIdx m) (S.basePerm m j₀)
        (by rw [S.coneRays_yIdx m j₀ hjm, ← e, ← hray_eq]; rfl)
    have hne_jm : S.yRay j₀ ≠ S.yRay m := fun e => hjm (S.yRay_injective e)
    have hN : TetNarrowSumTwo L := by
      refine ⟨{S.termRay j₀, S.yRay j₀, S.yRay m}, ?_, fun x => ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hne_yj, hne_ym]),
            Finset.card_insert_of_notMem (by simp [hne_jm]), Finset.card_singleton]
      · rw [Finset.sum_insert (by simp [hne_yj, hne_ym]),
            Finset.sum_insert (by simp [hne_jm]), Finset.sum_singleton]
        have hW := S.D_termRay_eq L j₀ x
        rw [hstop, sum_fin4_four hjm.symm hju.symm hjv.symm hmu hmv huv,
            S.β_self, hβm, hβu, hβv] at hW
        have hM := S.mass_sum L x
        rw [sum_fin4_four hjm.symm hju.symm hjv.symm hmu hmv huv, ha1, hb1] at hM
        omega
    rcases hL with rfl | rfl
    · exact hNarrow1 (Or.inl hN)
    · exact hNarrow1 (Or.inr hN)

/-- **Section 6.1 ("All four labels positive"):**
    Realize `(x = 3; y_i = 1, y_h = 1, y_k = 1)` on `L ∈ {P, Q}` via `two_layer_group_criterion`
    at `m = 1` under either:
    - `b = 1`, `¬ HasActiveTriple P Q S`, and `l` is not in a `(1, 1)`-pair stopping at `1` on `L`, or
    - `2 ≤ b` and `l` is an active singleton (`∀ r ≠ l, 1 ≤ S.β l r`). -/
lemma all_four_positive_at_three {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (S : SimplexFacet F) (hb : 1 ≤ S.b)
    {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q)
    (hreach3 : ∃ σ : F.ConeIdx, 3 ≤ D L S.xRay (L.vertex σ))
    {l i h k : Fin 4} (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    (hcond : (S.b = 1 ∧ ¬ HasActiveTriple P Q S ∧
                ¬ (S.axisLen L l = 1 ∧ ∃ m : Fin 4, m ≠ l ∧ S.β l m = 0 ∧
                    ∀ r : Fin 4, r ≠ l → r ≠ m → S.β l r = 1)) ∨
             (2 ≤ S.b ∧ ∀ r : Fin 4, r ≠ l → 1 ≤ S.β l r)) :
    Split P Q z ∨ ∃ pt ∈ L.toSet,
      DR L S.xRay pt = 3 ∧
      DR L (S.yRay i) pt = 1 ∧ DR L (S.yRay h) pt = 1 ∧ DR L (S.yRay k) pt = 1 := by
  have haL := S.a_pos L l
  let Y : Fin 4 → ℤ := fun r => if r = l then S.a L + S.b * 3 - 3 else 1
  have hYl_pos : 1 ≤ Y l := by dsimp only [Y]; simp; omega
  have hYr_pos : ∀ r : Fin 4, 1 ≤ Y r := fun r => by dsimp only [Y]; split_ifs <;> omega
  -- Check that every stopping group at `1` on `L` has budget `≥ 3` (or `Split P Q z` via `hNarrow1`).
  have hbudget : Split P Q z ∨ ∀ j : Fin 4, S.axisLen L j = 1 → 3 ≤ ∑ r : Fin 4, S.β j r * Y r := by
    by_cases hall : ∀ j : Fin 4, S.axisLen L j = 1 → 3 ≤ ∑ r : Fin 4, S.β j r * Y r
    · exact Or.inr hall
    · left
      push Not at hall
      obtain ⟨j, hj1, hB_lt3⟩ := hall
      have hterm := S.one_step_terminal_facet L j
        (fun r => by rw [hj1]; exact S.axisLen_pos L r) (by rw [hj1]; omega)
      have hβ_nn : ∀ r : Fin 4, 0 ≤ S.β j r := hterm.1
      rcases hcond with ⟨hb1, hno3, hno_pair_l⟩ | ⟨hb2, hsing_l⟩
      · -- `b = 1`, `¬ HasActiveTriple`: `C_j = {r | S.β j r = 0}` has cardinality `1` or `2`.
        let Cj : Finset (Fin 4) := Finset.univ.filter fun r => S.β j r = 0
        have hjC : j ∈ Cj := Finset.mem_filter.mpr ⟨Finset.mem_univ j, S.β_self j⟩
        have hCj_le2 : Cj.card ≤ 2 := by
          by_contra hge3; push Not at hge3
          have hact : S.axisLen P j = 1 ∨ S.axisLen Q j = 1 := by
            rcases hL with rfl | rfl; exact Or.inl hj1; exact Or.inr hj1
          exact hno3 ⟨j, hact, hge3⟩
        by_cases hc1 : Cj.card = 1
        · exfalso
          obtain ⟨a, b, c, haj, hbj, hcj, hab, hac, hbc⟩ := exists_other_three j
          have hpos_r : ∀ r : Fin 4, r ≠ j → 1 ≤ S.β j r := fun r hrj => by
            have hrnot : r ∉ Cj := by
              have hCj_eq : Cj = {j} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hjC, fun x hx => by
                by_contra hne
                have h2 : 2 ≤ Cj.card := by
                  calc 2 = ({j, x} : Finset (Fin 4)).card := (Finset.card_pair (Ne.symm hne)).symm
                    _ ≤ Cj.card := Finset.card_le_card (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
                omega⟩
              rw [hCj_eq]; simp [hrj]
            have hne0 : S.β j r ≠ 0 := by simpa [Cj] using hrnot
            have := hβ_nn r; omega
          rw [sum_fin4_four haj hbj hcj hab hac hbc, S.β_self] at hB_lt3
          have := hpos_r a haj; have := hpos_r b hbj; have := hpos_r c hcj
          have := hYr_pos a; have := hYr_pos b; have := hYr_pos c
          nlinarith
        · have hc2 : Cj.card = 2 := by have := Finset.card_pos.mpr ⟨j, hjC⟩; omega
          obtain ⟨m, hmC, hmj⟩ : ∃ m ∈ Cj, m ≠ j := by
            have hne : (Cj.erase j).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hjC]; omega)
            obtain ⟨m, hm⟩ := hne
            exact ⟨m, (Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
          have hβm : S.β j m = 0 := (Finset.mem_filter.mp hmC).2
          obtain ⟨u, v, huj, hvj, hmu, hmv, huv⟩ := exists_other_two hmj
          have hCj_eq : Cj = {j, m} := (Finset.eq_of_subset_of_card_le
            (fun r hr => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl; exact hjC; exact hmC)
            (by rw [Finset.card_pair hmj.symm, hc2])).symm
          have hβu : 1 ≤ S.β j u := by
            have : u ∉ Cj := by rw [hCj_eq]; simp [huj, hmu.symm]
            have hne0 : S.β j u ≠ 0 := by simpa [Cj] using this
            have := hβ_nn u; omega
          have hβv : 1 ≤ S.β j v := by
            have : v ∉ Cj := by rw [hCj_eq]; simp [hvj, hmv.symm]
            have hne0 : S.β j v ≠ 0 := by simpa [Cj] using this
            have := hβ_nn v; omega
          rw [sum_fin4_four hmj huj hvj hmu hmv huv, S.β_self, hβm] at hB_lt3
          have hYu := hYr_pos u; have hYv := hYr_pos v
          have hβu1 : S.β j u = 1 := by nlinarith
          have hβv1 : S.β j v = 1 := by nlinarith
          have hYu1 : Y u = 1 := by nlinarith
          have hYv1 : Y v = 1 := by nlinarith
          rcases pair_stop_one_base_ge_two hNarrow1 S hb1 hL hmj.symm huj.symm hvj.symm hmu hmv huv
              hj1 hβm hβu1 hβv1 with hsp | ha2
          · exact hsp
          · exfalso
            -- Since `2 ≤ S.a L`, `Y l = S.a L ≥ 2`, so `l ∉ {u, v}`, hence `l ∈ {j, m}`!
            have hYl2 : 2 ≤ Y l := by dsimp only [Y]; simp [hb1]; omega
            have hlu : l ≠ u := fun e => by rw [e] at hYl2; omega
            have hlv : l ≠ v := fun e => by rw [e] at hYl2; omega
            rcases fin4_exhaust_four hmj huj hvj hmu hmv huv l with hl' | hl' | hl' | hl'
            · rw [hl'] at hno_pair_l
              exact hno_pair_l ⟨hj1, m, hmj, hβm, fun r hrj hrm => by
                rcases fin4_exhaust_four hmj huj hvj hmu hmv huv r with hr' | hr' | hr' | hr'
                · exact (hrj hr').elim
                · exact (hrm hr').elim
                · rw [hr']; exact hβu1
                · rw [hr']; exact hβv1⟩
            · rw [hl'] at hno_pair_l
              have hcom := hterm.2.2 m hβm L
              exact hno_pair_l ⟨hcom.2.2.trans hj1, j, hmj.symm, by rw [hcom.2.1, S.β_self],
                fun r hrm hrj => by
                  rw [hcom.2.1]
                  rcases fin4_exhaust_four hmj huj hvj hmu hmv huv r with hr' | hr' | hr' | hr'
                  · exact (hrj hr').elim
                  · exact (hrm hr').elim
                  · rw [hr']; exact hβu1
                  · rw [hr']; exact hβv1⟩
            · exact (hlu hl').elim
            · exact (hlv hl').elim
      · -- `2 ≤ b` and `l` is an active singleton (`∀ r ≠ l, 1 ≤ S.β l r`).
        exfalso
        by_cases hjl : j = l
        · subst hjl
          rw [sum_fin4_four hil hhl hkl hih hik hhk, S.β_self] at hB_lt3
          have := hsing_l i hil; have := hsing_l h hhl; have := hsing_l k hkl
          have := hYr_pos i; have := hYr_pos h; have := hYr_pos k
          nlinarith
        · have hβjl : 1 ≤ S.β j l := by
            by_contra h0; push Not at h0
            have hβ0 : S.β j l = 0 := by have := hβ_nn l; omega
            have hcom := hterm.2.2 l hβ0 L
            have hlj0 : S.β l j = 0 := by rw [hcom.2.1, S.β_self]
            have := hsing_l j hjl; omega
          have hYl4 : 4 ≤ Y l := by dsimp only [Y]; simp; omega
          have hsingle : S.β j l * Y l ≤ ∑ r : Fin 4, S.β j r * Y r :=
            Finset.single_le_sum (fun r _ => mul_nonneg (hβ_nn r) (by have := hYr_pos r; omega)) (Finset.mem_univ l)
          nlinarith
  rcases hbudget with hsp | hall
  · exact Or.inl hsp
  · right
    have hcrit := (two_layer_group_criterion S L 1 le_rfl (fun r => S.axisLen_pos L r)
      (by omega) (by omega) Y (fun r => by have := hYr_pos r; omega)
      (by rw [sum_fin4_four hil hhl hkl hih hik hhk]; dsimp only [Y]
          simp only [hil, hhl, hkl, ↓reduceIte]; ring)).mpr
    obtain ⟨σ, hσ3⟩ := hreach3
    obtain ⟨pt, hptL, hptx, hpty⟩ := hcrit ⟨
      ⟨toReal (L.vertex σ), ⟨L.vertex_mem σ, fun r hr0 => by have := hYr_pos r; omega⟩,
        by rw [DR_toReal]; have : (3 : ℝ) ≤ (D L S.xRay (L.vertex σ) : ℝ) := by exact_mod_cast hσ3
           push_cast; linarith⟩,
      fun j hj1 => ⟨by have := hall j hj1; omega, fun h2 => by have := hall j hj1; omega⟩⟩
    refine ⟨pt, hptL, by push_cast at hptx; linarith, ?_, ?_, ?_⟩
    · rw [hpty i]; simp [Y, hil]
    · rw [hpty h]; simp [Y, hhl]
    · rw [hpty k]; simp [Y, hkl]

/-- **Section 6.1 ("A translated box template", Eq. `(asym)`):**
    When `b = 1`, `a_P = 1`, `a_Q ≥ 2`, `¬ HasActiveTriple P Q S`, and `l` is active with
    `2 ≤ S.axisLen P l` (hence `S.axisLen Q l = 1`), `asymTet` places a box at `S.baseCone l`
    (or `Split P Q z`). -/
lemma asym_tet_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1) (haP1 : S.a P = 1) (haQ2 : 2 ≤ S.a Q)
    (hno3 : ¬ HasActiveTriple P Q S)
    (hreachP3 : ∃ σ : F.ConeIdx, 3 ≤ D P S.xRay (P.vertex σ))
    (hreachQ3 : ∃ σ : F.ConeIdx, 3 ≤ D Q S.xRay (Q.vertex σ))
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z)
    (l : Fin 4) (hDPl : 2 ≤ S.axisLen P l) (hDQl : S.axisLen Q l = 1) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  have hb : 1 ≤ S.b := by omega
  have htermQ := S.one_step_terminal_facet Q l
    (fun r => by rw [hDQl]; exact S.axisLen_pos Q r) (by rw [hDQl, hb1]; omega)
  -- Pick a positive receiver `i ≠ l` (`1 ≤ S.β l i`) by width on `Q`.
  have hex_i : ∃ i : Fin 4, i ≠ l ∧ 1 ≤ S.β l i := by
    by_contra hno; push Not at hno
    obtain ⟨σ, hσ3⟩ := hreachQ3
    have hW := InP.vert Q σ (S.termRay l)
    rw [S.D_termRay_eq, hDQl] at hW
    have hsum0 : ∑ r : Fin 4, S.β l r * D Q (S.yRay r) (Q.vertex σ) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrl : r = l
        · subst hrl; rw [S.β_self, zero_mul]
        · have h1 := htermQ.1 r; have h2 := hno r hrl
          have h0 : S.β l r = 0 := by omega
          rw [h0, zero_mul]
    omega
  obtain ⟨i, hil, hβi⟩ := hex_i
  obtain ⟨h, k, hhl, hkl, hih, hik, hhk⟩ := exists_other_two hil
  -- Pre-check the all-positive `(3; 1, 1, 1)` corner on `P` (`2 ≤ S.axisLen P l`).
  rcases all_four_positive_at_three hNarrow1 S hb (Or.inl rfl) hreachP3 hil hhl hkl hih hik hhk
      (Or.inl ⟨hb1, hno3, fun h1 => by omega⟩) with hsp | hP3_111
  · exact Or.inl hsp
  · right
    let π := baseChartPerm S l i h k hil hhl hkl hih hik hhk
    have hπ := coneRays_baseChartPerm S l i h k hil hhl hkl hih hik hhk
    refine ⟨asymTet, π, ?_, ?_, ?_⟩
    · -- `P`-corners of `asymTet`: `1 ≤ c 0 ≤ 3`, `c 1, c 2, c 3 ∈ {0, 1}`, `c 1 + 1 ≤ c 0 ≤ c 1 + 2`.
      intro S_sub
      refine inP_baseCone_of_slice S P l i h k hil hhl hkl hih hik hhk (asymTet.pCorner S_sub) ?_
      have hc := asymTet_pCorners S_sub
      change 1 ≤ asymTet.pCorner S_sub 0 ∧ asymTet.pCorner S_sub 0 ≤ 3 ∧
        (asymTet.pCorner S_sub 1 = 0 ∨ asymTet.pCorner S_sub 1 = 1) ∧
        (asymTet.pCorner S_sub 2 = 0 ∨ asymTet.pCorner S_sub 2 = 1) ∧
        (asymTet.pCorner S_sub 3 = 0 ∨ asymTet.pCorner S_sub 3 = 1) ∧
        asymTet.pCorner S_sub 1 + 1 ≤ asymTet.pCorner S_sub 0 ∧
        asymTet.pCorner S_sub 0 ≤ asymTet.pCorner S_sub 1 + 2 at hc
      set x := asymTet.pCorner S_sub 0
      set ci := asymTet.pCorner S_sub 1
      set ch := asymTet.pCorner S_sub 2
      set ck := asymTet.pCorner S_sub 3
      have hxcases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hxcases with hx1 | hx2 | hx3
      · rw [hx1]
        exact baseCone_full_layer_slice S P hb l i h k hil hhl hkl hih hik hhk
          zero_le_one le_rfl (by omega) (by omega) (by omega) (by omega)
      · rw [hx2]
        by_cases hall1 : ci + ch + ck = 3
        · have hci1 : ci = 1 := by omega
          have hch1 : ch = 1 := by omega
          have hck1 : ck = 1 := by omega
          rcases exists_diff_stop_of_three_no_triple hno3 (Or.inl rfl) hb hih hik hhk with hdiff | hdiff
          · exact baseCone_height_two_of_diff S P hb l i h k hil hhl hkl hih hik hhk
              (by omega) (by omega) (by omega) (by omega) i h
              (by simp [hci1]) (by simp [hih.symm, hch1]) hdiff
          · exact baseCone_height_two_of_diff S P hb l i h k hil hhl hkl hih hik hhk
              (by omega) (by omega) (by omega) (by omega) i k
              (by simp [hci1]) (by simp [hik.symm, hhk.symm, hck1]) hdiff
        · by_cases hzero : ci + ch + ck = 0
          · have hci0 : ci = 0 := by omega
            have hch0 : ch = 0 := by omega
            have hck0 : ck = 0 := by omega
            refine ⟨S.purePtR P l 2, S.purePtR_mem P l (by norm_num) (by exact_mod_cast hDPl),
              S.DR_xRay_purePtR P l 2, ?_, ?_, ?_⟩
            · rw [S.DR_yRay_purePtR_ne P l i hil, hci0, Int.cast_zero]
            · rw [S.DR_yRay_purePtR_ne P l h hhl, hch0, Int.cast_zero]
            · rw [S.DR_yRay_purePtR_ne P l k hkl, hck0, Int.cast_zero]
          · have hyl1 : 1 ≤ S.a P + S.b * 2 - ci - ch - ck := by omega
            have hdiff_l : ∀ r : Fin 4, r ≠ l → ¬ S.sameStopGroup P 1 l r := fun r hrl => by
              rintro (h1 | ⟨h1, _, _⟩); exact hrl h1.symm; omega
            by_cases hci1 : ci = 1
            · exact baseCone_height_two_of_diff S P hb l i h k hil hhl hkl hih hik hhk
                (by omega) (by omega) (by omega) (by omega) l i
                (by simp [hil.symm, hhl.symm, hkl.symm, hyl1]) (by simp [hci1]) (hdiff_l i hil)
            · by_cases hch1 : ch = 1
              · exact baseCone_height_two_of_diff S P hb l i h k hil hhl hkl hih hik hhk
                  (by omega) (by omega) (by omega) (by omega) l h
                  (by simp [hil.symm, hhl.symm, hkl.symm, hyl1]) (by simp [hih.symm, hch1]) (hdiff_l h hhl)
              · have hck1 : ck = 1 := by omega
                exact baseCone_height_two_of_diff S P hb l i h k hil hhl hkl hih hik hhk
                  (by omega) (by omega) (by omega) (by omega) l k
                  (by simp [hil.symm, hhl.symm, hkl.symm, hyl1]) (by simp [hik.symm, hhk.symm, hck1]) (hdiff_l k hkl)
      · rw [hx3]
        have hci1 : ci = 1 := by omega
        have hch01 : ch = 0 ∨ ch = 1 := hc.2.2.2.1
        have hck01 : ck = 0 ∨ ck = 1 := hc.2.2.2.2.1
        rcases hch01 with hch0 | hch1 <;> rcases hck01 with hck0 | hck1
        · -- `(3; 1, 0, 0)`: `full_simplex_on_group_one`
          let Y : Fin 4 → ℝ := fun r => if r = i then 1 else if r = l then 3 else 0
          obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S Q P hb l i hDQl hβi (t := 3)
            (by norm_num) (by have : (3 : ℤ) ≤ S.axisLen P l + S.β l i := by omega
                              have : (3 : ℝ) ≤ ((S.axisLen P l + S.β l i : ℤ) : ℝ) := by exact_mod_cast this
                              simpa using this)
            Y (fun r => by dsimp only [Y]; split_ifs <;> norm_num) (by simp [Y])
            (fun r hr hri => by
              have hrl : r ≠ l := fun e => hr (e ▸ S.β_self l)
              simp [Y, hri, hrl])
            (by rw [sum_fin4_four hil hhl hkl hih hik hhk, haP1, hb1]
                dsimp only [Y]; simp [hil.symm, hhl, hkl, hih.symm, hik.symm]; norm_num)
          exact ⟨pt, hptL, by simpa using hptx, by rw [hpty i, hci1]; simp [Y],
            by rw [hpty h, hch0]; simp [Y, hih.symm, hhl], by rw [hpty k, hck0]; simp [Y, hik.symm, hkl]⟩
        · -- `(3; 1, 0, 1)`: either `S.β l k = 0` (`full_simplex_on_group_one`) or `1 ≤ S.β l k` (`two_prescribed_masses`)
          by_cases hβk0 : S.β l k = 0
          · let Y : Fin 4 → ℝ := fun r => if r = i then 1 else if r = k then 1 else if r = l then 2 else 0
            obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S Q P hb l i hDQl hβi (t := 3)
              (by norm_num) (by have : (3 : ℤ) ≤ S.axisLen P l + S.β l i := by omega
                                have : (3 : ℝ) ≤ ((S.axisLen P l + S.β l i : ℤ) : ℝ) := by exact_mod_cast this
                                simpa using this)
              Y (fun r => by dsimp only [Y]; split_ifs <;> norm_num) (by simp [Y])
              (fun r hr hri => by
                have hrl : r ≠ l := fun e => hr (e ▸ S.β_self l)
                have hrk : r ≠ k := fun e => hr (e ▸ hβk0)
                simp [Y, hri, hrk, hrl])
              (by rw [sum_fin4_four hil hhl hkl hih hik hhk, haP1, hb1]
                  dsimp only [Y]; simp [hil.symm, hhl, hkl.symm, hih.symm, hik.symm, hhk]; norm_num)
            exact ⟨pt, hptL, by simpa using hptx, by rw [hpty i, hci1]; simp [Y],
              by rw [hpty h, hch0]; simp [Y, hih.symm, hhl, hhk], by rw [hpty k, hck1]; simp [Y, hik.symm]⟩
          · have hβk1 : 1 ≤ S.β l k := by have := htermQ.1 k; omega
            obtain ⟨pt, hptL, hptx, hpti, hptk, hptother⟩ :=
              (two_prescribed_masses S P hil hkl hik (by omega)).1 3 (by norm_num)
                (by have : (3 : ℤ) ≤ S.axisLen P l + S.β l i + S.β l k - 1 := by omega
                    have : (3 : ℝ) ≤ ((S.axisLen P l + S.β l i + S.β l k - 1 : ℤ) : ℝ) := by exact_mod_cast this
                    simpa using this)
            exact ⟨pt, hptL, by simpa using hptx, by rw [hpti, hci1]; norm_num,
              by rw [hptother h hhl hih.symm hhk, hch0]; norm_num, by rw [hptk, hck1]; norm_num⟩
        · -- `(3; 1, 1, 0)`: symmetric to `(3; 1, 0, 1)`
          by_cases hβh0 : S.β l h = 0
          · let Y : Fin 4 → ℝ := fun r => if r = i then 1 else if r = h then 1 else if r = l then 2 else 0
            obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S Q P hb l i hDQl hβi (t := 3)
              (by norm_num) (by have : (3 : ℤ) ≤ S.axisLen P l + S.β l i := by omega
                                have : (3 : ℝ) ≤ ((S.axisLen P l + S.β l i : ℤ) : ℝ) := by exact_mod_cast this
                                simpa using this)
              Y (fun r => by dsimp only [Y]; split_ifs <;> norm_num) (by simp [Y])
              (fun r hr hri => by
                have hrl : r ≠ l := fun e => hr (e ▸ S.β_self l)
                have hrh : r ≠ h := fun e => hr (e ▸ hβh0)
                simp [Y, hri, hrh, hrl])
              (by rw [sum_fin4_four hil hhl hkl hih hik hhk, haP1, hb1]
                  dsimp only [Y]; simp [hil.symm, hhl.symm, hkl, hih.symm, hik.symm, hhk.symm]; norm_num)
            exact ⟨pt, hptL, by simpa using hptx, by rw [hpty i, hci1]; simp [Y],
              by rw [hpty h, hch1]; simp [Y, hih.symm], by rw [hpty k, hck0]; simp [Y, hik.symm, hhk.symm, hkl]⟩
          · have hβh1 : 1 ≤ S.β l h := by have := htermQ.1 h; omega
            obtain ⟨pt, hptL, hptx, hpti, hpth, hptother⟩ :=
              (two_prescribed_masses S P hil hhl hih (by omega)).1 3 (by norm_num)
                (by have : (3 : ℤ) ≤ S.axisLen P l + S.β l i + S.β l h - 1 := by omega
                    have : (3 : ℝ) ≤ ((S.axisLen P l + S.β l i + S.β l h - 1 : ℤ) : ℝ) := by exact_mod_cast this
                    simpa using this)
            exact ⟨pt, hptL, by simpa using hptx, by rw [hpti, hci1]; norm_num,
              by rw [hpth, hch1]; norm_num, by rw [hptother k hkl hik.symm hhk.symm, hck0]; norm_num⟩
        · -- `(3; 1, 1, 1)`: pre-checked!
          obtain ⟨pt, hptL, hptx, hpti, hpth, hptk⟩ := hP3_111
          exact ⟨pt, hptL, by simpa using hptx, by rw [hpti, hci1]; norm_num,
            by rw [hpth, hch1]; norm_num, by rw [hptk, hck1]; norm_num⟩
    · -- `Q`-corners of `asymTet`: `0 ≤ c 0 ≤ 2`, `c 1, c 2, c 3 ∈ {0, 1}`, `c 1 ≤ c 0 ≤ c 1 + 1`.
      intro S_sub
      refine inP_baseCone_of_slice S Q l i h k hil hhl hkl hih hik hhk (asymTet.qCorner S_sub) ?_
      have hc := asymTet_qCorners S_sub
      change 0 ≤ asymTet.qCorner S_sub 0 ∧ asymTet.qCorner S_sub 0 ≤ 2 ∧
        (asymTet.qCorner S_sub 1 = 0 ∨ asymTet.qCorner S_sub 1 = 1) ∧
        (asymTet.qCorner S_sub 2 = 0 ∨ asymTet.qCorner S_sub 2 = 1) ∧
        (asymTet.qCorner S_sub 3 = 0 ∨ asymTet.qCorner S_sub 3 = 1) ∧
        asymTet.qCorner S_sub 1 ≤ asymTet.qCorner S_sub 0 ∧
        asymTet.qCorner S_sub 0 ≤ asymTet.qCorner S_sub 1 + 1 at hc
      set x := asymTet.qCorner S_sub 0
      set ci := asymTet.qCorner S_sub 1
      set ch := asymTet.qCorner S_sub 2
      set ck := asymTet.qCorner S_sub 3
      by_cases hx2 : x = 2
      · rw [hx2]
        have hci1 : ci = 1 := by omega
        have hdiff : ¬ S.sameStopGroup Q 1 l i := by
          rintro (h1 | ⟨_, hi1, hr⟩)
          · exact hil h1.symm
          · have h0 := (htermQ.2.1 i).mpr ⟨hi1.trans hDQl.symm, hr.symm⟩; omega
        exact baseCone_height_two_of_diff S Q hb l i h k hil hhl hkl hih hik hhk
          (by omega) (by omega) (by omega) (by omega) l i
          (by simp [hil.symm, hhl.symm, hkl.symm]; omega) (by simp [hci1]) hdiff
      · exact baseCone_full_layer_slice S Q hb l i h k hil hhl hkl hih hik hhk
          (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hb1]; omega)
    · -- Cost check for `asymTet` (`![3, 1, 1, 1]`).
      exact cost_baseChartPerm S asymTet l i h k hil hhl hkl hih hik hhk
        (by simpa [asymTet] using (by omega : 3 ≤ D (P.add Q) S.xRay z))
        (by simpa [asymTet] using hpos (S.yRay i))
        (by simpa [asymTet] using hpos (S.yRay h))
        (by simpa [asymTet] using hpos (S.yRay k))

/-- Reusable placement lemma for `ordinaryTet`: once heights `2` and the two height-`3` corners
    `(3; 1, 1, 0)` and `(3; 1, 1, 1)` are verified on both `P` and `Q`, `ordinaryTet` places a
    valid box at `S.baseCone l` (since heights `0, 1` always lie in the full layers). -/
lemma ordinary_tet_box_of_checks {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hpos : ∀ r, 1 ≤ D (P.add Q) r z) (S : SimplexFacet F) (hb : 1 ≤ S.b)
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z)
    {l i h k : Fin 4} (hil : i ≠ l) (hhl : h ≠ l) (hkl : k ≠ l)
    (hih : i ≠ h) (hik : i ≠ k) (hhk : h ≠ k)
    (hP2 : ∀ ci ch ck : ℤ, (ci = 0 ∨ ci = 1) → (ch = 0 ∨ ch = 1) → (ck = 0 ∨ ck = 1) →
      1 ≤ ci + ch → ∃ pt ∈ P.toSet, DR P S.xRay pt = 2 ∧
        DR P (S.yRay i) pt = (ci : ℝ) ∧ DR P (S.yRay h) pt = (ch : ℝ) ∧ DR P (S.yRay k) pt = (ck : ℝ))
    (hQ2 : ∀ ci ch ck : ℤ, (ci = 0 ∨ ci = 1) → (ch = 0 ∨ ch = 1) → (ck = 0 ∨ ck = 1) →
      1 ≤ ci + ch → ∃ pt ∈ Q.toSet, DR Q S.xRay pt = 2 ∧
        DR Q (S.yRay i) pt = (ci : ℝ) ∧ DR Q (S.yRay h) pt = (ch : ℝ) ∧ DR Q (S.yRay k) pt = (ck : ℝ))
    (hP30 : ∃ pt ∈ P.toSet, DR P S.xRay pt = 3 ∧ DR P (S.yRay i) pt = 1 ∧ DR P (S.yRay h) pt = 1 ∧ DR P (S.yRay k) pt = 0)
    (hQ30 : ∃ pt ∈ Q.toSet, DR Q S.xRay pt = 3 ∧ DR Q (S.yRay i) pt = 1 ∧ DR Q (S.yRay h) pt = 1 ∧ DR Q (S.yRay k) pt = 0)
    (hP31 : ∃ pt ∈ P.toSet, DR P S.xRay pt = 3 ∧ DR P (S.yRay i) pt = 1 ∧ DR P (S.yRay h) pt = 1 ∧ DR P (S.yRay k) pt = 1)
    (hQ31 : ∃ pt ∈ Q.toSet, DR Q S.xRay pt = 3 ∧ DR Q (S.yRay i) pt = 1 ∧ DR Q (S.yRay h) pt = 1 ∧ DR Q (S.yRay k) pt = 1) :
    HasConeBox P Q z (S.baseCone l) := by
  let π := baseChartPerm S l i h k hil hhl hkl hih hik hhk
  have hπ := coneRays_baseChartPerm S l i h k hil hhl hkl hih hik hhk
  have hside : ∀ (L : SmoothPolytopeD F),
      (∀ ci ch ck : ℤ, (ci = 0 ∨ ci = 1) → (ch = 0 ∨ ch = 1) → (ck = 0 ∨ ck = 1) → 1 ≤ ci + ch →
        ∃ pt ∈ L.toSet, DR L S.xRay pt = 2 ∧ DR L (S.yRay i) pt = (ci : ℝ) ∧
          DR L (S.yRay h) pt = (ch : ℝ) ∧ DR L (S.yRay k) pt = (ck : ℝ)) →
      (∃ pt ∈ L.toSet, DR L S.xRay pt = 3 ∧ DR L (S.yRay i) pt = 1 ∧ DR L (S.yRay h) pt = 1 ∧ DR L (S.yRay k) pt = 0) →
      (∃ pt ∈ L.toSet, DR L S.xRay pt = 3 ∧ DR L (S.yRay i) pt = 1 ∧ DR L (S.yRay h) pt = 1 ∧ DR L (S.yRay k) pt = 1) →
      ∀ S_sub : Finset (Fin 4),
        InP L (chartPt L (S.baseCone l) (fun j => corner ordinaryTet.p_sh ordinaryTet.steps S_sub (π.symm j))) := by
    intro L h2 h30 h31 S_sub
    refine inP_baseCone_of_slice S L l i h k hil hhl hkl hih hik hhk
      (corner ordinaryTet.p_sh ordinaryTet.steps S_sub) ?_
    have hc := ordinaryTet_corners S_sub
    set x := corner ordinaryTet.p_sh ordinaryTet.steps S_sub 0
    set ci := corner ordinaryTet.p_sh ordinaryTet.steps S_sub 1
    set ch := corner ordinaryTet.p_sh ordinaryTet.steps S_sub 2
    set ck := corner ordinaryTet.p_sh ordinaryTet.steps S_sub 3
    have haL := S.a_pos L l
    by_cases hx01 : x ≤ 1
    · exact baseCone_full_layer_slice S L hb l i h k hil hhl hkl hih hik hhk
        (by omega) hx01 (by omega) (by omega) (by omega)
        (by rcases (by omega : x = 0 ∨ x = 1) with hx0 | hx1
            · rw [hx0]; omega
            · rw [hx1]; omega)
    · by_cases hx2 : x = 2
      · rw [hx2]; exact h2 ci ch ck hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 (by omega)
      · have hx3 : x = 3 := by omega
        have hci1 : ci = 1 := by omega
        have hch1 : ch = 1 := by omega
        rw [hx3, hci1, hch1]
        have hck01 : ck = 0 ∨ ck = 1 := hc.2.2.2.2.1
        rcases hck01 with hck0 | hck1
        · rw [hck0]; simpa using h30
        · rw [hck1]; simpa using h31
  exact ⟨ordinaryTet, π, hside P hP2 hP30 hP31, hside Q hQ2 hQ30 hQ31,
    cost_baseChartPerm S ordinaryTet l i h k hil hhl hkl hih hik hhk
      (by simpa [ordinaryTet] using (by omega : 3 ≤ D (P.add Q) S.xRay z))
      (by simpa [ordinaryTet] using hpos (S.yRay i))
      (by simpa [ordinaryTet] using hpos (S.yRay h))
      (by simpa [ordinaryTet] using hpos (S.yRay k))⟩

/-- **Section 6.1 ("An active singleton"):**
    When `a_P = 1`, `l` is an active singleton (`∀ r ≠ l, 1 ≤ S.β l r`), and either
    `(b = 1 ∧ ¬ HasActiveTriple)` or `(2 ≤ b ∧ ∀ r ≠ l, H_r = 1)`, prove `Split P Q z ∨ HasConeBox P Q z (S.baseCone l)`. -/
lemma active_singleton_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb : 1 ≤ S.b) (haP1 : S.a P = 1)
    (hreachP3 : ∃ σ : F.ConeIdx, 3 ≤ D P S.xRay (P.vertex σ))
    (hreachQ3 : ∃ σ : F.ConeIdx, 3 ≤ D Q S.xRay (Q.vertex σ))
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z)
    (l : Fin 4) (hact : S.axisLen P l = 1 ∨ S.axisLen Q l = 1)
    (hsing : ∀ r : Fin 4, r ≠ l → 1 ≤ S.β l r)
    (hcase : (S.b = 1 ∧ ¬ HasActiveTriple P Q S) ∨
             (2 ≤ S.b ∧ ∀ r : Fin 4, r ≠ l → D (P.add Q) (S.yRay r) z = 1)) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  obtain ⟨i, h, k, hil, hhl, hkl, hih, hik, hhk⟩ := exists_other_three l
  -- Helper: `(3; 1, 1, 1)` holds on both `P` and `Q` (or `Split P Q z`).
  have hcond_all : ∀ L : SmoothPolytopeD F,
      (S.b = 1 ∧ ¬ HasActiveTriple P Q S ∧
        ¬ (S.axisLen L l = 1 ∧ ∃ m : Fin 4, m ≠ l ∧ S.β l m = 0 ∧ ∀ r, r ≠ l → r ≠ m → S.β l r = 1)) ∨
      (2 ≤ S.b ∧ ∀ r : Fin 4, r ≠ l → 1 ≤ S.β l r) := fun L => by
    rcases hcase with ⟨hb1, hno3⟩ | ⟨hb2, _⟩
    · refine Or.inl ⟨hb1, hno3, ?_⟩
      rintro ⟨_, m, hml, hβm0, _⟩
      have := hsing m hml; omega
    · exact Or.inr ⟨hb2, hsing⟩
  rcases all_four_positive_at_three hNarrow1 S hb (Or.inl rfl) hreachP3 hil hhl hkl hih hik hhk (hcond_all P) with hsp | hP31
  · exact Or.inl hsp
  rcases all_four_positive_at_three hNarrow1 S hb (Or.inr rfl) hreachQ3 hil hhl hkl hih hik hhk (hcond_all Q) with hsp | hQ31
  · exact Or.inl hsp
  -- Helper: for ANY ordering `(a, b, c)` of `{i, h, k}`, height 2 works on both `P` and `Q`!
  have hheight2 : ∀ (L : SmoothPolytopeD F) (_hL : L = P ∨ L = Q)
      (a b c : Fin 4) (hal : a ≠ l) (hbl : b ≠ l) (hcl : c ≠ l)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ca cb cc : ℤ), (ca = 0 ∨ ca = 1) → (cb = 0 ∨ cb = 1) → (cc = 0 ∨ cc = 1) → 1 ≤ ca + cb →
      ∃ pt ∈ L.toSet, DR L S.xRay pt = 2 ∧
        DR L (S.yRay a) pt = (ca : ℝ) ∧ DR L (S.yRay b) pt = (cb : ℝ) ∧ DR L (S.yRay c) pt = (cc : ℝ) := by
    intro L hL a b c hal hbl hcl hab hac hbc ca cb cc hca hcb hcc h1
    have haL := S.a_pos L l
    have hdiff_l : ∀ r : Fin 4, r ≠ l → ¬ S.sameStopGroup L 1 l r := fun r hrl => by
      rintro (e | ⟨hl1, hr1, htr⟩)
      · exact hrl e.symm
      · have hterm := S.one_step_terminal_facet L l
          (fun s => by rw [hl1]; exact S.axisLen_pos L s) (by rw [hl1]; omega)
        have h0 := (hterm.2.1 r).mpr ⟨hr1.trans hl1.symm, htr.symm⟩
        have := hsing r hrl; omega
    by_cases hyl : 1 ≤ S.a L + S.b * 2 - ca - cb - cc
    · by_cases hca1 : ca = 1
      · exact baseCone_height_two_of_diff S L hb l a b c hal hbl hcl hab hac hbc
          (by omega) (by omega) (by omega) (by omega) l a
          (by simp [hal.symm, hbl.symm, hcl.symm, hyl]) (by simp [hca1]) (hdiff_l a hal)
      · have hcb1 : cb = 1 := by omega
        exact baseCone_height_two_of_diff S L hb l a b c hal hbl hcl hab hac hbc
          (by omega) (by omega) (by omega) (by omega) l b
          (by simp [hal.symm, hbl.symm, hcl.symm, hyl]) (by simp [hab.symm, hcb1]) (hdiff_l b hbl)
    · -- `y_l = 0`: forces `S.a L = 1, S.b = 1, ca = cb = cc = 1`, hence `¬ HasActiveTriple`!
      have hno3 : ¬ HasActiveTriple P Q S := by
        rcases hcase with ⟨_, hno3⟩ | ⟨hb2, _⟩
        · exact hno3
        · omega
      have hca1 : ca = 1 := by omega
      have hcb1 : cb = 1 := by omega
      have hcc1 : cc = 1 := by omega
      rcases exists_diff_stop_of_three_no_triple hno3 hL hb hab hac hbc with hdiff | hdiff
      · exact baseCone_height_two_of_diff S L hb l a b c hal hbl hcl hab hac hbc
          (by omega) (by omega) (by omega) (by omega) a b
          (by simp [hca1]) (by simp [hab.symm, hcb1]) hdiff
      · exact baseCone_height_two_of_diff S L hb l a b c hal hbl hcl hab hac hbc
          (by omega) (by omega) (by omega) (by omega) a c
          (by simp [hca1]) (by simp [hac.symm, hbc.symm, hcc1]) hdiff
  -- Helper: check whether `(3; y_a = 1, y_b = 1, y_c = 0)` holds on `L` for pair `{a, b}`.
  have hpair_ok_or_missing : ∀ (L : SmoothPolytopeD F) (a b c : Fin 4)
      (hal : a ≠ l) (hbl : b ≠ l) (hcl : c ≠ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (∃ pt ∈ L.toSet, DR L S.xRay pt = 3 ∧ DR L (S.yRay a) pt = 1 ∧ DR L (S.yRay b) pt = 1 ∧ DR L (S.yRay c) pt = 0) ∨
      (S.axisLen L l = 1 ∧ S.β l a = 1 ∧ S.β l b = 1 ∧
        ¬ ∃ pt ∈ L.toSet, DR L (S.termRay l) pt = 0 ∧ DR L (S.yRay a) pt = 1 ∧ DR L (S.yRay b) pt = 1 ∧
          ∀ r : Fin 4, r ≠ l → r ≠ a → r ≠ b → DR L (S.yRay r) pt = 0) := by
    intro L a b c hal hbl hcl hab hac hbc
    have haL := S.a_pos L l
    have htm := two_prescribed_masses S L hal hbl hab (by omega)
    by_cases h4 : 4 ≤ S.axisLen L l + S.β l a + S.β l b
    · left
      obtain ⟨pt, hptL, hptx, hpta, hptb, hptk⟩ := htm.1 3 (by norm_num)
        (by have : (3 : ℤ) ≤ S.axisLen L l + S.β l a + S.β l b - 1 := by omega
            have : (3 : ℝ) ≤ ((S.axisLen L l + S.β l a + S.β l b - 1 : ℤ) : ℝ) := by exact_mod_cast this
            simpa using this)
      exact ⟨pt, hptL, hptx, hpta, hptb, hptk c hcl hac.symm hbc.symm⟩
    · have hlen1 : S.axisLen L l = 1 := by
        have := S.axisLen_pos L l; have := hsing a hal; have := hsing b hbl; omega
      have hαa : S.β l a = 1 := by
        have := S.axisLen_pos L l; have := hsing a hal; have := hsing b hbl; omega
      have hαb : S.β l b = 1 := by
        have := S.axisLen_pos L l; have := hsing a hal; have := hsing b hbl; omega
      by_cases hsq : ∃ pt ∈ L.toSet, DR L (S.termRay l) pt = 0 ∧ DR L (S.yRay a) pt = 1 ∧
          DR L (S.yRay b) pt = 1 ∧ ∀ r : Fin 4, r ≠ l → r ≠ a → r ≠ b → DR L (S.yRay r) pt = 0
      · left
        obtain ⟨pt, hptL, hptx, hpta, hptb, hptk⟩ := htm.2 hsq 3 (by norm_num)
          (by rw [hlen1, hαa, hαb]; norm_num)
        exact ⟨pt, hptL, hptx, hpta, hptb, hptk c hcl hac.symm hbc.symm⟩
      · exact Or.inr ⟨hlen1, hαa, hαb, hsq⟩
  -- Try `{i, h}` first; if it fails on some `L₁ ∈ {P, Q}`, try `{i, k}`!
  have htry_ih : (∃ pt ∈ P.toSet, DR P S.xRay pt = 3 ∧ DR P (S.yRay i) pt = 1 ∧ DR P (S.yRay h) pt = 1 ∧ DR P (S.yRay k) pt = 0) ∧
      (∃ pt ∈ Q.toSet, DR Q S.xRay pt = 3 ∧ DR Q (S.yRay i) pt = 1 ∧ DR Q (S.yRay h) pt = 1 ∧ DR Q (S.yRay k) pt = 0) ∨
      ∃ L₁ : SmoothPolytopeD F, (L₁ = P ∨ L₁ = Q) ∧ S.axisLen L₁ l = 1 ∧ S.β l i = 1 ∧ S.β l h = 1 ∧
        ¬ ∃ pt ∈ L₁.toSet, DR L₁ (S.termRay l) pt = 0 ∧ DR L₁ (S.yRay i) pt = 1 ∧ DR L₁ (S.yRay h) pt = 1 ∧
          ∀ r : Fin 4, r ≠ l → r ≠ i → r ≠ h → DR L₁ (S.yRay r) pt = 0 := by
    rcases hpair_ok_or_missing P i h k hil hhl hkl hih hik hhk with hP | hmissP
    · rcases hpair_ok_or_missing Q i h k hil hhl hkl hih hik hhk with hQ | hmissQ
      · exact Or.inl ⟨hP, hQ⟩
      · exact Or.inr ⟨Q, Or.inr rfl, hmissQ⟩
    · exact Or.inr ⟨P, Or.inl rfl, hmissP⟩
  rcases htry_ih with ⟨hP30, hQ30⟩ | ⟨L₁, hL₁, hlen1, hαi, hαh, hno1⟩
  · exact Or.inr (ordinary_tet_box_of_checks hpos S hb hHx5 hil hhl hkl hih hik hhk
      (hheight2 P (Or.inl rfl) i h k hil hhl hkl hih hik hhk)
      (hheight2 Q (Or.inr rfl) i h k hil hhl hkl hih hik hhk) hP30 hQ30 hP31 hQ31)
  · -- Now try `{i, k}`!
    have htry_ik : (∃ pt ∈ P.toSet, DR P S.xRay pt = 3 ∧ DR P (S.yRay i) pt = 1 ∧ DR P (S.yRay k) pt = 1 ∧ DR P (S.yRay h) pt = 0) ∧
        (∃ pt ∈ Q.toSet, DR Q S.xRay pt = 3 ∧ DR Q (S.yRay i) pt = 1 ∧ DR Q (S.yRay k) pt = 1 ∧ DR Q (S.yRay h) pt = 0) ∨
        ∃ L₂ : SmoothPolytopeD F, (L₂ = P ∨ L₂ = Q) ∧ S.axisLen L₂ l = 1 ∧ S.β l i = 1 ∧ S.β l k = 1 ∧
          ¬ ∃ pt ∈ L₂.toSet, DR L₂ (S.termRay l) pt = 0 ∧ DR L₂ (S.yRay i) pt = 1 ∧ DR L₂ (S.yRay k) pt = 1 ∧
            ∀ r : Fin 4, r ≠ l → r ≠ i → r ≠ k → DR L₂ (S.yRay r) pt = 0 := by
      rcases hpair_ok_or_missing P i k h hil hkl hhl hik hih hhk.symm with hP | hmissP
      · rcases hpair_ok_or_missing Q i k h hil hkl hhl hik hih hhk.symm with hQ | hmissQ
        · exact Or.inl ⟨hP, hQ⟩
        · exact Or.inr ⟨Q, Or.inr rfl, hmissQ⟩
      · exact Or.inr ⟨P, Or.inl rfl, hmissP⟩
    rcases htry_ik with ⟨hP30, hQ30⟩ | ⟨L₂, _hL₂, _hlen2, _, hαk, hno2⟩
    · exact Or.inr (ordinary_tet_box_of_checks hpos S hb hHx5 hil hkl hhl hik hih hhk.symm
        (hheight2 P (Or.inl rfl) i k h hil hkl hhl hik hih hhk.symm)
        (hheight2 Q (Or.inr rfl) i k h hil hkl hhl hik hih hhk.symm) hP30 hQ30
        (by obtain ⟨pt, h1, h2, h3, h4, h5⟩ := hP31; exact ⟨pt, h1, h2, h3, h5, h4⟩)
        (by obtain ⟨pt, h1, h2, h3, h4, h5⟩ := hQ31; exact ⟨pt, h1, h2, h3, h5, h4⟩))
    · -- Both `{i, h}` (on `L₁`) and `{i, k}` (on `L₂`) failed → `W = 0` is a terminal marked tet `S'`!
      obtain ⟨S', hS'x, _, _, _, hS'a1, _⟩ :=
        terminal_marked_tetrahedron_of_two_missing_squares S L₁ L₂ hil hhl hkl hih hik hhk hno1 hno2
      have hmark' : S'.a P = 1 ∨ S'.a Q = 1 := by
        rcases hL₁ with rfl | rfl; exact Or.inl hS'a1; exact Or.inr hS'a1
      rcases marked_tet_slope_pos hz S' hmark' with hsp | hS'b
      · exact Or.inl hsp
      · rcases hcase with ⟨hb1, hno3⟩ | ⟨hb2, hH1⟩
        · -- `b = 1`: `0 ≤ W = a_L + D_L - y_l ≤ a_L + D_L`, so width of `S'` gives `a_L + D_L ≥ 3`!
          rcases simplex_facet_width_ge_three hz hNarrow1 hNarrow2 S' hS'b P (Or.inl rfl) with hsp | ⟨σP, hσP⟩
          · exact Or.inl hsp
          rcases simplex_facet_width_ge_three hz hNarrow1 hNarrow2 S' hS'b Q (Or.inr rfl) with hsp | ⟨σQ, hσQ⟩
          · exact Or.inl hsp
          have hW_bound : ∀ (L : SmoothPolytopeD F) (σ : F.ConeIdx),
              D L (S.termRay l) (L.vertex σ) ≤ S.a L + S.axisLen L l := by
            intro L σ
            have hW := S.D_termRay_eq L l (L.vertex σ)
            rw [sum_fin4_four hil hhl hkl hih hik hhk, S.β_self, hαi, hαh, hαk] at hW
            have hM := S.mass_sum L (L.vertex σ)
            rw [sum_fin4_four hil hhl hkl hih hik hhk, hb1] at hM
            have hyl := InP.vert L σ (S.yRay l)
            omega
          rw [hS'x] at hσP hσQ
          have hPsum3 : 3 ≤ S.a P + S.axisLen P l := le_trans hσP (hW_bound P σP)
          have hQsum3 : 3 ≤ S.a Q + S.axisLen Q l := le_trans hσQ (hW_bound Q σQ)
          have hDPl : 2 ≤ S.axisLen P l := by omega
          have hDQl : S.axisLen Q l = 1 := by
            rcases hact with h1 | h1; omega; exact h1
          have haQ2 : 2 ≤ S.a Q := by omega
          exact asym_tet_box hpos hNarrow1 S hb1 haP1 haQ2 hno3 hreachP3 hreachQ3 hHx5 l hDPl hDQl
        · -- `2 ≤ b`: Lemma `allone` (`all_one_terminal_tetrahedron`) decomposes `z`!
          rcases marked_tet_depth_ge_five hz hpos S' hS'b with hsp | hHR5
          · exact Or.inl hsp
          · left
            rw [hS'x] at hHR5
            have hsum_α : ∑ r ∈ Finset.univ.erase l, S.β l r = 3 := by
              have htot := sum_fin4_four hil hhl hkl hih hik hhk (S.β l)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), S.β_self, hαi, hαh, hαk] at htot
              omega
            refine all_one_terminal_tetrahedron S P Q z l hHR5 hHx5 hH1 ?_
            rcases hL₁ with hLP | hLQ
            · rw [hLP] at hlen1; exact Or.inl ⟨by omega, by omega⟩
            · rw [hLQ] at hlen1; have haQ := S.a_pos Q l
              exact Or.inr ⟨by omega, by omega⟩

/-- **Section 6.1 ("Completing `b ≥ 2`"):**
    When `a_P = 1` and `2 ≤ b`, prove `Split P Q z ∨ HasConeBox P Q z (S.baseCone l)` for every `l`. -/
lemma marked_tet_b_ge_two_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb2 : 2 ≤ S.b) (haP1 : S.a P = 1)
    (hreachP3 : ∃ σ : F.ConeIdx, 3 ≤ D P S.xRay (P.vertex σ))
    (hreachQ3 : ∃ σ : F.ConeIdx, 3 ≤ D Q S.xRay (Q.vertex σ))
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z) (l : Fin 4) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  have hb : 1 ≤ S.b := by omega
  by_cases hnot_act : 2 ≤ S.axisLen P l ∧ 2 ≤ S.axisLen Q l
  · -- `l` reaches `2` on both sides: use `growth2Plain`!
    right
    obtain ⟨i, h, k, hil, hhl, hkl, hih, hik, hhk⟩ := exists_other_three l
    let π := baseChartPerm S l i h k hil hhl hkl hih hik hhk
    have hπ := coneRays_baseChartPerm S l i h k hil hhl hkl hih hik hhk
    have hside : ∀ (L : SmoothPolytopeD F), 2 ≤ S.axisLen L l →
        ∀ S_sub : Finset (Fin 4),
          InP L (chartPt L (S.baseCone l) (fun j => corner growth2Plain.p_sh growth2Plain.steps S_sub (π.symm j))) := by
      intro L hDL2 S_sub
      refine inP_baseCone_of_slice S L l i h k hil hhl hkl hih hik hhk
        (corner growth2Plain.p_sh growth2Plain.steps S_sub) ?_
      have hc := growth2Plain_corners S_sub
      set x := corner growth2Plain.p_sh growth2Plain.steps S_sub 0
      set ci := corner growth2Plain.p_sh growth2Plain.steps S_sub 1
      set ch := corner growth2Plain.p_sh growth2Plain.steps S_sub 2
      set ck := corner growth2Plain.p_sh growth2Plain.steps S_sub 3
      have haL := S.a_pos L l
      have hx12 : x = 1 ∨ x = 2 := hc.1
      rcases hx12 with hx1 | hx2
      · rw [hx1]
        exact baseCone_full_layer_slice S L hb l i h k hil hhl hkl hih hik hhk
          zero_le_one le_rfl (by omega) (by omega) (by omega) (by omega)
      · rw [hx2]
        have hdiff_l : ∀ r : Fin 4, r ≠ l → ¬ S.sameStopGroup L 1 l r := fun r hrl => by
          rintro (e | ⟨h1, _, _⟩); exact hrl e.symm; omega
        by_cases hci1 : ci = 1
        · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hik hhk
            (by omega) (by omega) (by omega) (by omega) l i
            (by simp [hil.symm, hhl.symm, hkl.symm]; omega) (by simp [hci1]) (hdiff_l i hil)
        · by_cases hch1 : ch = 1
          · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hik hhk
              (by omega) (by omega) (by omega) (by omega) l h
              (by simp [hil.symm, hhl.symm, hkl.symm]; omega) (by simp [hih.symm, hch1]) (hdiff_l h hhl)
          · by_cases hck1 : ck = 1
            · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hik hhk
                (by omega) (by omega) (by omega) (by omega) l k
                (by simp [hil.symm, hhl.symm, hkl.symm]; omega) (by simp [hik.symm, hhk.symm, hck1]) (hdiff_l k hkl)
            · have hci0 : ci = 0 := by omega
              have hch0 : ch = 0 := by omega
              have hck0 : ck = 0 := by omega
              refine ⟨S.purePtR L l 2, S.purePtR_mem L l (by norm_num) (by exact_mod_cast hDL2),
                S.DR_xRay_purePtR L l 2, ?_, ?_, ?_⟩
              · rw [S.DR_yRay_purePtR_ne L l i hil, hci0, Int.cast_zero]
              · rw [S.DR_yRay_purePtR_ne L l h hhl, hch0, Int.cast_zero]
              · rw [S.DR_yRay_purePtR_ne L l k hkl, hck0, Int.cast_zero]
    exact ⟨growth2Plain, π, hside P hnot_act.1, hside Q hnot_act.2,
      cost_baseChartPerm S growth2Plain l i h k hil hhl hkl hih hik hhk
        (by simpa [growth2Plain] using (by omega : 3 ≤ D (P.add Q) S.xRay z))
        (by simpa [growth2Plain] using hpos (S.yRay i))
        (by simpa [growth2Plain] using hpos (S.yRay h))
        (by simpa [growth2Plain] using hpos (S.yRay k))⟩
  · -- `l` is active (`S.axisLen P l = 1 ∨ S.axisLen Q l = 1`).
    have hact : S.axisLen P l = 1 ∨ S.axisLen Q l = 1 := by
      have := S.axisLen_pos P l; have := S.axisLen_pos Q l; omega
    have hβ_nn : ∀ r : Fin 4, 0 ≤ S.β l r := by
      rcases hact with h1 | h1
      · exact (S.one_step_terminal_facet P l (fun r => by rw [h1]; exact S.axisLen_pos P r) (by rw [h1]; omega)).1
      · have haQ := S.a_pos Q l
        exact (S.one_step_terminal_facet Q l (fun r => by rw [h1]; exact S.axisLen_pos Q r) (by rw [h1]; omega)).1
    rcases outside_target_sum_ge_three hz hpos S hb l hact with hsp | hOut3
    · exact Or.inl hsp
    · set C : Finset (Fin 4) := Finset.univ.filter fun r => S.β l r = 0
      by_cases hex2 : ∃ i ∈ Finset.univ \ C, 2 ≤ D (P.add Q) (S.yRay i) z
      · -- Some `i ∉ C` has `H_i ≥ 2`: use `growth2Sheared`!
        right
        obtain ⟨i, hiOut, hHi2⟩ := hex2
        have hβi_ne0 : S.β l i ≠ 0 := by simpa [C] using (Finset.mem_sdiff.mp hiOut).2
        have hβi1 : 1 ≤ S.β l i := by have := hβ_nn i; omega
        have hil : i ≠ l := fun e => hβi_ne0 (e ▸ S.β_self l)
        obtain ⟨h, k, hhl, hkl, hih, hik, hhk⟩ := exists_other_two hil
        let π := baseChartPerm S l i h k hil hhl hkl hih hik hhk
        have hπ := coneRays_baseChartPerm S l i h k hil hhl hkl hih hik hhk
        have hside : ∀ L : SmoothPolytopeD F, ∀ S_sub : Finset (Fin 4),
            InP L (chartPt L (S.baseCone l) (fun j => corner growth2Sheared.p_sh growth2Sheared.steps S_sub (π.symm j))) := by
          intro L S_sub
          refine inP_baseCone_of_slice S L l i h k hil hhl hkl hih hik hhk
            (corner growth2Sheared.p_sh growth2Sheared.steps S_sub) ?_
          have hc := growth2Sheared_corners S_sub
          set x := corner growth2Sheared.p_sh growth2Sheared.steps S_sub 0
          set ci := corner growth2Sheared.p_sh growth2Sheared.steps S_sub 1
          set ch := corner growth2Sheared.p_sh growth2Sheared.steps S_sub 2
          set ck := corner growth2Sheared.p_sh growth2Sheared.steps S_sub 3
          have haL := S.a_pos L l
          have hx12 : x = 1 ∨ x = 2 := hc.1
          rcases hx12 with hx1 | hx2
          · rw [hx1]
            exact baseCone_full_layer_slice S L hb l i h k hil hhl hkl hih hik hhk
              zero_le_one le_rfl (by omega) (by omega) (by omega) (by omega)
          · rw [hx2]
            have hdiff : ¬ S.sameStopGroup L 1 l i := by
              rintro (e | ⟨hl1, hi1, htr⟩)
              · exact hil e.symm
              · have hterm := S.one_step_terminal_facet L l
                  (fun r => by rw [hl1]; exact S.axisLen_pos L r) (by rw [hl1]; omega)
                have h0 := (hterm.2.1 i).mpr ⟨hi1.trans hl1.symm, htr.symm⟩
                omega
            exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hik hhk
              (by omega) (by omega) (by omega) (by omega) l i
              (by simp [hil.symm, hhl.symm, hkl.symm]; omega) (by simp; omega) hdiff
        exact ⟨growth2Sheared, π, hside P, hside Q,
          cost_baseChartPerm S growth2Sheared l i h k hil hhl hkl hih hik hhk
            (by simpa [growth2Sheared] using (by omega : 3 ≤ D (P.add Q) S.xRay z))
            (by simpa [growth2Sheared] using hHi2)
            (by simpa [growth2Sheared] using hpos (S.yRay h))
            (by simpa [growth2Sheared] using hpos (S.yRay k))⟩
      · -- Every outside label has `H_r = 1`, so `|Out| ≥ 3`, forcing `l` to be an active singleton!
        push Not at hex2
        have hall1 : ∀ r ∈ Finset.univ \ C, D (P.add Q) (S.yRay r) z = 1 := fun r hr => by
          have := hpos (S.yRay r); have := hex2 r hr; omega
        have hOut_card : 3 ≤ (Finset.univ \ C).card := by
          have hsum : ∑ r ∈ Finset.univ \ C, D (P.add Q) (S.yRay r) z = ((Finset.univ \ C).card : ℤ) := by
            rw [Finset.sum_congr rfl fun r hr => hall1 r hr]; simp
          omega
        have hlC : l ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ l, S.β_self l⟩
        have hOut_sub : Finset.univ \ C ⊆ Finset.univ.erase l := by
          intro r hr; refine Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp hr).2 (e ▸ hlC), Finset.mem_univ r⟩
        have hOut_eq : Finset.univ \ C = Finset.univ.erase l :=
          Finset.eq_of_subset_of_card_le hOut_sub (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]; omega)
        have hsing : ∀ r : Fin 4, r ≠ l → 1 ≤ S.β l r := fun r hrl => by
          have hrOut : r ∈ Finset.univ \ C := by rw [hOut_eq]; exact Finset.mem_erase.mpr ⟨hrl, Finset.mem_univ r⟩
          have hne0 : S.β l r ≠ 0 := by simpa [C] using (Finset.mem_sdiff.mp hrOut).2
          have := hβ_nn r; omega
        have hHr1 : ∀ r : Fin 4, r ≠ l → D (P.add Q) (S.yRay r) z = 1 := fun r hrl =>
          hall1 r (by rw [hOut_eq]; exact Finset.mem_erase.mpr ⟨hrl, Finset.mem_univ r⟩)
        exact active_singleton_box hz hpos hNarrow1 hNarrow2 S hb haP1 hreachP3 hreachQ3 hHx5 l
          hact hsing (Or.inr ⟨hb2, hHr1⟩)

/-- **Section 6.1 ("Completing `b = 1` without an active triple"):**
    When `a_P = 1`, `b = 1`, and `¬ HasActiveTriple P Q S`, prove
    `Split P Q z ∨ HasConeBox P Q z (S.baseCone l)` for every `l`. -/
lemma marked_tet_b_eq_one_no_triple_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1) (haP1 : S.a P = 1)
    (hno3 : ¬ HasActiveTriple P Q S)
    (hreachP3 : ∃ σ : F.ConeIdx, 3 ≤ D P S.xRay (P.vertex σ))
    (hreachQ3 : ∃ σ : F.ConeIdx, 3 ≤ D Q S.xRay (Q.vertex σ))
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z) (l : Fin 4) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  have hb : 1 ≤ S.b := by omega
  by_cases hact : S.axisLen P l = 1 ∨ S.axisLen Q l = 1
  · -- `l` is active: either an active singleton or an active pair.
    let C : Finset (Fin 4) := Finset.univ.filter fun r => S.β l r = 0
    have hlC : l ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ l, S.β_self l⟩
    have hC_le2 : C.card ≤ 2 := by
      by_contra hge3; push Not at hge3; exact hno3 ⟨l, hact, hge3⟩
    have hβ_nn : ∀ r : Fin 4, 0 ≤ S.β l r := by
      rcases hact with h1 | h1
      · exact (S.one_step_terminal_facet P l (fun r => by rw [h1]; exact S.axisLen_pos P r) (by rw [h1]; omega)).1
      · have haQ := S.a_pos Q l
        exact (S.one_step_terminal_facet Q l (fun r => by rw [h1]; exact S.axisLen_pos Q r) (by rw [h1]; omega)).1
    by_cases hc1 : C.card = 1
    · have hsing : ∀ r : Fin 4, r ≠ l → 1 ≤ S.β l r := fun r hrl => by
        have hC_eq : C = {l} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hlC, fun x hx => by
          by_contra hne
          have h2 : 2 ≤ C.card := by
            calc 2 = ({l, x} : Finset (Fin 4)).card := (Finset.card_pair (Ne.symm hne)).symm
              _ ≤ C.card := Finset.card_le_card (by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
          omega⟩
        have hrnot : r ∉ C := by rw [hC_eq]; simp [hrl]
        have hne0 : S.β l r ≠ 0 := by simpa [C] using hrnot
        have := hβ_nn r; omega
      exact active_singleton_box hz hpos hNarrow1 hNarrow2 S hb haP1 hreachP3 hreachQ3 hHx5 l
        hact hsing (Or.inl ⟨hb1, hno3⟩)
    · -- `l` belongs to an active pair `C = {l, k}` with outsiders `i, h`.
      have hc2 : C.card = 2 := by have := Finset.card_pos.mpr ⟨l, hlC⟩; omega
      obtain ⟨k, hkC, hkl⟩ : ∃ k ∈ C, k ≠ l := by
        have hne : (C.erase l).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hlC]; omega)
        obtain ⟨k, hk⟩ := hne
        exact ⟨k, (Finset.mem_erase.mp hk).2, (Finset.mem_erase.mp hk).1⟩
      have hβk0 : S.β l k = 0 := (Finset.mem_filter.mp hkC).2
      obtain ⟨i, h, hil, hhl, hki, hkh, hih⟩ := exists_other_two hkl
      have hC_eq : C = {l, k} := (Finset.eq_of_subset_of_card_le
        (fun r hr => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl; exact hlC; exact hkC)
        (by rw [Finset.card_pair hkl.symm, hc2])).symm
      have hβi : 1 ≤ S.β l i := by
        have : i ∉ C := by rw [hC_eq]; simp [hil, hki.symm]
        have hne0 : S.β l i ≠ 0 := by simpa [C] using this
        have := hβ_nn i; omega
      have hβh : 1 ≤ S.β l h := by
        have : h ∉ C := by rw [hC_eq]; simp [hhl, hkh.symm]
        have hne0 : S.β l h ≠ 0 := by simpa [C] using this
        have := hβ_nn h; omega
      by_cases h11 : S.β l i = 1 ∧ S.β l h = 1
      · -- Both outside coefficients equal `1` → `pair_stop_one_base_ge_two` + `asym_tet_box`!
        by_cases hDP1 : S.axisLen P l = 1
        · rcases pair_stop_one_base_ge_two hNarrow1 S hb1 (Or.inl rfl) hkl.symm hil.symm hhl.symm
              hki hkh hih hDP1 hβk0 h11.1 h11.2 with hsp | haP2
          · exact Or.inl hsp
          · omega
        · have hDP2 : 2 ≤ S.axisLen P l := by have := S.axisLen_pos P l; omega
          have hDQ1 : S.axisLen Q l = 1 := hact.resolve_left hDP1
          rcases pair_stop_one_base_ge_two hNarrow1 S hb1 (Or.inr rfl) hkl.symm hil.symm hhl.symm
              hki hkh hih hDQ1 hβk0 h11.1 h11.2 with hsp | haQ2
          · exact Or.inl hsp
          · exact asym_tet_box hpos hNarrow1 S hb1 haP1 haQ2 hno3 hreachP3 hreachQ3 hHx5 l hDP2 hDQ1
      · -- Some outsider has `β ≥ 2` → `ordinaryTet` works directly!
        have hsum_β : 3 ≤ S.β l i + S.β l h := by omega
        have hno_pair11 : ∀ L : SmoothPolytopeD F,
            ¬ (S.axisLen L l = 1 ∧ ∃ m : Fin 4, m ≠ l ∧ S.β l m = 0 ∧ ∀ r, r ≠ l → r ≠ m → S.β l r = 1) := by
          intro L
          rintro ⟨_, m, hml, hβm0, hall1⟩
          have hmC : m ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hβm0⟩
          rw [hC_eq] at hmC
          have hmk : m = k := by simp [hml] at hmC; exact hmC
          subst hmk
          have := hall1 i hil hki.symm; have := hall1 h hhl hkh.symm; omega
        rcases all_four_positive_at_three hNarrow1 S hb (Or.inl rfl) hreachP3 hil hhl hkl hih hki.symm hkh.symm
            (Or.inl ⟨hb1, hno3, hno_pair11 P⟩) with hsp | hP31
        · exact Or.inl hsp
        rcases all_four_positive_at_three hNarrow1 S hb (Or.inr rfl) hreachQ3 hil hhl hkl hih hki.symm hkh.symm
            (Or.inl ⟨hb1, hno3, hno_pair11 Q⟩) with hsp | hQ31
        · exact Or.inl hsp
        right
        have hside2 : ∀ (L : SmoothPolytopeD F), (L = P ∨ L = Q) →
            ∀ ci ch ck : ℤ, (ci = 0 ∨ ci = 1) → (ch = 0 ∨ ch = 1) → (ck = 0 ∨ ck = 1) → 1 ≤ ci + ch →
            ∃ pt ∈ L.toSet, DR L S.xRay pt = 2 ∧
              DR L (S.yRay i) pt = (ci : ℝ) ∧ DR L (S.yRay h) pt = (ch : ℝ) ∧ DR L (S.yRay k) pt = (ck : ℝ) := by
          intro L hL ci ch ck hci hch hck h1
          have haL := S.a_pos L l
          have hdiff_out : ∀ r : Fin 4, 1 ≤ S.β l r → ¬ S.sameStopGroup L 1 l r := fun r hβr => by
            rintro (e | ⟨hl1, hr1, htr⟩)
            · subst e; rw [S.β_self] at hβr; omega
            · have hterm := S.one_step_terminal_facet L l
                (fun s => by rw [hl1]; exact S.axisLen_pos L s) (by rw [hl1]; omega)
              have h0 := (hterm.2.1 r).mpr ⟨hr1.trans hl1.symm, htr.symm⟩; omega
          by_cases hyl : 1 ≤ S.a L + S.b * 2 - ci - ch - ck
          · by_cases hci1 : ci = 1
            · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
                (by omega) (by omega) (by omega) (by omega) l i
                (by simp [hil.symm, hhl.symm, hkl.symm, hyl]) (by simp [hci1]) (hdiff_out i hβi)
            · have hch1 : ch = 1 := by omega
              exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
                (by omega) (by omega) (by omega) (by omega) l h
                (by simp [hil.symm, hhl.symm, hkl.symm, hyl]) (by simp [hih.symm, hch1]) (hdiff_out h hβh)
          · have hci1 : ci = 1 := by omega
            have hch1 : ch = 1 := by omega
            have hck1 : ck = 1 := by omega
            rcases exists_diff_stop_of_three_no_triple hno3 hL hb hih hki.symm hkh.symm with hdiff | hdiff
            · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
                (by omega) (by omega) (by omega) (by omega) i h
                (by simp [hci1]) (by simp [hih.symm, hch1]) hdiff
            · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
                (by omega) (by omega) (by omega) (by omega) i k
                (by simp [hci1]) (by simp [hki, hkh, hck1]) hdiff
        have hside30 : ∀ L : SmoothPolytopeD F,
            ∃ pt ∈ L.toSet, DR L S.xRay pt = 3 ∧ DR L (S.yRay i) pt = 1 ∧ DR L (S.yRay h) pt = 1 ∧ DR L (S.yRay k) pt = 0 := by
          intro L
          have haL := S.a_pos L l
          have hDL := S.axisLen_pos L l
          obtain ⟨pt, hptL, hptx, hpti, hpth, hptk⟩ :=
            (two_prescribed_masses S L hil hhl hih (by omega)).1 3 (by norm_num)
              (by have : (3 : ℤ) ≤ S.axisLen L l + S.β l i + S.β l h - 1 := by omega
                  have : (3 : ℝ) ≤ ((S.axisLen L l + S.β l i + S.β l h - 1 : ℤ) : ℝ) := by exact_mod_cast this
                  simpa using this)
          exact ⟨pt, hptL, hptx, hpti, hpth, hptk k hkl hki hkh⟩
        exact ordinary_tet_box_of_checks hpos S hb hHx5 hil hhl hkl hih hki.symm hkh.symm
          (hside2 P (Or.inl rfl)) (hside2 Q (Or.inr rfl)) (hside30 P) (hside30 Q) hP31 hQ31
  · -- `l` is NOT active (`2 ≤ S.axisLen P l ∧ 2 ≤ S.axisLen Q l`).
    have hDPl : 2 ≤ S.axisLen P l := by have := S.axisLen_pos P l; omega
    have hDQl : 2 ≤ S.axisLen Q l := by have := S.axisLen_pos Q l; omega
    -- Choose `r_pos ≠ l` preserving a positive receiver if `l` stops at `2` on `P` or `Q`.
    have hex_rpos : ∃ r_pos : Fin 4, r_pos ≠ l ∧
        ((S.axisLen P l = 2 ∨ S.axisLen Q l = 2) → 1 ≤ S.β l r_pos) := by
      by_cases h2 : S.axisLen P l = 2 ∨ S.axisLen Q l = 2
      · rcases h2 with hP2 | hQ2
        · obtain ⟨_, r, hrl, hβr⟩ := len_two_axis_receivers S P hb l hP2 hreachP3
          exact ⟨r, hrl, fun _ => hβr⟩
        · obtain ⟨_, r, hrl, hβr⟩ := len_two_axis_receivers S Q hb l hQ2 hreachQ3
          exact ⟨r, hrl, fun _ => hβr⟩
      · obtain ⟨a, _, _, hal, _, _, _, _, _⟩ := exists_other_three l
        exact ⟨a, hal, fun h => (h2 h).elim⟩
    obtain ⟨r_pos, hr_pos_ne, hr_pos_β⟩ := hex_rpos
    -- Choose `k ≠ l` avoiding `r_pos` AND hitting any active pair among `r ≠ l`!
    have hex_k : ∃ k : Fin 4, k ≠ l ∧ k ≠ r_pos ∧
        ∀ (L : SmoothPolytopeD F), (L = P ∨ L = Q) → ∀ a b : Fin 4,
          a ≠ l → b ≠ l → a ≠ b → a ≠ k → b ≠ k → ¬ (S.axisLen L a = 1 ∧ S.β a b = 0) := by
      by_cases hpair : ∃ a b : Fin 4, a ≠ l ∧ b ≠ l ∧ a ≠ b ∧
          (S.axisLen P a = 1 ∨ S.axisLen Q a = 1) ∧ S.β a b = 0
      · obtain ⟨a, b, hal, hbl, hab, hact_a, hβab⟩ := hpair
        -- Pick `k ∈ {a, b}` distinct from `r_pos`!
        have hex_k0 : ∃ k : Fin 4, (k = a ∨ k = b) ∧ k ≠ r_pos := by
          by_cases har : a = r_pos
          · exact ⟨b, Or.inr rfl, fun e => hab (har.trans e.symm)⟩
          · exact ⟨a, Or.inl rfl, har⟩
        obtain ⟨k, hkab, hkr⟩ := hex_k0
        have hkl : k ≠ l := by rcases hkab with rfl | rfl; exact hal; exact hbl
        refine ⟨k, hkl, hkr, fun L hL u v hul hvl huv huk hvk => ?_⟩
        rintro ⟨hLu1, hβuv⟩
        -- Both `{a, b}` and `{u, v}` are active pairs inside `Finset.univ.erase l` (size 3),
        -- and `k ∈ {a, b} \ {u, v}` forces `{a, b}` and `{u, v}` to share their other element → active triple!
        have hother_in : ∃ m : Fin 4, (m = a ∨ m = b) ∧ m ≠ k ∧ (m = u ∨ m = v) := by
          obtain ⟨w1, w2, hw1l, hw2l, hkw1, hkw2, hw12⟩ := exists_other_two hkl
          have hmem_pair : ∀ x : Fin 4, x ≠ l → x ≠ k → x = w1 ∨ x = w2 := fun x hxl hxk => by
            rcases fin4_exhaust_four hkl hw1l hw2l hkw1 hkw2 hw12 x with rfl | rfl | rfl | rfl
            · exact (hxl rfl).elim
            · exact (hxk rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have huw := hmem_pair u hul huk
          have hvw := hmem_pair v hvl hvk
          have hother_ab : ∃ m : Fin 4, (m = a ∨ m = b) ∧ m ≠ l ∧ m ≠ k := by
            rcases hkab with rfl | rfl
            · exact ⟨b, Or.inr rfl, hbl, hab.symm⟩
            · exact ⟨a, Or.inl rfl, hal, hab⟩
          obtain ⟨m, hmab, hml, hmk⟩ := hother_ab
          have hmw := hmem_pair m hml hmk
          rcases huw with huw | huw <;> rcases hvw with hvw | hvw
          · exact (huv (huw.trans hvw.symm)).elim
          · rcases hmw with hmw | hmw
            · exact ⟨m, hmab, hmk, Or.inl (hmw.trans huw.symm)⟩
            · exact ⟨m, hmab, hmk, Or.inr (hmw.trans hvw.symm)⟩
          · rcases hmw with hmw | hmw
            · exact ⟨m, hmab, hmk, Or.inr (hmw.trans hvw.symm)⟩
            · exact ⟨m, hmab, hmk, Or.inl (hmw.trans huw.symm)⟩
          · exact (huv (huw.trans hvw.symm)).elim
        obtain ⟨m, hmab, hmk, hmuv⟩ := hother_in
        -- By `one_step_terminal_facet`, the common element `m` has `S.β m a = S.β m b = S.β m u = S.β m v = 0`,
        -- giving at least 3 zeros (`k, u, v` are pairwise distinct)!
        have hβa_m : S.β a m = 0 := by rcases hmab with hma | hmb; rw [hma]; exact S.β_self a; rw [hmb]; exact hβab
        have hβa_k : S.β a k = 0 := by rcases hkab with hka | hkb; rw [hka]; exact S.β_self a; rw [hkb]; exact hβab
        have hβ_mk0 : S.β m k = 0 := by
          rcases hact_a with hPa1 | hQa1
          · have ht := S.one_step_terminal_facet P a (fun r => by rw [hPa1]; exact S.axisLen_pos P r) (by rw [hPa1]; omega)
            rw [(ht.2.2 m hβa_m P).2.1, hβa_k]
          · have haQ := S.a_pos Q a
            have ht := S.one_step_terminal_facet Q a (fun r => by rw [hQa1]; exact S.axisLen_pos Q r) (by rw [hQa1]; omega)
            rw [(ht.2.2 m hβa_m Q).2.1, hβa_k]
        have hβu_m : S.β u m = 0 := by rcases hmuv with hmu | hmv; rw [hmu]; exact S.β_self u; rw [hmv]; exact hβuv
        have haL := S.a_pos L u
        have htu := S.one_step_terminal_facet L u (fun r => by rw [hLu1]; exact S.axisLen_pos L r) (by rw [hLu1]; omega)
        have hcom_um := htu.2.2 m hβu_m L
        have hβ_uk : S.β u k = 0 := by rw [← hcom_um.2.1, hβ_mk0]
        have hsub : ({k, u, v} : Finset (Fin 4)) ⊆ Finset.univ.filter fun r => S.β u r = 0 := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          rcases hr with hr' | hr' | hr'
          · rw [hr']; exact hβ_uk
          · rw [hr']; exact S.β_self u
          · rw [hr']; exact hβuv
        have hcard3 : 3 ≤ (Finset.univ.filter fun r => S.β u r = 0).card := by
          calc 3 = ({k, u, v} : Finset (Fin 4)).card := by
                  rw [Finset.card_insert_of_notMem (by simp [huk.symm, hvk.symm]),
                      Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
            _ ≤ (Finset.univ.filter fun r => S.β u r = 0).card := Finset.card_le_card hsub
        have hact_u : S.axisLen P u = 1 ∨ S.axisLen Q u = 1 := by
          rcases hL with rfl | rfl; exact Or.inl hLu1; exact Or.inr hLu1
        exact hno3 ⟨u, hact_u, hcard3⟩
      · obtain ⟨k, _, hkl, _, hkr, _, _⟩ := exists_other_two hr_pos_ne
        refine ⟨k, hkl, hkr.symm, fun L hL u v hul hvl huv _ _ ⟨hLu1, hβuv⟩ => hpair ?_⟩
        exact ⟨u, v, hul, hvl, huv, by rcases hL with rfl | rfl; exact Or.inl hLu1; exact Or.inr hLu1, hβuv⟩
    obtain ⟨k, hkl, hkr_pos, hno_pair_ih⟩ := hex_k
    obtain ⟨i, h, hil, hhl, hki, hkh, hih⟩ := exists_other_two hkl
    -- `(3; 1, 1, 1)` on both `P` and `Q` (`l` does not stop at `1`).
    rcases all_four_positive_at_three hNarrow1 S hb (Or.inl rfl) hreachP3 hil hhl hkl hih hki.symm hkh.symm
        (Or.inl ⟨hb1, hno3, fun h1 => by omega⟩) with hsp | hP31
    · exact Or.inl hsp
    rcases all_four_positive_at_three hNarrow1 S hb (Or.inr rfl) hreachQ3 hil hhl hkl hih hki.symm hkh.symm
        (Or.inl ⟨hb1, hno3, fun h1 => by omega⟩) with hsp | hQ31
    · exact Or.inl hsp
    right
    have hside2 : ∀ (L : SmoothPolytopeD F), (L = P ∨ L = Q) → 2 ≤ S.axisLen L l →
        ∀ ci ch ck : ℤ, (ci = 0 ∨ ci = 1) → (ch = 0 ∨ ch = 1) → (ck = 0 ∨ ck = 1) → 1 ≤ ci + ch →
        ∃ pt ∈ L.toSet, DR L S.xRay pt = 2 ∧
          DR L (S.yRay i) pt = (ci : ℝ) ∧ DR L (S.yRay h) pt = (ch : ℝ) ∧ DR L (S.yRay k) pt = (ck : ℝ) := by
      intro L hL hDL2 ci ch ck hci hch hck h1
      have haL := S.a_pos L l
      have hdiff_l : ∀ r : Fin 4, r ≠ l → ¬ S.sameStopGroup L 1 l r := fun r hrl => by
        rintro (e | ⟨h1, _, _⟩); exact hrl e.symm; omega
      by_cases hyl : 1 ≤ S.a L + S.b * 2 - ci - ch - ck
      · by_cases hci1 : ci = 1
        · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
            (by omega) (by omega) (by omega) (by omega) l i
            (by simp [hil.symm, hhl.symm, hkl.symm, hyl]) (by simp [hci1]) (hdiff_l i hil)
        · have hch1 : ch = 1 := by omega
          exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
            (by omega) (by omega) (by omega) (by omega) l h
            (by simp [hil.symm, hhl.symm, hkl.symm, hyl]) (by simp [hih.symm, hch1]) (hdiff_l h hhl)
      · have hci1 : ci = 1 := by omega
        have hch1 : ch = 1 := by omega
        have hck1 : ck = 1 := by omega
        rcases exists_diff_stop_of_three_no_triple hno3 hL hb hih hki.symm hkh.symm with hdiff | hdiff
        · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
            (by omega) (by omega) (by omega) (by omega) i h
            (by simp [hci1]) (by simp [hih.symm, hch1]) hdiff
        · exact baseCone_height_two_of_diff S L hb l i h k hil hhl hkl hih hki.symm hkh.symm
            (by omega) (by omega) (by omega) (by omega) i k
            (by simp [hci1]) (by simp [hki, hkh, hck1]) hdiff
    -- `(3; 1, 1, 0)` on both `P` and `Q` via `two_layer_group_criterion` at `m = 1`!
    have hside30 : ∀ (L : SmoothPolytopeD F), (L = P ∨ L = Q) → 2 ≤ S.axisLen L l →
        ∃ pt ∈ L.toSet, DR L S.xRay pt = 3 ∧ DR L (S.yRay i) pt = 1 ∧ DR L (S.yRay h) pt = 1 ∧ DR L (S.yRay k) pt = 0 := by
      intro L hL hDL2
      have haL := S.a_pos L l
      let Y : Fin 4 → ℤ := fun r => if r = l then S.a L + 1 else if r = k then 0 else 1
      have hcrit := (two_layer_group_criterion S L 1 le_rfl (fun r => S.axisLen_pos L r)
        (by omega) (by omega) Y (fun r => by dsimp only [Y]; split_ifs <;> omega)
        (by rw [sum_fin4_four hil hhl hkl hih hki.symm hkh.symm, hb1]; dsimp only [Y]
            simp only [hil, hhl, hkl, hki.symm, hkh.symm, ↓reduceIte]; ring)).mpr
      have hmax_FS : ∃ pt ∈ L.toSet, (∀ r : Fin 4, Y r = 0 → DR L (S.yRay r) pt = 0) ∧ (3 : ℝ) ≤ DR L S.xRay pt := by
        by_cases hDL3 : 3 ≤ S.axisLen L l
        · refine ⟨S.purePtR L l 3, S.purePtR_mem L l (by norm_num) (by exact_mod_cast hDL3), fun r hr0 => ?_,
            by rw [S.DR_xRay_purePtR]⟩
          have hrl : r ≠ l := fun e => by rw [e] at hr0; dsimp only [Y] at hr0; simp at hr0; omega
          exact S.DR_yRay_purePtR_ne L l r hrl 3
        · have hDL_eq2 : S.axisLen L l = 2 := by omega
          have hβr : 1 ≤ S.β l r_pos := hr_pos_β (by rcases hL with rfl | rfl; exact Or.inl hDL_eq2; exact Or.inr hDL_eq2)
          obtain ⟨pt, hptL, hptx, _, _, hpt_other⟩ := S.one_step_release_step L l r_pos hβr
          refine ⟨pt, hptL, fun r hr0 => ?_, by rw [hptx, hDL_eq2]; norm_num⟩
          have hrk : r = k := by
            by_contra hne
            have hrl : r ≠ l := fun e => by rw [e] at hr0; dsimp only [Y] at hr0; simp at hr0; omega
            dsimp only [Y] at hr0; simp [hrl, hne] at hr0
          rw [hrk]; exact hpt_other k hkl hkr_pos
      have hB_ge3 : ∀ j : Fin 4, S.axisLen L j = 1 → 3 ≤ ∑ r : Fin 4, S.β j r * Y r := by
        intro j hj1
        have hterm := S.one_step_terminal_facet L j
          (fun r => by rw [hj1]; exact S.axisLen_pos L r) (by rw [hj1]; omega)
        have hβ_nn := hterm.1
        have hβjl : 1 ≤ S.β j l := by
          by_contra h0; push Not at h0
          have hβ0 : S.β j l = 0 := by have := hβ_nn l; omega
          have hlen := (hterm.2.2 l hβ0 L).2.2; omega
        have hnot_both : ¬ (S.β j i = 0 ∧ S.β j h = 0) := by
          rintro ⟨hβji, hβjh⟩
          have hci := hterm.2.2 i hβji L
          exact hno_pair_ih L hL i h hil hhl hih hki.symm hkh.symm
            ⟨hci.2.2.trans hj1, by rw [hci.2.1, hβjh]⟩
        rw [sum_fin4_four hil hhl hkl hih hki.symm hkh.symm]
        have hYl : Y l = S.a L + 1 := by simp [Y]
        have hYi : Y i = 1 := by simp [Y, hil, hki.symm]
        have hYh : Y h = 1 := by simp [Y, hhl, hkh.symm]
        have hYk : Y k = 0 := by simp [Y, hkl]
        rw [hYl, hYi, hYh, hYk]
        have := hβ_nn i; have := hβ_nn h
        by_cases hbi0 : S.β j i = 0
        · have hbh1 : 1 ≤ S.β j h := by omega
          nlinarith
        · have hbi1 : 1 ≤ S.β j i := by omega
          nlinarith
      obtain ⟨pt, hptL, hptx, hpty⟩ := hcrit ⟨
        by obtain ⟨pt, h1, h2, h3⟩ := hmax_FS; exact ⟨pt, ⟨h1, h2⟩, by push_cast; linarith⟩,
        fun j hj1 => ⟨by have := hB_ge3 j hj1; omega, fun h2 => by have := hB_ge3 j hj1; omega⟩⟩
      refine ⟨pt, hptL, by push_cast at hptx; linarith, ?_, ?_, ?_⟩
      · rw [hpty i]; simp [Y, hil, hki.symm]
      · rw [hpty h]; simp [Y, hhl, hkh.symm]
      · rw [hpty k]; simp [Y, hkl]
    exact ordinary_tet_box_of_checks hpos S hb hHx5 hil hhl hkl hih hki.symm hkh.symm
      (hside2 P (Or.inl rfl) hDPl) (hside2 Q (Or.inr rfl) hDQl)
      (hside30 P (Or.inl rfl) hDPl) (hside30 Q (Or.inr rfl) hDQl) hP31 hQ31

/-- **Master Theorem for Section 6 (`b ≥ 2` OR `b = 1` without an active triple):**
    Given `a_P = 1`, `1 ≤ b`, and `2 ≤ b ∨ ¬ HasActiveTriple P Q S`, prove
    `Split P Q z ∨ HasConeBox P Q z (S.baseCone l)`. -/
theorem marked_tet_section6_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb : 1 ≤ S.b) (haP1 : S.a P = 1)
    (hcase6 : 2 ≤ S.b ∨ ¬ HasActiveTriple P Q S) (l : Fin 4) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  rcases simplex_facet_width_ge_three hz hNarrow1 hNarrow2 S hb P (Or.inl rfl) with hsp | hreachP3
  · exact Or.inl hsp
  rcases simplex_facet_width_ge_three hz hNarrow1 hNarrow2 S hb Q (Or.inr rfl) with hsp | hreachQ3
  · exact Or.inl hsp
  rcases marked_tet_depth_ge_five hz hpos S hb with hsp | hHx5
  · exact Or.inl hsp
  by_cases hb2 : 2 ≤ S.b
  · exact marked_tet_b_ge_two_box hz hpos hNarrow1 hNarrow2 S hb2 haP1 hreachP3 hreachQ3 hHx5 l
  · have hb1 : S.b = 1 := by omega
    have hno3 : ¬ HasActiveTriple P Q S := hcase6.resolve_left hb2
    exact marked_tet_b_eq_one_no_triple_box hz hpos hNarrow1 hNarrow2 S hb1 haP1 hno3 hreachP3 hreachQ3 hHx5 l

/-! ### 6. Section 7: Marked Tetrahedra with `b = 1` and an Active Triple -/

/-- Unpack `HasActiveTriple P Q S` (with `b = 1`): either `Split P Q z` (via Eq. (6) `outside`)
    or we obtain four pairwise distinct labels `i, j, h, k` with active triple `C = {j, h, k}`
    (`S.β j h = 0, S.β j k = 0, 1 ≤ S.β j i`, stopping at `1` on `P` or `Q`) and `3 ≤ H_i`. -/
lemma active_triple_unpack {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (S : SimplexFacet F) (hb1 : S.b = 1) (h3 : HasActiveTriple P Q S) :
    Split P Q z ∨ ∃ i j h k : Fin 4,
      i ≠ j ∧ i ≠ h ∧ i ≠ k ∧ j ≠ h ∧ j ≠ k ∧ h ≠ k ∧
      (S.axisLen P j = 1 ∨ S.axisLen Q j = 1) ∧
      S.β j h = 0 ∧ S.β j k = 0 ∧ 1 ≤ S.β j i ∧
      3 ≤ D (P.add Q) (S.yRay i) z := by
  obtain ⟨j, hact, hcard3⟩ := h3
  have hb : 1 ≤ S.b := by omega
  rcases outside_target_sum_ge_three hz hpos S hb j hact with hsp | hOut3
  · exact Or.inl hsp
  · right
    set C : Finset (Fin 4) := Finset.univ.filter fun r => S.β j r = 0
    have hOut_ne : (Finset.univ \ C).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hOut3
      omega
    obtain ⟨i, hiOut⟩ := hOut_ne
    have hOut_card1 : (Finset.univ \ C).card = 1 := by
      have hsum_card : (Finset.univ \ C).card + C.card = 4 := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
      have hpos1 : 1 ≤ (Finset.univ \ C).card := Finset.card_pos.mpr ⟨i, hiOut⟩
      omega
    have hOut_eq : Finset.univ \ C = {i} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hiOut)
        (by rw [Finset.card_singleton, hOut_card1])).symm
    have hHi3 : 3 ≤ D (P.add Q) (S.yRay i) z := by
      rw [hOut_eq, Finset.sum_singleton] at hOut3; exact hOut3
    have hβ_nn : ∀ r : Fin 4, 0 ≤ S.β j r := by
      rcases hact with h1 | h1
      · have := S.a_pos P j
        exact (S.one_step_terminal_facet P j (fun r => by rw [h1]; exact S.axisLen_pos P r) (by rw [h1, hb1]; omega)).1
      · have := S.a_pos Q j
        exact (S.one_step_terminal_facet Q j (fun r => by rw [h1]; exact S.axisLen_pos Q r) (by rw [h1, hb1]; omega)).1
    have hβji_ne0 : S.β j i ≠ 0 := by simpa [C] using (Finset.mem_sdiff.mp hiOut).2
    have hβji1 : 1 ≤ S.β j i := by have := hβ_nn i; omega
    have hij : i ≠ j := fun e => hβji_ne0 (e ▸ S.β_self j)
    obtain ⟨h, k, hhj, hkj, hih, hik, hhk⟩ := exists_other_two hij
    have hmemC : ∀ r : Fin 4, r ≠ i → S.β j r = 0 := fun r hri => by
      have hr_notOut : r ∉ Finset.univ \ C := by rw [hOut_eq]; simp [hri]
      have hrC : r ∈ C := by simpa [Finset.mem_sdiff] using hr_notOut
      exact (Finset.mem_filter.mp hrC).2
    exact ⟨i, j, h, k, hij, hih, hik, hhj.symm, hkj.symm, hhk, hact,
      hmemC h hih.symm, hmemC k hik.symm, hβji1, hHi3⟩

/-- **Section 7 ("A width-two exclusion"):**
    In an active triple `C = {j, h, k}` with `b = 1`, if a side `L ∈ {P, Q}` has `a_L = 1`,
    `E_L = 1` (`S.axisLen L i = 1`), and `α_j = α_h = α_k = 1`, then `slice L (S.yRay i) 1` is a
    smooth 3-simplex bounded by `y_i = 0` and `R = 2 - y_i = 0`, so `NarrowSimplexMid L` gives `Split P Q z`. -/
lemma triple_width_two_exclusion {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hact : S.axisLen P j = 1 ∨ S.axisLen Q j = 1)
    (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi : 1 ≤ S.β j i)
    {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q)
    (haL1 : S.a L = 1) (hEL1 : S.axisLen L i = 1)
    (hαj : S.β i j = 1) (hαh : S.β i h = 1) (hαk : S.β i k = 1) :
    Split P Q z := by
  -- Common-fan invariance for `C = {j, h, k}`.
  have hcom : ∀ r : Fin 4, (r = j ∨ r = h ∨ r = k) →
      S.termRay r = S.termRay j ∧ S.β r = S.β j ∧ S.axisLen L r = S.axisLen L j := by
    have hL0 : ∃ L₀ : SmoothPolytopeD F, S.axisLen L₀ j = 1 := by
      rcases hact with h1 | h1; exact ⟨P, h1⟩; exact ⟨Q, h1⟩
    obtain ⟨L₀, h1⟩ := hL0
    have := S.a_pos L₀ j
    have hterm := S.one_step_terminal_facet L₀ j
      (fun r => by rw [h1]; exact S.axisLen_pos L₀ r) (by rw [h1, hb1]; omega)
    intro r hr
    have hβ0 : S.β j r = 0 := by
      rcases hr with hr' | hr' | hr'
      · rw [hr']; exact S.β_self j
      · rw [hr']; exact hβh
      · rw [hr']; exact hβk
    exact hterm.2.2 r hβ0 L
  -- Step 1: `D L (S.yRay i) p + D L (S.termRay i) p = 2` for all `p : Fin 4 → ℤ`.
  have hsum2 : ∀ p : Fin 4 → ℤ, D L (S.yRay i) p + D L (S.termRay i) p = 2 := by
    intro p
    have hR := S.D_termRay_eq L i p
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, S.β_self, hαj, hαh, hαk, hEL1] at hR
    have hM := S.mass_sum L p
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, haL1, hb1] at hM
    omega
  have hwidth : L.h (S.yRay i) + L.h (S.termRay i) = 2 := by
    have h0 := hsum2 0
    simp only [D, intPairing, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h0
    exact h0
  have hopp : F.ray (S.termRay i) = -F.ray (S.yRay i) := by
    ext a
    have h1 := hsum2 (Pi.single a 1)
    simp only [D, intPairing, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h1
    simp only [Pi.neg_apply]
    omega
  -- Step 2: Four lattice vertices of `slice L (S.yRay i) 1` with diagonal slacks `(D_L + β) • I_4`.
  set A : ℤ := S.axisLen L j + S.β j i
  have hDL_pos : 1 ≤ S.axisLen L j := S.axisLen_pos L j
  have hA_ge2 : 2 ≤ A := by omega
  let v0 : Fin 4 → ℤ := L.vertex (S.baseCone i)
  let v1 : Fin 4 → ℤ := L.vertex (S.topCone j) + F.edgeStep (S.topCone j) (topSlot S j i hij)
  let v2 : Fin 4 → ℤ := L.vertex (S.topCone h) + F.edgeStep (S.topCone h) (topSlot S h i hih)
  let v3 : Fin 4 → ℤ := L.vertex (S.topCone k) + F.edgeStep (S.topCone k) (topSlot S k i hik)
  let v : Fin 4 → Fin 4 → ℤ := ![v0, v1, v2, v3]
  -- Helper for `v_r` (`r ∈ {j, h, k}`).
  have hvr_props : ∀ (r : Fin 4) (hir : i ≠ r), (r = j ∨ r = h ∨ r = k) →
      let vr := L.vertex (S.topCone r) + F.edgeStep (S.topCone r) (topSlot S r i hir)
      InP L vr ∧ D L (S.yRay i) vr = 1 ∧ D L (S.termRay j) vr = 0 ∧
      D L S.xRay vr = A ∧ D L (S.yRay r) vr = A ∧
      ∀ s : Fin 4, s ≠ i → s ≠ r → D L (S.yRay s) vr = 0 := by
    intro r hir hr vr
    have hvrL : InP L vr := inP_iff.mpr (L.first_step_mem (S.topCone r) (topSlot S r i hir))
    have hvr_yi : D L (S.yRay i) vr = 1 := by
      dsimp only [vr]; rw [D_add, ← coneRays_topSlot S r i hir, D_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
    have hvr_W : D L (S.termRay j) vr = 0 := by
      dsimp only [vr]
      rw [← (hcom r hr).1]
      change D L (F.coneRays (S.topCone r) (oppIdx F (S.baseCone r) (S.xIdx r))) _ = 0
      rw [D_add, D_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      simp [(topSlot_ne_oppIdx S r i hir).symm]
    have hvr_ys : ∀ s : Fin 4, s ≠ i → s ≠ r → D L (S.yRay s) vr = 0 := fun s hsi hsr => by
      dsimp only [vr]
      rw [D_add, ← coneRays_topSlot S r s hsr, D_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      simp [topSlot_ne_of_ne S hsr hir hsi]
    have hvr_x : D L S.xRay vr = A := by
      have hW := S.D_termRay_eq L j vr
      rw [hvr_W, sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hvr_yi, S.β_self, hβh, hβk] at hW
      omega
    have hvr_yr : D L (S.yRay r) vr = A := by
      have hM := S.mass_sum L vr
      rw [hvr_x, haL1, hb1, sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hvr_yi] at hM
      rcases hr with rfl | rfl | rfl
      · rw [hvr_ys h hih.symm hjh.symm, hvr_ys k hik.symm hjk.symm] at hM; omega
      · rw [hvr_ys j hij.symm hjh, hvr_ys k hik.symm hhk.symm] at hM; omega
      · rw [hvr_ys j hij.symm hjk, hvr_ys h hih.symm hhk] at hM; omega
    exact ⟨hvrL, hvr_yi, hvr_W, hvr_x, hvr_yr, hvr_ys⟩
  -- Properties of `v0 = L.vertex (S.baseCone i)`.
  have hv0_x : D L S.xRay v0 = 0 := by dsimp only [v0]; rw [← S.coneRays_xIdx i]; exact D_tight L _ _
  have hv0_yj : D L (S.yRay j) v0 = 0 := by dsimp only [v0]; rw [← S.coneRays_yIdx i j hij.symm]; exact D_tight L _ _
  have hv0_yh : D L (S.yRay h) v0 = 0 := by dsimp only [v0]; rw [← S.coneRays_yIdx i h hih.symm]; exact D_tight L _ _
  have hv0_yk : D L (S.yRay k) v0 = 0 := by dsimp only [v0]; rw [← S.coneRays_yIdx i k hik.symm]; exact D_tight L _ _
  have hv0_yi : D L (S.yRay i) v0 = 1 := by
    have hM := S.mass_sum L v0
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hv0_x, hv0_yj, hv0_yh, hv0_yk, haL1, hb1] at hM
    omega
  have hv0_W : D L (S.termRay j) v0 = A := by
    have hW := S.D_termRay_eq L j v0
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hv0_x, hv0_yi, S.β_self, hβh, hβk] at hW
    omega
  have hv1 := hvr_props j hij (Or.inl rfl)
  have hv2 := hvr_props h hih (Or.inr (Or.inl rfl))
  have hv3 := hvr_props k hik (Or.inr (Or.inr rfl))
  let sRays : Fin 4 → F.RayIdx := ![S.termRay j, S.yRay j, S.yRay h, S.yRay k]
  have hv_diag : ∀ a b : Fin 4, D L (sRays b) (v a) = if b = a then A else 0 := by
    intro a b
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
      simp only [v, sRays, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
    · exact hv0_W
    · exact hv0_yj
    · exact hv0_yh
    · exact hv0_yk
    · exact hv1.2.2.1
    · exact hv1.2.2.2.2.1
    · exact hv1.2.2.2.2.2 h hih.symm hjh.symm
    · exact hv1.2.2.2.2.2 k hik.symm hjk.symm
    · exact hv2.2.2.1
    · exact hv2.2.2.2.2.2 j hij.symm hjh
    · exact hv2.2.2.2.2.1
    · exact hv2.2.2.2.2.2 k hik.symm hhk.symm
    · exact hv3.2.2.1
    · exact hv3.2.2.2.2.2 j hij.symm hjk
    · exact hv3.2.2.2.2.2 h hih.symm hhk
    · exact hv3.2.2.2.2.1
  have hind : AffineIndependent ℝ (fun m : Fin 4 => toReal (v m)) :=
    affineIndependent_of_simplex_slacks L sRays v A (by omega) hv_diag
  have hslice : slice L (S.yRay i) 1 = convexHull ℝ (Set.range (fun m : Fin 4 => toReal (v m))) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx_yi : DR L (S.yRay i) x = 1 := by unfold DR; have := hx.2; linarith
      have hA_pos : (0 : ℝ) < (A : ℝ) := by
        have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge2
        linarith
      have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
      let w : Fin 4 → ℝ := fun m => DR L (sRays m) x / (A : ℝ)
      have hw0 : ∀ m ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w m := fun m _ =>
        div_nonneg (mem_toSet_iff_DR.mp hx.1 (sRays m)) (le_of_lt hA_pos)
      have hW_x : DR L (S.termRay j) x = (A : ℝ) - DR L S.xRay x := by
        have hW := S.DR_termRay_eq L j x
        rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hx_yi, S.β_self, hβh, hβk] at hW
        have hA_r : (A : ℝ) = (S.axisLen L j : ℝ) + (S.β j i : ℝ) := by exact_mod_cast rfl
        push_cast at hW; linarith
      have hY_x : DR L (S.yRay j) x + DR L (S.yRay h) x + DR L (S.yRay k) x = DR L S.xRay x := by
        have hM := S.mass_sum_real L x
        rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hx_yi, haL1, hb1] at hM
        push_cast at hM; linarith
      have hw1 : ∑ m : Fin 4, w m = 1 := by
        rw [Fin.sum_univ_four]
        dsimp only [w, sRays]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← add_div, ← add_div, ← add_div]
        have hnum : DR L (S.termRay j) x + DR L (S.yRay j) x + DR L (S.yRay h) x + DR L (S.yRay k) x = (A : ℝ) := by
          linarith
        rw [hnum, div_self hA_ne]
      have hx_eq : x = ∑ m : Fin 4, w m • toReal (v m) := by
        have hv1x : D L S.xRay v1 = A := hv1.2.2.2.1
        have hv2x : D L S.xRay v2 = A := hv2.2.2.2.1
        have hv3x : D L S.xRay v3 = A := hv3.2.2.2.1
        have hv1j : D L (S.yRay j) v1 = A := hv1.2.2.2.2.1
        have hv1h : D L (S.yRay h) v1 = 0 := hv1.2.2.2.2.2 h hih.symm hjh.symm
        have hv1k : D L (S.yRay k) v1 = 0 := hv1.2.2.2.2.2 k hik.symm hjk.symm
        have hv2j : D L (S.yRay j) v2 = 0 := hv2.2.2.2.2.2 j hij.symm hjh
        have hv2h : D L (S.yRay h) v2 = A := hv2.2.2.2.2.1
        have hv2k : D L (S.yRay k) v2 = 0 := hv2.2.2.2.2.2 k hik.symm hhk.symm
        have hv3j : D L (S.yRay j) v3 = 0 := hv3.2.2.2.2.2 j hij.symm hjk
        have hv3h : D L (S.yRay h) v3 = 0 := hv3.2.2.2.2.2 h hih.symm hhk
        have hv3k : D L (S.yRay k) v3 = A := hv3.2.2.2.2.1
        refine eq_of_DR_simplex_eq S L i ?_ ?_
        · rw [DR_sum_convex Finset.univ L S.xRay w hw1, Fin.sum_univ_four]
          simp only [DR_toReal, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hv0_x, hv1x, hv2x, hv3x, Int.cast_zero, mul_zero, zero_add]
          dsimp only [w, sRays]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [div_mul_cancel₀ _ hA_ne, div_mul_cancel₀ _ hA_ne, div_mul_cancel₀ _ hA_ne]
          linarith
        · intro r hri
          rw [DR_sum_convex Finset.univ L (S.yRay r) w hw1, Fin.sum_univ_four]
          simp only [DR_toReal, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
          · exact (hri hr').elim
          · rw [hr', hv0_yj, hv1j, hv2j, hv3j]
            dsimp only [w, sRays]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Int.cast_zero, mul_zero, add_zero, zero_add]
            exact (div_mul_cancel₀ _ hA_ne).symm
          · rw [hr', hv0_yh, hv1h, hv2h, hv3h]
            dsimp only [w, sRays]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Int.cast_zero, mul_zero, add_zero, zero_add]
            exact (div_mul_cancel₀ _ hA_ne).symm
          · rw [hr', hv0_yk, hv1k, hv2k, hv3k]
            dsimp only [w, sRays]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Int.cast_zero, mul_zero, add_zero, zero_add]
            exact (div_mul_cancel₀ _ hA_ne).symm
      rw [hx_eq]
      exact (convex_convexHull ℝ _).sum_mem hw0 hw1 fun m _ => subset_convexHull ℝ _ ⟨m, rfl⟩
    · refine convexHull_min ?_ (slice_convex L (S.yRay i) 1)
      rintro _ ⟨m, rfl⟩
      dsimp only
      have hm_in : InP L (v m) ∧ D L (S.yRay i) (v m) = 1 := by
        rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
        · exact ⟨inP_iff.mpr (L.vertex_mem (S.baseCone i)), hv0_yi⟩
        · exact ⟨hv1.1, hv1.2.1⟩
        · exact ⟨hv2.1, hv2.2.1⟩
        · exact ⟨hv3.1, hv3.2.1⟩
      refine ⟨inP_iff.mp hm_in.1, ?_⟩
      have hDR : DR L (S.yRay i) (toReal (v m)) = 1 := by rw [DR_toReal, hm_in.2]; norm_num
      unfold DR at hDR; linarith
  have hN : NarrowSimplexMid L := ⟨S.yRay i, S.termRay i, v, hopp, hwidth, hind, hslice⟩
  rcases hL with rfl | rfl
  · exact hNarrow2 (Or.inl hN)
  · exact hNarrow2 (Or.inr hN)

/-- **Section 7.1 ("When the triple stops later on the unit side"):**
    Given `b = 1`, `a_P = 1`, `2 ≤ D_P`, `D_Q = 1`, `2 ≤ a_Q`, and active triple `C = {j, h, k}`
    with outsider `i`, prove `Split P Q z ∨ HasConeBox P Q z (S.baseCone l)` for every `l`. -/
lemma marked_tet_section7_1_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (haP1 : S.a P = 1) (hDP2 : 2 ≤ S.axisLen P j)
    (hDQ1 : S.axisLen Q j = 1) (haQ2 : 2 ≤ S.a Q)
    (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi : 1 ≤ S.β j i)
    (hreachP3 : ∃ σ : F.ConeIdx, 3 ≤ D P S.xRay (P.vertex σ))
    (hreachQ3 : ∃ σ : F.ConeIdx, 3 ≤ D Q S.xRay (Q.vertex σ))
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z) (l : Fin 4) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  have hb : 1 ≤ S.b := by omega
  have htermQ := S.one_step_terminal_facet Q j
    (fun r => by rw [hDQ1]; exact S.axisLen_pos Q r) (by rw [hDQ1, hb1]; omega)
  have hβ_C0 : ∀ r : Fin 4, r ≠ i → S.β j r = 0 := fun r hri => by
    rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
    · exact (hri hr').elim
    · rw [hr']; exact S.β_self j
    · rw [hr']; exact hβh
    · rw [hr']; exact hβk
  have hcom_C : ∀ (r : Fin 4), r ≠ i → ∀ L : SmoothPolytopeD F,
      S.termRay r = S.termRay j ∧ S.β r = S.β j ∧ S.axisLen L r = S.axisLen L j :=
    fun r hri L => htermQ.2.2 r (hβ_C0 r hri) L
  have hdiff_Q_ir : ∀ r : Fin 4, r ≠ i → ¬ S.sameStopGroup Q 1 i r := fun r hri => by
    rintro (e | ⟨hi1, hr1, htr⟩)
    · exact hri e.symm
    · have h0 := (htermQ.2.1 i).mpr ⟨hi1.trans hDQ1.symm, htr.trans (hcom_C r hri Q).1⟩
      omega
  by_cases hli : l = i
  · -- `l = i` (the outside vertex).
    subst l
    by_cases hEP2 : 2 ≤ S.axisLen P i
    · -- Subcase `E_P ≥ 2`: use `asymTet` shearing toward `a ∈ C` (with `1 ≤ S.β i a` if `E_P = 2`).
      right
      have hex_a : ∃ a : Fin 4, a ≠ i ∧ (S.axisLen P i = 2 → 1 ≤ S.β i a) := by
        by_cases hE2 : S.axisLen P i = 2
        · obtain ⟨_, a, hai, hβa⟩ := len_two_axis_receivers S P hb i hE2 hreachP3
          exact ⟨a, hai, fun _ => hβa⟩
        · exact ⟨j, hij.symm, fun h => (hE2 h).elim⟩
      obtain ⟨a, hai, hβa_of_2⟩ := hex_a
      obtain ⟨b, c, hbi, hci, hab, hac, hbc⟩ := exists_other_two hai
      let π := baseChartPerm S i a b c hai hbi hci hab hac hbc
      refine ⟨asymTet, π, ?_, ?_, ?_⟩
      · -- `P`-corners of `asymTet` (`1 ≤ x ≤ 3`, `ca + 1 ≤ x ≤ ca + 2`).
        intro S_sub
        refine inP_baseCone_of_slice S P i a b c hai hbi hci hab hac hbc (asymTet.pCorner S_sub) ?_
        have hc := asymTet_pCorners S_sub
        change 1 ≤ asymTet.pCorner S_sub 0 ∧ asymTet.pCorner S_sub 0 ≤ 3 ∧
          (asymTet.pCorner S_sub 1 = 0 ∨ asymTet.pCorner S_sub 1 = 1) ∧
          (asymTet.pCorner S_sub 2 = 0 ∨ asymTet.pCorner S_sub 2 = 1) ∧
          (asymTet.pCorner S_sub 3 = 0 ∨ asymTet.pCorner S_sub 3 = 1) ∧
          asymTet.pCorner S_sub 1 + 1 ≤ asymTet.pCorner S_sub 0 ∧
          asymTet.pCorner S_sub 0 ≤ asymTet.pCorner S_sub 1 + 2 at hc
        set x := asymTet.pCorner S_sub 0
        set ca := asymTet.pCorner S_sub 1
        set cb := asymTet.pCorner S_sub 2
        set cc := asymTet.pCorner S_sub 3
        rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with hx1 | hx2 | hx3
        · rw [hx1]
          exact baseCone_full_layer_slice S P hb i a b c hai hbi hci hab hac hbc
            zero_le_one le_rfl (by omega) (by omega) (by omega) (by omega)
        · rw [hx2]
          have hfull2 : ∀ r : Fin 4, 2 ≤ S.axisLen P r := fun r => by
            by_cases hri : r = i
            · subst hri; exact hEP2
            · rw [(hcom_C r hri P).2.2]; exact hDP2
          exact baseCone_full_layer_two_slice S P hb hfull2 i a b c hai hbi hci hab hac hbc
            (by omega) (by omega) (by omega) (by omega)
        · rw [hx3]
          have hca1 : ca = 1 := by omega
          let Y : Fin 4 → ℤ := fun r =>
            if r = a then ca else if r = b then cb else if r = c then cc else 4 - ca - cb - cc
          obtain ⟨pt, hptL, hptx, hpty⟩ := simplex_section_of_transfer S P 3 Y
            (fun r => by dsimp only [Y]; split_ifs <;> omega)
            (by rw [sum_fin4_four hai hbi hci hab hac hbc, haP1, hb1]; dsimp only [Y]
                simp only [hai.symm, hbi.symm, hci.symm, hab.symm, hac.symm, hbc.symm, ↓reduceIte]; ring)
            (by omega) (fun r hr_pos => by
              by_cases hri : r = i
              · -- Transfer from `i`: pure axis (if `E_P ≥ 3`) or first `a`-release (if `E_P = 2`).
                by_cases hEP3 : 3 ≤ S.axisLen P i
                · refine ⟨S.purePtR P i 3, S.purePtR_mem P i (by norm_num) (by exact_mod_cast hEP3),
                    by rw [S.DR_xRay_purePtR]; norm_num, fun s hsr => ?_⟩
                  have hsi : s ≠ i := fun e => hsr (e.trans hri.symm)
                  rw [S.DR_yRay_purePtR_ne P i s hsi 3]
                  exact_mod_cast (by dsimp only [Y]; split_ifs <;> omega : (0 : ℤ) ≤ Y s)
                · have hEP_eq2 : S.axisLen P i = 2 := by omega
                  have hβa1 : 1 ≤ S.β i a := hβa_of_2 hEP_eq2
                  obtain ⟨pt, hptL, hptx, _, hpta, hpt_o⟩ := S.one_step_release_step P i a hβa1
                  refine ⟨pt, hptL, by rw [hptx, hEP_eq2]; norm_num, fun s hsr => ?_⟩
                  have hsi : s ≠ i := fun e => hsr (e.trans hri.symm)
                  by_cases hsa : s = a
                  · subst s; rw [hpta]
                    have hβa_r : (1 : ℝ) ≤ (S.β i a : ℝ) := by exact_mod_cast hβa1
                    have h1 : 1 / (S.β i a : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβa_r
                    simp only [Y, ↓reduceIte, hca1, Int.cast_one]; exact h1
                  · rw [hpt_o s hsi hsa]
                    exact_mod_cast (by dsimp only [Y]; split_ifs <;> omega : (0 : ℤ) ≤ Y s)
              · -- Transfer from `r ∈ C`: `full_simplex_on_group_one` at `t = 3`, `y_i = 1`, pure on `r`.
                let Yr : Fin 4 → ℝ := fun s => if s = i then 1 else if s = r then 3 else 0
                obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S Q P hb j i hDQ1 hβi (t := 3)
                  (by norm_num) (by have : (3 : ℤ) ≤ S.axisLen P j + S.β j i := by omega
                                    have : (3 : ℝ) ≤ ((S.axisLen P j + S.β j i : ℤ) : ℝ) := by exact_mod_cast this
                                    simpa using this)
                  Yr (fun s => by dsimp only [Yr]; split_ifs <;> norm_num) (by simp [Yr])
                  (fun s hs hsi => by
                    have hsr : s ≠ r := fun e => hs (e ▸ hβ_C0 r hri)
                    simp [Yr, hsi, hsr])
                  (by obtain ⟨s1, s2, hs1i, hs2i, hrs1, hrs2, hs12⟩ := exists_other_two hri
                      rw [sum_fin4_four hri hs1i hs2i hrs1 hrs2 hs12, haP1, hb1]
                      dsimp only [Yr]; simp [hri, hs1i, hs2i, hrs1.symm, hrs2.symm])
                refine ⟨pt, hptL, by simpa using hptx, fun s hsr => ?_⟩
                rw [hpty s]
                by_cases hsi : s = i
                · subst s; simp only [Yr, ↓reduceIte]
                  have hYi1 : 1 ≤ Y i := by
                    dsimp only [Y]; simp only [hai.symm, hbi.symm, hci.symm, ↓reduceIte]; omega
                  exact_mod_cast hYi1
                · simp only [Yr, hsi, hsr, ↓reduceIte]
                  exact_mod_cast (by dsimp only [Y]; split_ifs <;> omega : (0 : ℤ) ≤ Y s))
          exact ⟨pt, hptL, by simpa using hptx, by rw [hpty a]; simp [Y],
            by rw [hpty b]; simp [Y, hab.symm], by rw [hpty c]; simp [Y, hac.symm, hbc.symm]⟩
      · -- `Q`-corners of `asymTet` (`0 ≤ x ≤ 2`, `ca ≤ x ≤ ca + 1`).
        intro S_sub
        refine inP_baseCone_of_slice S Q i a b c hai hbi hci hab hac hbc (asymTet.qCorner S_sub) ?_
        have hc := asymTet_qCorners S_sub
        change 0 ≤ asymTet.qCorner S_sub 0 ∧ asymTet.qCorner S_sub 0 ≤ 2 ∧
          (asymTet.qCorner S_sub 1 = 0 ∨ asymTet.qCorner S_sub 1 = 1) ∧
          (asymTet.qCorner S_sub 2 = 0 ∨ asymTet.qCorner S_sub 2 = 1) ∧
          (asymTet.qCorner S_sub 3 = 0 ∨ asymTet.qCorner S_sub 3 = 1) ∧
          asymTet.qCorner S_sub 1 ≤ asymTet.qCorner S_sub 0 ∧
          asymTet.qCorner S_sub 0 ≤ asymTet.qCorner S_sub 1 + 1 at hc
        set x := asymTet.qCorner S_sub 0
        set ca := asymTet.qCorner S_sub 1
        set cb := asymTet.qCorner S_sub 2
        set cc := asymTet.qCorner S_sub 3
        by_cases hx2 : x = 2
        · rw [hx2]
          have hca1 : ca = 1 := by omega
          exact baseCone_height_two_of_diff S Q hb i a b c hai hbi hci hab hac hbc
            (by omega) (by omega) (by omega) (by omega) i a
            (by simp [hai.symm, hbi.symm, hci.symm]; omega) (by simp [hca1]) (hdiff_Q_ir a hai)
        · exact baseCone_full_layer_slice S Q hb i a b c hai hbi hci hab hac hbc
            (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hb1]; omega)
      · exact cost_baseChartPerm S asymTet i a b c hai hbi hci hab hac hbc
          (by simpa [asymTet] using (by omega : 3 ≤ D (P.add Q) S.xRay z))
          (by simpa [asymTet] using hpos (S.yRay a))
          (by simpa [asymTet] using hpos (S.yRay b))
          (by simpa [asymTet] using hpos (S.yRay c))
    · -- Subcase `E_P = 1`: every `α_r ≥ 1` (`r ∈ C`), and width-two exclusion gives some `α_a ≥ 2`!
      have hEP1 : S.axisLen P i = 1 := by have := S.axisLen_pos P i; omega
      have htermPi := S.one_step_terminal_facet P i
        (fun r => by rw [hEP1]; exact S.axisLen_pos P r) (by rw [hEP1, haP1, hb1]; omega)
      have hα_pos : ∀ r : Fin 4, r ≠ i → 1 ≤ S.β i r := fun r hri => by
        have h0 := htermPi.1 r
        have hne : S.β i r ≠ 0 := fun e => by
          have h1 := ((htermPi.2.1 r).mp e).1
          rw [(hcom_C r hri P).2.2, hEP1] at h1; omega
        omega
      by_cases hall_α1 : S.β i j = 1 ∧ S.β i h = 1 ∧ S.β i k = 1
      · exact Or.inl (triple_width_two_exclusion hNarrow2 S hb1 hij hih hik hjh hjk hhk
          (Or.inr hDQ1) hβh hβk hβi (Or.inl rfl) haP1 hEP1 hall_α1.1 hall_α1.2.1 hall_α1.2.2)
      · right
        have hex_a : ∃ a : Fin 4, a ≠ i ∧ 2 ≤ S.β i a := by
          have := hα_pos j hij.symm; have := hα_pos h hih.symm; have := hα_pos k hik.symm
          by_cases h1 : 2 ≤ S.β i j
          · exact ⟨j, hij.symm, h1⟩
          · by_cases h2 : 2 ≤ S.β i h
            · exact ⟨h, hih.symm, h2⟩
            · exact ⟨k, hik.symm, by omega⟩
        obtain ⟨a, hai, hαa2⟩ := hex_a
        obtain ⟨b, c, hbi, hci, hab, hac, hbc⟩ := exists_other_two hai
        have hαb1 : 1 ≤ S.β i b := hα_pos b hbi
        have hαc1 : 1 ≤ S.β i c := hα_pos c hci
        -- Height 2 on `P` (`2 ≤ D_P` on all `C`).
        have hP2 : ∀ ca cb cc : ℤ, (ca = 0 ∨ ca = 1) → (cb = 0 ∨ cb = 1) → (cc = 0 ∨ cc = 1) → 1 ≤ ca + cb →
            ∃ pt ∈ P.toSet, DR P S.xRay pt = 2 ∧
              DR P (S.yRay a) pt = (ca : ℝ) ∧ DR P (S.yRay b) pt = (cb : ℝ) ∧ DR P (S.yRay c) pt = (cc : ℝ) := by
          intro ca cb cc hca hcb hcc h1
          have hdiff_P : ∀ r s : Fin 4, r ≠ s → r ≠ i → ¬ S.sameStopGroup P 1 r s := fun r s hrs hri => by
            rintro (e | ⟨h1, _, _⟩); exact hrs e; rw [(hcom_C r hri P).2.2] at h1; omega
          by_cases hyi : 1 ≤ S.a P + S.b * 2 - ca - cb - cc
          · by_cases hca1 : ca = 1
            · exact baseCone_height_two_of_diff S P hb i a b c hai hbi hci hab hac hbc
                (by omega) (by omega) (by omega) (by omega) a i
                (by simp [hca1]) (by simp [hai.symm, hbi.symm, hci.symm, hyi]) (hdiff_P a i hai hai)
            · have hcb1 : cb = 1 := by omega
              exact baseCone_height_two_of_diff S P hb i a b c hai hbi hci hab hac hbc
                (by omega) (by omega) (by omega) (by omega) b i
                (by simp [hab.symm, hcb1]) (by simp [hai.symm, hbi.symm, hci.symm, hyi]) (hdiff_P b i hbi hbi)
          · have hca1 : ca = 1 := by omega
            have hcb1 : cb = 1 := by omega
            exact baseCone_height_two_of_diff S P hb i a b c hai hbi hci hab hac hbc
              (by omega) (by omega) (by omega) (by omega) a b
              (by simp [hca1]) (by simp [hab.symm, hcb1]) (hdiff_P a b hab hai)
        -- Height 2 on `Q` (`a_Q ≥ 2`, so `y_i ≥ 1` always).
        have hQ2 : ∀ ca cb cc : ℤ, (ca = 0 ∨ ca = 1) → (cb = 0 ∨ cb = 1) → (cc = 0 ∨ cc = 1) → 1 ≤ ca + cb →
            ∃ pt ∈ Q.toSet, DR Q S.xRay pt = 2 ∧
              DR Q (S.yRay a) pt = (ca : ℝ) ∧ DR Q (S.yRay b) pt = (cb : ℝ) ∧ DR Q (S.yRay c) pt = (cc : ℝ) := by
          intro ca cb cc hca hcb hcc h1
          by_cases hca1 : ca = 1
          · exact baseCone_height_two_of_diff S Q hb i a b c hai hbi hci hab hac hbc
              (by omega) (by omega) (by omega) (by omega) i a
              (by simp [hai.symm, hbi.symm, hci.symm]; omega) (by simp [hca1]) (hdiff_Q_ir a hai)
          · have hcb1 : cb = 1 := by omega
            exact baseCone_height_two_of_diff S Q hb i a b c hai hbi hci hab hac hbc
              (by omega) (by omega) (by omega) (by omega) i b
              (by simp [hai.symm, hbi.symm, hci.symm]; omega) (by simp [hab.symm, hcb1]) (hdiff_Q_ir b hbi)
        -- `(3; 1, 1, 0)` on `P` and `Q` via `two_prescribed_masses` (`E_L + α_a + α_b - 1 ≥ 3`).
        have h30 : ∀ L : SmoothPolytopeD F,
            ∃ pt ∈ L.toSet, DR L S.xRay pt = 3 ∧
              DR L (S.yRay a) pt = 1 ∧ DR L (S.yRay b) pt = 1 ∧ DR L (S.yRay c) pt = 0 := fun L => by
          have haL := S.a_pos L i
          have hEL := S.axisLen_pos L i
          obtain ⟨pt, hptL, hptx, hpta, hptb, hpto⟩ :=
            (two_prescribed_masses S L hai hbi hab (by omega)).1 3 (by norm_num)
              (by have : (3 : ℤ) ≤ S.axisLen L i + S.β i a + S.β i b - 1 := by omega
                  have : (3 : ℝ) ≤ ((S.axisLen L i + S.β i a + S.β i b - 1 : ℤ) : ℝ) := by exact_mod_cast this
                  simpa using this)
          exact ⟨pt, hptL, hptx, hpta, hptb, hpto c hci hac.symm hbc.symm⟩
        -- `(3; 1, 1, 1)` on `P` via `two_layer_group_criterion` (`m = 1`, only `i` stops at `1`, budget ≥ 4).
        have hP31 : ∃ pt ∈ P.toSet, DR P S.xRay pt = 3 ∧
            DR P (S.yRay a) pt = 1 ∧ DR P (S.yRay b) pt = 1 ∧ DR P (S.yRay c) pt = 1 := by
          let Y : Fin 4 → ℤ := fun _ => 1
          have hcrit := (two_layer_group_criterion S P 1 le_rfl (fun r => S.axisLen_pos P r)
            (by omega) (by omega) Y (fun _ => zero_le_one)
            (by rw [sum_fin4_four hai hbi hci hab hac hbc, haP1, hb1]; dsimp only [Y]; ring)).mpr
          obtain ⟨σ, hσ3⟩ := hreachP3
          obtain ⟨pt, hptL, hptx, hpty⟩ := hcrit ⟨
            ⟨toReal (P.vertex σ), ⟨P.vertex_mem σ, fun _ h0 => by dsimp only [Y] at h0; omega⟩,
              by rw [DR_toReal]; have : (3 : ℝ) ≤ (D P S.xRay (P.vertex σ) : ℝ) := by exact_mod_cast hσ3
                 push_cast; linarith⟩,
            fun r hr1 => by
              have hri : r = i := by
                by_contra hne; rw [(hcom_C r hne P).2.2] at hr1; omega
              subst r
              have hB : 4 ≤ ∑ s : Fin 4, S.β i s * Y s := by
                rw [sum_fin4_four hai hbi hci hab hac hbc, S.β_self]; dsimp only [Y]; omega
              exact ⟨by omega, fun h2 => by omega⟩⟩
          exact ⟨pt, hptL, by push_cast at hptx; linarith, by rw [hpty a]; simp [Y],
            by rw [hpty b]; simp [Y], by rw [hpty c]; simp [Y]⟩
        -- `(3; 1, 1, 1)` on `Q` via `two_layer_group_criterion` + `smooth_twoface_turning` in `β = 1, a_Q = 2`!
        have hQ31 : ∃ pt ∈ Q.toSet, DR Q S.xRay pt = 3 ∧
            DR Q (S.yRay a) pt = 1 ∧ DR Q (S.yRay b) pt = 1 ∧ DR Q (S.yRay c) pt = 1 := by
          let Y : Fin 4 → ℤ := fun r => if r = i then S.a Q else 1
          have hY_pos : ∀ r : Fin 4, 1 ≤ Y r := fun r => by dsimp only [Y]; split_ifs <;> omega
          have hcrit := (two_layer_group_criterion S Q 1 le_rfl (fun r => S.axisLen_pos Q r)
            (by omega) (by omega) Y (fun r => by have := hY_pos r; omega)
            (by rw [sum_fin4_four hai hbi hci hab hac hbc, hb1]; dsimp only [Y]
                simp only [hai, hbi, hci, ↓reduceIte]; ring)).mpr
          obtain ⟨σ, hσ3⟩ := hreachQ3
          obtain ⟨pt, hptL, hptx, hpty⟩ := hcrit ⟨
            ⟨toReal (Q.vertex σ), ⟨Q.vertex_mem σ, fun r h0 => by have := hY_pos r; omega⟩,
              by rw [DR_toReal]; have : (3 : ℝ) ≤ (D Q S.xRay (Q.vertex σ) : ℝ) := by exact_mod_cast hσ3
                 push_cast; linarith⟩,
            fun r hr1 => by
              by_cases hri : r = i
              · subst r
                have hB : 4 ≤ ∑ s : Fin 4, S.β i s * Y s := by
                  rw [sum_fin4_four hai hbi hci hab hac hbc, S.β_self]
                  dsimp only [Y]; simp only [hai, hbi, hci, ↓reduceIte]; omega
                exact ⟨by omega, fun h2 => by omega⟩
              · have hB_eq : ∑ s : Fin 4, S.β r s * Y s = S.β j i * S.a Q := by
                  rw [(hcom_C r hri Q).2.1, sum_fin4_four hai hbi hci hab hac hbc,
                      hβ_C0 a hai, hβ_C0 b hbi, hβ_C0 c hci]
                  dsimp only [Y]; simp only [↓reduceIte]; ring
                refine ⟨by rw [hB_eq]; nlinarith, fun hB2 => ?_⟩
                rw [hB_eq] at hB2
                have hβ1 : S.β j i = 1 := by nlinarith
                have haQ_eq2 : S.a Q = 2 := by nlinarith
                -- Equality case `β = 1, a_Q = 2`: `smooth_twoface_turning` on `{y_b = y_c = 0}`!
                have hEQ_pos : 1 ≤ S.axisLen Q i := S.axisLen_pos Q i
                have hturn_form : ∀ pt : Fin 4 → ℝ, DR Q (S.yRay b) pt = 0 → DR Q (S.yRay c) pt = 0 →
                    DR Q (S.termRay i) pt = ((2 + S.axisLen Q i : ℤ) : ℝ) +
                      ((S.β i a - 1 : ℤ) : ℝ) * DR Q (S.yRay a) pt - DR Q (S.yRay i) pt := by
                  intro pt hptb hptc
                  have hR := S.DR_termRay_eq Q i pt
                  rw [sum_fin4_four hai hbi hci hab hac hbc, S.β_self, hptb, hptc] at hR
                  have hM := S.mass_sum_real Q pt
                  rw [sum_fin4_four hai hbi hci hab hac hbc, hptb, hptc, haQ_eq2, hb1] at hM
                  push_cast at hR hM ⊢; linarith
                have hreach_v3 : ∃ pt_hi ∈ Q.toSet,
                    DR Q (S.yRay b) pt_hi = 0 ∧ DR Q (S.yRay c) pt_hi = 0 ∧ (3 : ℝ) ≤ DR Q (S.yRay a) pt_hi := by
                  refine ⟨toReal (Q.vertex (S.topCone a)), Q.vertex_mem (S.topCone a),
                    by rw [DR_toReal, S.D_yRay_topCone_ne Q a b hab.symm, Int.cast_zero],
                    by rw [DR_toReal, S.D_yRay_topCone_ne Q a c hac.symm, Int.cast_zero], ?_⟩
                  rw [DR_toReal, S.D_yRay_topCone_self, haQ_eq2, hb1, (hcom_C a hai Q).2.2, hDQ1]
                  norm_num
                obtain ⟨pt_t, hpt_tL, hpt_tb, hpt_tc, hpt_ta, hpt_ti⟩ :=
                  smooth_twoface_turning Q (S.yRay b) (S.yRay c) (S.yRay i) (S.yRay a) (S.termRay i)
                    (S.topCone i) (topSlot S i b hbi) (topSlot S i c hci)
                    (oppIdx F (S.baseCone i) (S.xIdx i)) (topSlot S i a hai)
                    (topSlot_ne_of_ne S hbi hci hbc) (topSlot_ne_oppIdx S i b hbi)
                    (topSlot_ne_of_ne S hbi hai hab.symm) (topSlot_ne_oppIdx S i c hci)
                    (topSlot_ne_of_ne S hci hai hac.symm) (topSlot_ne_oppIdx S i a hai).symm
                    (coneRays_topSlot S i b hbi) (coneRays_topSlot S i c hci) rfl
                    (coneRays_topSlot S i a hai) (2 + S.axisLen Q i) (S.β i a - 1) hturn_form 3
                    (by omega) hreach_v3
                have hpt_tx : DR Q S.xRay pt_t = DR Q (S.yRay i) pt_t + 1 := by
                  have hM := S.mass_sum_real Q pt_t
                  rw [sum_fin4_four hai hbi hci hab hac hbc, hpt_tb, hpt_tc, hpt_ta, haQ_eq2, hb1] at hM
                  push_cast at hM; linarith
                have hpt_tW : DR Q (S.termRay r) pt_t = 0 := by
                  rw [(hcom_C r hri Q).1, S.DR_termRay_eq Q j pt_t,
                      sum_fin4_four hai hbi hci hab hac hbc, hβ_C0 a hai, hβ_C0 b hbi, hβ_C0 c hci,
                      hDQ1, hβ1, hpt_tx]
                  push_cast; linarith
                have hαa_r : (2 : ℝ) ≤ (S.β i a : ℝ) := by exact_mod_cast hαa2
                have hEQ_r : (1 : ℝ) ≤ (S.axisLen Q i : ℝ) := by exact_mod_cast hEQ_pos
                push_cast at hpt_ti
                exact ⟨pt_t, ⟨hpt_tL, fun s h0 => by have := hY_pos s; omega⟩, hpt_tW,
                  by push_cast; linarith⟩⟩
          exact ⟨pt, hptL, by push_cast at hptx; linarith, by rw [hpty a]; simp [Y, hai],
            by rw [hpty b]; simp [Y, hbi], by rw [hpty c]; simp [Y, hci]⟩
        exact ordinary_tet_box_of_checks hpos S hb hHx5 hai hbi hci hab hac hbc hP2 hQ2 (h30 P) (h30 Q) hP31 hQ31
  · -- `l ∈ C = {j, h, k}`: use `asymTet` shearing toward `i`!
    right
    have hil : i ≠ l := Ne.symm hli
    obtain ⟨a, b, hal, hbl, hia, hib, hab⟩ := exists_other_two hil
    let π := baseChartPerm S l i a b hil hal hbl hia hib hab
    have hβa : S.β j a = 0 := hβ_C0 a hia.symm
    have hβb : S.β j b = 0 := hβ_C0 b hib.symm
    have hβl : S.β j l = 0 := hβ_C0 l hli
    refine ⟨asymTet, π, ?_, ?_, ?_⟩
    · -- `P`-corners of `asymTet`: `ci = 0 → x ∈ {1, 2} ≤ D_P`; `ci = 1 → x ∈ {2, 3} ≤ D_P + β`.
      intro S_sub
      refine inP_baseCone_of_slice S P l i a b hil hal hbl hia hib hab (asymTet.pCorner S_sub) ?_
      have hc := asymTet_pCorners S_sub
      change 1 ≤ asymTet.pCorner S_sub 0 ∧ asymTet.pCorner S_sub 0 ≤ 3 ∧
        (asymTet.pCorner S_sub 1 = 0 ∨ asymTet.pCorner S_sub 1 = 1) ∧
        (asymTet.pCorner S_sub 2 = 0 ∨ asymTet.pCorner S_sub 2 = 1) ∧
        (asymTet.pCorner S_sub 3 = 0 ∨ asymTet.pCorner S_sub 3 = 1) ∧
        asymTet.pCorner S_sub 1 + 1 ≤ asymTet.pCorner S_sub 0 ∧
        asymTet.pCorner S_sub 0 ≤ asymTet.pCorner S_sub 1 + 2 at hc
      set x := asymTet.pCorner S_sub 0
      set ci := asymTet.pCorner S_sub 1
      set ca := asymTet.pCorner S_sub 2
      set cb := asymTet.pCorner S_sub 3
      let Y : Fin 4 → ℝ := fun r =>
        if r = i then (ci : ℝ) else if r = a then (ca : ℝ) else if r = b then (cb : ℝ)
        else ((1 + x - ci - ca - cb : ℤ) : ℝ)
      have hY0 : ∀ r : Fin 4, 0 ≤ Y r := fun r => by
        dsimp only [Y]; split_ifs
        · exact_mod_cast (by omega : (0 : ℤ) ≤ ci)
        · exact_mod_cast (by omega : (0 : ℤ) ≤ ca)
        · exact_mod_cast (by omega : (0 : ℤ) ≤ cb)
        · exact_mod_cast (by omega : (0 : ℤ) ≤ 1 + x - ci - ca - cb)
      have hYsum : ∑ r : Fin 4, Y r = (S.a P : ℝ) + (S.b : ℝ) * (x : ℝ) := by
        rw [sum_fin4_four hil hal hbl hia hib hab, haP1, hb1]; dsimp only [Y]
        simp only [hil.symm, hal.symm, hbl.symm, hia.symm, hib.symm, hab.symm, ↓reduceIte]
        push_cast; ring
      have hci01 : ci = 0 ∨ ci = 1 := hc.2.2.1
      rcases hci01 with hci0 | hci1
      · obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_zero S Q P hb j hDQ1 (t := (x : ℝ))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ x)) (by exact_mod_cast (by omega : x ≤ S.axisLen P j))
          Y hY0 (fun r hr => by
            have hri : r = i := by by_contra hne; exact hr (hβ_C0 r hne)
            subst hri; simp [Y, hci0]) hYsum
        exact ⟨pt, hptL, hptx, by rw [hpty i]; simp [Y], by rw [hpty a]; simp [Y, hia.symm],
          by rw [hpty b]; simp [Y, hib.symm, hab.symm]⟩
      · obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S Q P hb j i hDQ1 hβi (t := (x : ℝ))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ x))
          (by have : x ≤ S.axisLen P j + S.β j i := by omega
              have : (x : ℝ) ≤ ((S.axisLen P j + S.β j i : ℤ) : ℝ) := by exact_mod_cast this
              simpa using this)
          Y hY0 (by simp [Y, hci1]) (fun r hr hri => (hr (hβ_C0 r hri)).elim) hYsum
        exact ⟨pt, hptL, hptx, by rw [hpty i]; simp [Y], by rw [hpty a]; simp [Y, hia.symm],
          by rw [hpty b]; simp [Y, hib.symm, hab.symm]⟩
    · -- `Q`-corners of `asymTet`: `ci = 0 → x ∈ {0, 1} = D_Q`; `ci = 1 → x ∈ {1, 2} ≤ D_Q + β`.
      intro S_sub
      refine inP_baseCone_of_slice S Q l i a b hil hal hbl hia hib hab (asymTet.qCorner S_sub) ?_
      have hc := asymTet_qCorners S_sub
      change 0 ≤ asymTet.qCorner S_sub 0 ∧ asymTet.qCorner S_sub 0 ≤ 2 ∧
        (asymTet.qCorner S_sub 1 = 0 ∨ asymTet.qCorner S_sub 1 = 1) ∧
        (asymTet.qCorner S_sub 2 = 0 ∨ asymTet.qCorner S_sub 2 = 1) ∧
        (asymTet.qCorner S_sub 3 = 0 ∨ asymTet.qCorner S_sub 3 = 1) ∧
        asymTet.qCorner S_sub 1 ≤ asymTet.qCorner S_sub 0 ∧
        asymTet.qCorner S_sub 0 ≤ asymTet.qCorner S_sub 1 + 1 at hc
      set x := asymTet.qCorner S_sub 0
      set ci := asymTet.qCorner S_sub 1
      set ca := asymTet.qCorner S_sub 2
      set cb := asymTet.qCorner S_sub 3
      let Y : Fin 4 → ℝ := fun r =>
        if r = i then (ci : ℝ) else if r = a then (ca : ℝ) else if r = b then (cb : ℝ)
        else ((S.a Q + x - ci - ca - cb : ℤ) : ℝ)
      have hY0 : ∀ r : Fin 4, 0 ≤ Y r := fun r => by
        dsimp only [Y]; split_ifs
        · exact_mod_cast (by omega : (0 : ℤ) ≤ ci)
        · exact_mod_cast (by omega : (0 : ℤ) ≤ ca)
        · exact_mod_cast (by omega : (0 : ℤ) ≤ cb)
        · exact_mod_cast (by omega : (0 : ℤ) ≤ S.a Q + x - ci - ca - cb)
      have hYsum : ∑ r : Fin 4, Y r = (S.a Q : ℝ) + (S.b : ℝ) * (x : ℝ) := by
        rw [sum_fin4_four hil hal hbl hia hib hab, hb1]; dsimp only [Y]
        simp only [hil.symm, hal.symm, hbl.symm, hia.symm, hib.symm, hab.symm, ↓reduceIte]
        push_cast; ring
      have hci01 : ci = 0 ∨ ci = 1 := hc.2.2.1
      rcases hci01 with hci0 | hci1
      · obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_zero S Q Q hb j hDQ1 (t := (x : ℝ))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ x)) (by exact_mod_cast (by omega : x ≤ S.axisLen Q j))
          Y hY0 (fun r hr => by
            have hri : r = i := by by_contra hne; exact hr (hβ_C0 r hne)
            subst hri; simp [Y, hci0]) hYsum
        exact ⟨pt, hptL, hptx, by rw [hpty i]; simp [Y], by rw [hpty a]; simp [Y, hia.symm],
          by rw [hpty b]; simp [Y, hib.symm, hab.symm]⟩
      · obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S Q Q hb j i hDQ1 hβi (t := (x : ℝ))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ x))
          (by have : x ≤ S.axisLen Q j + S.β j i := by omega
              have : (x : ℝ) ≤ ((S.axisLen Q j + S.β j i : ℤ) : ℝ) := by exact_mod_cast this
              simpa using this)
          Y hY0 (by simp [Y, hci1]) (fun r hr hri => (hr (hβ_C0 r hri)).elim) hYsum
        exact ⟨pt, hptL, hptx, by rw [hpty i]; simp [Y], by rw [hpty a]; simp [Y, hia.symm],
          by rw [hpty b]; simp [Y, hib.symm, hab.symm]⟩
    · exact cost_baseChartPerm S asymTet l i a b hil hal hbl hia hib hab
        (by simpa [asymTet] using (by omega : 3 ≤ D (P.add Q) S.xRay z))
        (by simpa [asymTet] using hpos (S.yRay i))
        (by simpa [asymTet] using hpos (S.yRay a))
        (by simpa [asymTet] using hpos (S.yRay b))

/-- **Section 7.2 opening (`β ≥ 2`):**
    When `b = 1`, `a_P = 1`, and active triple `C = {j, h, k}` stops at `D_P = 1`, either
    `Split P Q z` (via `TetNarrowSumTwo P` when `β = 1`) or `2 ≤ S.β j i`. -/
lemma triple_beta_ge_two_of_unit_stop {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1) (haP1 : S.a P = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi : 1 ≤ S.β j i) :
    Split P Q z ∨ 2 ≤ S.β j i := by
  by_cases hβ2 : 2 ≤ S.β j i
  · exact Or.inr hβ2
  · left
    have hβ1 : S.β j i = 1 := by omega
    have htermP := S.one_step_terminal_facet P j
      (fun r => by rw [hDP1]; exact S.axisLen_pos P r) (by rw [hDP1, haP1, hb1]; omega)
    have hray_h : S.termRay h = S.termRay j := ((htermP.2.1 h).mp hβh).2
    have hne_yh : S.termRay j ≠ S.yRay h := fun e =>
      oppRay_ne_coneRays F (S.baseCone j) (S.xIdx j) (S.basePerm j h)
        (by rw [S.coneRays_yIdx j h hjh.symm, ← e]; rfl)
    have hne_yk : S.termRay j ≠ S.yRay k := fun e =>
      oppRay_ne_coneRays F (S.baseCone j) (S.xIdx j) (S.basePerm j k)
        (by rw [S.coneRays_yIdx j k hjk.symm, ← e]; rfl)
    have hne_yj : S.termRay j ≠ S.yRay j := fun e =>
      oppRay_ne_coneRays F (S.baseCone h) (S.xIdx h) (S.basePerm h j)
        (by rw [S.coneRays_yIdx h j hjh, ← e, ← hray_h]; rfl)
    have hne_jh : S.yRay j ≠ S.yRay h := fun e => hjh (S.yRay_injective e)
    have hne_jk : S.yRay j ≠ S.yRay k := fun e => hjk (S.yRay_injective e)
    have hne_hk : S.yRay h ≠ S.yRay k := fun e => hhk (S.yRay_injective e)
    refine hNarrow1 (Or.inl ⟨{S.termRay j, S.yRay j, S.yRay h, S.yRay k}, ?_, fun p => ?_⟩)
    · rw [Finset.card_insert_of_notMem (by simp [hne_yj, hne_yh, hne_yk]),
          Finset.card_insert_of_notMem (by simp [hne_jh, hne_jk]),
          Finset.card_insert_of_notMem (by simp [hne_hk]), Finset.card_singleton]
      omega
    · rw [Finset.sum_insert (by simp [hne_yj, hne_yh, hne_yk]),
          Finset.sum_insert (by simp [hne_jh, hne_jk]),
          Finset.sum_insert (by simp [hne_hk]), Finset.sum_singleton]
      have hW := S.D_termRay_eq P j p
      rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, S.β_self, hβh, hβk, hβ1, hDP1] at hW
      have hM := S.mass_sum P p
      rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, haP1, hb1] at hM
      omega

/-- **Section 7.2 (`y_i = 2` full section through `x = 4`):**
    When `b = 1`, `C = {j, h, k}` stops at `1` on `P`, and `2 ≤ β`, on EVERY polytope `L` on `F`,
    every nonnegative distribution on `C` with `y_i = 2` occurs throughout `1 ≤ t ≤ 4`. -/
lemma triple_y_i_eq_two_section {F : SmoothFanD 4} (S : SimplexFacet F) (P L : SmoothPolytopeD F)
    (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    {t : ℝ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (Y : Fin 4 → ℝ) (hY0 : ∀ r, 0 ≤ Y r) (hYi : Y i = 2)
    (hYsum : ∑ r : Fin 4, Y r = (S.a L : ℝ) + t) :
    ∃ pt ∈ L.toSet, DR L S.xRay pt = t ∧ ∀ r : Fin 4, DR L (S.yRay r) pt = Y r := by
  have hb : 1 ≤ S.b := by omega
  have haP := S.a_pos P j
  have haL := S.a_pos L j
  have htermP := S.one_step_terminal_facet P j
    (fun r => by rw [hDP1]; exact S.axisLen_pos P r) (by rw [hDP1, hb1]; omega)
  have hcom_C : ∀ r : Fin 4, (r = j ∨ r = h ∨ r = k) →
      S.termRay r = S.termRay j ∧ S.β r = S.β j ∧ S.axisLen L r = S.axisLen L j := fun r hr => by
    have hβ0 : S.β j r = 0 := by
      rcases hr with hr' | hr' | hr'
      · rw [hr']; exact S.β_self j
      · rw [hr']; exact hβh
      · rw [hr']; exact hβk
    exact htermP.2.2 r hβ0 L
  -- For each `r ∈ {j, h, k}`, construct `q_r ∈ L.toSet` at `x = t, y_i = 2, y_r = a_L + t - 2`, others `0`.
  have hq_ex : ∀ (r s1 s2 : Fin 4), (r = j ∨ r = h ∨ r = k) →
      i ≠ r → s1 ≠ r → s2 ≠ r → i ≠ s1 → i ≠ s2 → s1 ≠ s2 →
      ∃ q ∈ L.toSet, DR L S.xRay q = t ∧ DR L (S.yRay i) q = 2 ∧
        DR L (S.yRay r) q = (S.a L : ℝ) + t - 2 ∧
        DR L (S.yRay s1) q = 0 ∧ DR L (S.yRay s2) q = 0 := by
    intro r s1 s2 hr hir hs1r hs2r his1 his2 hs12
    -- Low point at `x = 1, y_i = 2, y_{s1} = y_{s2} = 0`.
    obtain ⟨pt_lo, hloL, hlox, hloi, hlos1, hlos2⟩ :=
      baseCone_full_layer_slice S L hb r i s1 s2 hir hs1r hs2r his1 his2 hs12
        zero_le_one le_rfl (by omega : (0 : ℤ) ≤ 2) le_rfl le_rfl (by rw [hb1]; omega)
    -- High point at `y_{s1} = y_{s2} = 0, y_i = 2, x ≥ 4` via `smooth_twoface_turning` at `S.topCone r`.
    have hDL_pos : 1 ≤ S.axisLen L j := S.axisLen_pos L j
    have hEL_pos : 1 ≤ S.axisLen L i := S.axisLen_pos L i
    have hturn_form : ∀ pt : Fin 4 → ℝ, DR L (S.yRay s1) pt = 0 → DR L (S.yRay s2) pt = 0 →
        DR L (S.termRay r) pt = (S.axisLen L j : ℝ) + (S.β j i : ℝ) * DR L (S.yRay i) pt - DR L S.xRay pt := by
      intro pt hs10 hs20
      rw [S.DR_termRay_eq L r pt, (hcom_C r hr).2.1, (hcom_C r hr).2.2,
          sum_fin4_four hir hs1r hs2r his1 his2 hs12, hs10, hs20]
      have hβr0 : S.β j r = 0 := by
        rcases hr with hr' | hr' | hr'
        · rw [hr']; exact S.β_self j
        · rw [hr']; exact hβh
        · rw [hr']; exact hβk
      rw [hβr0]; push_cast; ring
    have hreach2 : ∃ pt_hi ∈ L.toSet,
        DR L (S.yRay s1) pt_hi = 0 ∧ DR L (S.yRay s2) pt_hi = 0 ∧ (2 : ℝ) ≤ DR L (S.yRay i) pt_hi := by
      refine ⟨toReal (L.vertex (S.topCone i)), L.vertex_mem (S.topCone i),
        by rw [DR_toReal, S.D_yRay_topCone_ne L i s1 his1.symm, Int.cast_zero],
        by rw [DR_toReal, S.D_yRay_topCone_ne L i s2 his2.symm, Int.cast_zero], ?_⟩
      rw [DR_toReal, S.D_yRay_topCone_self, hb1]
      exact_mod_cast (by omega : (2 : ℤ) ≤ S.a L + 1 * S.axisLen L i)
    obtain ⟨pt_hi, hhiL, hhis1, hhis2, hhii, hhix⟩ :=
      smooth_twoface_turning L (S.yRay s1) (S.yRay s2) S.xRay (S.yRay i) (S.termRay r)
        (S.topCone r) (topSlot S r s1 hs1r) (topSlot S r s2 hs2r)
        (oppIdx F (S.baseCone r) (S.xIdx r)) (topSlot S r i hir)
        (topSlot_ne_of_ne S hs1r hs2r hs12) (topSlot_ne_oppIdx S r s1 hs1r)
        (topSlot_ne_of_ne S hs1r hir his1.symm) (topSlot_ne_oppIdx S r s2 hs2r)
        (topSlot_ne_of_ne S hs2r hir his2.symm) (topSlot_ne_oppIdx S r i hir).symm
        (coneRays_topSlot S r s1 hs1r) (coneRays_topSlot S r s2 hs2r) rfl
        (coneRays_topSlot S r i hir) (S.axisLen L j) (S.β j i) hturn_form 2 (by omega) hreach2
    have hx_hi4 : (4 : ℝ) ≤ DR L S.xRay pt_hi := by
      have hDL_r : (1 : ℝ) ≤ (S.axisLen L j : ℝ) := by exact_mod_cast hDL_pos
      have hβ_r : (2 : ℝ) ≤ (S.β j i : ℝ) := by exact_mod_cast hβi2
      push_cast at hhix; linarith
    -- Interpolate `pt_lo` (`x = 1`) and `pt_hi` (`x ≥ 4`) to hit `x = t ∈ [1, 4]`.
    set x_hi := DR L S.xRay pt_hi
    have hden_pos : (0 : ℝ) < x_hi - 1 := by linarith
    let lam : ℝ := (t - 1) / (x_hi - 1)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    let q : Fin 4 → ℝ := (1 - lam) • pt_lo + lam • pt_hi
    have hqL : q ∈ L.toSet := L.convex_toSet hloL hhiL (by linarith) hlam0 (by ring)
    have hqx : DR L S.xRay q = t := by
      dsimp only [q]; rw [DR_convex_comb L _ (by ring), hlox]; push_cast
      dsimp only [lam, x_hi]
      have hne : DR L S.xRay pt_hi - 1 ≠ 0 := ne_of_gt hden_pos
      field_simp [hne]; ring
    have hqi : DR L (S.yRay i) q = 2 := by
      dsimp only [q]; rw [DR_convex_comb L _ (by ring), hloi, hhii]; push_cast; ring
    have hqs1 : DR L (S.yRay s1) q = 0 := by
      dsimp only [q]; rw [DR_convex_comb L _ (by ring), hlos1, hhis1]; push_cast; ring
    have hqs2 : DR L (S.yRay s2) q = 0 := by
      dsimp only [q]; rw [DR_convex_comb L _ (by ring), hlos2, hhis2]; push_cast; ring
    have hqr : DR L (S.yRay r) q = (S.a L : ℝ) + t - 2 := by
      have hM := S.mass_sum_real L q
      rw [sum_fin4_four hir hs1r hs2r his1 his2 hs12, hqx, hqi, hqs1, hqs2, hb1] at hM
      push_cast at hM; linarith
    exact ⟨q, hqL, hqx, hqi, hqr, hqs1, hqs2⟩
  obtain ⟨qj, hqjL, hqjx, hqji, hqjj, hqjh, hqjk⟩ := hq_ex j h k (Or.inl rfl) hij hjh.symm hjk.symm hih hik hhk
  obtain ⟨qh, hqhL, hqhx, hqhi, hqhh, hqhj, hqhk⟩ := hq_ex h j k (Or.inr (Or.inl rfl)) hih hjh hhk.symm hij hik hjk
  obtain ⟨qk, hqkL, hqkx, hqki, hqkk, hqkj, hqkh⟩ := hq_ex k j h (Or.inr (Or.inr rfl)) hik hjk hhk hij hih hjh
  set rem : ℝ := (S.a L : ℝ) + t - 2
  have hrem_eq : Y j + Y h + Y k = rem := by
    rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, hYi] at hYsum
    dsimp only [rem]; linarith
  have hrem_nn : 0 ≤ rem := by have := hY0 j; have := hY0 h; have := hY0 k; linarith
  rcases hrem_nn.eq_or_lt with hrem0 | hrem_pos
  · have hYj0 : Y j = 0 := by have := hY0 j; have := hY0 h; have := hY0 k; linarith
    have hYh0 : Y h = 0 := by have := hY0 j; have := hY0 h; have := hY0 k; linarith
    have hYk0 : Y k = 0 := by have := hY0 j; have := hY0 h; have := hY0 k; linarith
    refine ⟨qj, hqjL, hqjx, fun r => ?_⟩
    rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
    · rw [hr', hqji, hYi]
    · rw [hr', hqjj, hYj0]; linarith
    · rw [hr', hqjh, hYh0]
    · rw [hr', hqjk, hYk0]
  · have hrem_ne : rem ≠ 0 := ne_of_gt hrem_pos
    let w : Fin 3 → ℝ := ![Y j / rem, Y h / rem, Y k / rem]
    let qs : Fin 3 → Fin 4 → ℝ := ![qj, qh, qk]
    have hw0 : ∀ m ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w m := fun m _ => by
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · exact div_nonneg (hY0 j) (le_of_lt hrem_pos)
      · exact div_nonneg (hY0 h) (le_of_lt hrem_pos)
      · exact div_nonneg (hY0 k) (le_of_lt hrem_pos)
    have hw1 : ∑ m : Fin 3, w m = 1 := by
      rw [Fin.sum_univ_three]; dsimp only [w]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← add_div, ← add_div, hrem_eq, div_self hrem_ne]
    let pt : Fin 4 → ℝ := ∑ m : Fin 3, w m • qs m
    refine ⟨pt, L.convex_toSet.sum_mem hw0 hw1 (fun m _ => by
      rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · exact hqjL
      · exact hqhL
      · exact hqkL), ?_, ?_⟩
    · dsimp only [pt]; rw [DR_sum_convex Finset.univ L S.xRay w hw1, Fin.sum_univ_three]
      simp only [qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hqjx, hqhx, hqkx]
      have hw1' : w 0 + w 1 + w 2 = 1 := by rw [← Fin.sum_univ_three]; exact hw1
      calc w 0 * t + w 1 * t + w 2 * t = (w 0 + w 1 + w 2) * t := by ring
        _ = t := by rw [hw1', one_mul]
    · intro r
      dsimp only [pt]; rw [DR_sum_convex Finset.univ L (S.yRay r) w hw1, Fin.sum_univ_three]
      simp only [qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
      · rw [hr', hqji, hqhi, hqki, hYi]
        have hw1' : w 0 + w 1 + w 2 = 1 := by rw [← Fin.sum_univ_three]; exact hw1
        linarith
      · rw [hr', hqjj, hqhj, hqkj]
        dsimp only [w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        exact div_mul_cancel₀ _ hrem_ne
      · rw [hr', hqjh, hqhh, hqkh]
        dsimp only [w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, add_zero]
        exact div_mul_cancel₀ _ hrem_ne
      · rw [hr', hqjk, hqhk, hqkk]
        dsimp only [w]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add]
        exact div_mul_cancel₀ _ hrem_ne

/-- Extra corner inequality for `tripleMember`: when `c 1 = 1`, `c 2 ≤ c 0 - 1` (so `y_l ≥ 0`). -/
lemma tripleMember_c1_eq_one_c2_le (S_sub : Finset (Fin 4)) :
    let c := corner tripleMember.p_sh tripleMember.steps S_sub
    c 1 = 1 → c 2 ≤ c 0 - 1 := by
  intro c hc1
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ := corner_expand tripleMember.p_sh tripleMember.steps S_sub
  have hc0 : c 0 = _ := hc 0; have hc1' : c 1 = _ := hc 1; have hc2 : c 2 = _ := hc 2
  simp [tripleMember] at hc0 hc1' hc2
  omega

/-- **Section 7.2 (`l ∈ C`, `tripleMember`):**
    When `b = 1`, `C = {j, h, k}` stops at `1` on `P`, `2 ≤ β`, `H_x ≥ 5`, `H_i ≥ 3`,
    `tripleMember` places a valid box at `S.baseCone l` for every `l ∈ C`. -/
lemma marked_tet_section7_2_member_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (S : SimplexFacet F) (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z) (hHi3 : 3 ≤ D (P.add Q) (S.yRay i) z)
    {l : Fin 4} (hli : l ≠ i) :
    HasConeBox P Q z (S.baseCone l) := by
  have hb : 1 ≤ S.b := by omega
  have hil : i ≠ l := Ne.symm hli
  obtain ⟨a, b, hal, hbl, hia, hib, hab⟩ := exists_other_two hil
  let π := baseChartPerm S l i a b hil hal hbl hia hib hab
  have hβ_C0 : ∀ r : Fin 4, r ≠ i → S.β j r = 0 := fun r hri => by
    rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
    · exact (hri hr').elim
    · rw [hr']; exact S.β_self j
    · rw [hr']; exact hβh
    · rw [hr']; exact hβk
  have hside : ∀ L : SmoothPolytopeD F, ∀ S_sub : Finset (Fin 4),
      InP L (chartPt L (S.baseCone l) (fun m => corner tripleMember.p_sh tripleMember.steps S_sub (π.symm m))) := by
    intro L S_sub
    refine inP_baseCone_of_slice S L l i a b hil hal hbl hia hib hab
      (corner tripleMember.p_sh tripleMember.steps S_sub) ?_
    have hc := tripleMember_corners S_sub
    have hc12 := tripleMember_c1_eq_one_c2_le S_sub
    set x := corner tripleMember.p_sh tripleMember.steps S_sub 0
    set ci := corner tripleMember.p_sh tripleMember.steps S_sub 1
    set ca := corner tripleMember.p_sh tripleMember.steps S_sub 2
    set cb := corner tripleMember.p_sh tripleMember.steps S_sub 3
    have haL := S.a_pos L j
    have hDL := S.axisLen_pos L j
    let Y : Fin 4 → ℝ := fun r =>
      if r = i then (ci : ℝ) else if r = a then (ca : ℝ) else if r = b then (cb : ℝ)
      else ((S.a L + x - ci - ca - cb : ℤ) : ℝ)
    have hsum_le : ci + ca + cb ≤ S.a L + x := by
      rcases (by omega : ci = 0 ∨ ci = 1 ∨ ci = 2) with h0 | h1 | h2
      · have := hc.2.2.2.2.2.2.1 h0; omega
      · have := hc12 h1; omega
      · have := hc.2.2.2.2.2.2.2.2 h2; omega
    have hY0 : ∀ r : Fin 4, 0 ≤ Y r := fun r => by
      dsimp only [Y]; split_ifs
      · exact_mod_cast (by omega : (0 : ℤ) ≤ ci)
      · exact_mod_cast (by omega : (0 : ℤ) ≤ ca)
      · exact_mod_cast (by omega : (0 : ℤ) ≤ cb)
      · exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L + x - ci - ca - cb)
    have hYsum : ∑ r : Fin 4, Y r = (S.a L : ℝ) + (x : ℝ) := by
      rw [sum_fin4_four hil hal hbl hia hib hab]; dsimp only [Y]
      simp only [hil.symm, hal.symm, hbl.symm, hia.symm, hib.symm, hab.symm, ↓reduceIte]
      push_cast; ring
    rcases (by omega : ci = 0 ∨ ci = 1 ∨ ci = 2) with hci0 | hci1 | hci2
    · have hxeq := hc.2.2.2.2.2.2.1 hci0
      obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_zero S P L hb j hDP1 (t := (x : ℝ))
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ x)) (by exact_mod_cast (by omega : x ≤ S.axisLen L j))
        Y hY0 (fun r hr => by
          have hri : r = i := by by_contra hne; exact hr (hβ_C0 r hne)
          subst hri; simp [Y, hci0]) (by rw [hYsum, hb1]; push_cast; ring)
      exact ⟨pt, hptL, hptx, by rw [hpty i]; simp [Y], by rw [hpty a]; simp [Y, hia.symm],
        by rw [hpty b]; simp [Y, hib.symm, hab.symm]⟩
    · have hx13 := hc.2.2.2.2.2.2.2.1 hci1
      obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S P L hb j i hDP1 (by omega) (t := (x : ℝ))
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ x))
        (by have : x ≤ S.axisLen L j + S.β j i := by omega
            have : (x : ℝ) ≤ ((S.axisLen L j + S.β j i : ℤ) : ℝ) := by exact_mod_cast this
            simpa using this)
        Y hY0 (by simp [Y, hci1]) (fun r hr hri => (hr (hβ_C0 r hri)).elim)
        (by rw [hYsum, hb1]; push_cast; ring)
      exact ⟨pt, hptL, hptx, by rw [hpty i]; simp [Y], by rw [hpty a]; simp [Y, hia.symm],
        by rw [hpty b]; simp [Y, hib.symm, hab.symm]⟩
    · have hx34 := hc.2.2.2.2.2.2.2.2 hci2
      obtain ⟨pt, hptL, hptx, hpty⟩ := triple_y_i_eq_two_section S P L hb1 hij hih hik hjh hjk hhk
        hDP1 hβh hβk hβi2 (t := (x : ℝ)) (by exact_mod_cast (by omega : (1 : ℤ) ≤ x))
        (by exact_mod_cast (by omega : x ≤ 4)) Y hY0 (by simp [Y, hci2]) hYsum
      exact ⟨pt, hptL, hptx, by rw [hpty i]; simp [Y], by rw [hpty a]; simp [Y, hia.symm],
        by rw [hpty b]; simp [Y, hib.symm, hab.symm]⟩
  exact ⟨tripleMember, π, hside P, hside Q,
    cost_baseChartPerm S tripleMember l i a b hil hal hbl hia hib hab
      (by simpa [tripleMember] using (by omega : 4 ≤ D (P.add Q) S.xRay z))
      (by simpa [tripleMember] using (by omega : 2 ≤ D (P.add Q) (S.yRay i) z))
      (by simpa [tripleMember] using hpos (S.yRay a))
      (by simpa [tripleMember] using hpos (S.yRay b))⟩

/-- In Section 7.2 (`b = 1, D_P = 1, β ≥ 2`), if `E_L ≤ 3` then `1 ≤ S.β i r` for all `r ≠ i`
    (by testing the `x = 4, y_i = 2` pure-on-`r` point from `triple_y_i_eq_two_section`). -/
lemma outside_alpha_pos_of_len_le_three {F : SmoothFanD 4} (S : SimplexFacet F) (P L : SmoothPolytopeD F)
    (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    (hEL3 : S.axisLen L i ≤ 3) :
    ∀ r : Fin 4, r ≠ i → 1 ≤ S.β i r := by
  intro r hri
  obtain ⟨s1, s2, hs1i, hs2i, hrs1, hrs2, hs12⟩ := exists_other_two hri
  have haL := S.a_pos L i
  let Y : Fin 4 → ℝ := fun s => if s = i then 2 else if s = r then ((S.a L + 2 : ℤ) : ℝ) else 0
  obtain ⟨pt, hptL, hptx, hpty⟩ := triple_y_i_eq_two_section S P L hb1 hij hih hik hjh hjk hhk
    hDP1 hβh hβk hβi2 (t := 4) (by norm_num) (by norm_num) Y
    (fun s => by dsimp only [Y]; split_ifs <;> [norm_num; exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L + 2); rfl])
    (by simp [Y])
    (by rw [sum_fin4_four hri hs1i hs2i hrs1 hrs2 hs12]; dsimp only [Y]
        simp only [hri, hs1i, hs2i, hrs1.symm, hrs2.symm, ↓reduceIte]; push_cast; ring)
  have hR_nn : 0 ≤ DR L (S.termRay i) pt := mem_toSet_iff_DR.mp hptL (S.termRay i)
  rw [S.DR_termRay_eq L i pt, hptx, sum_fin4_four hri hs1i hs2i hrs1 hrs2 hs12,
      S.β_self, hpty r, hpty s1, hpty s2] at hR_nn
  dsimp only [Y] at hR_nn
  simp only [hri, hs1i, hs2i, hrs1.symm, hrs2.symm, ↓reduceIte, Int.cast_zero, mul_zero, zero_mul, add_zero, zero_add] at hR_nn
  have h1 : (1 : ℝ) ≤ (S.β i r : ℝ) * ((S.a L + 2 : ℤ) : ℝ) := by
    have hE_r : (S.axisLen L i : ℝ) ≤ 3 := by exact_mod_cast hEL3
    linarith
  have hpos_a : (0 : ℝ) < ((S.a L + 2 : ℤ) : ℝ) := by
    have : (3 : ℤ) ≤ S.a L + 2 := by omega
    have : (3 : ℝ) ≤ ((S.a L + 2 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have hβ_pos : (0 : ℝ) < (S.β i r : ℝ) := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hpos_a)
    linarith
  have hβ_pos_int : (0 : ℤ) < S.β i r := by exact_mod_cast hβ_pos
  omega

/-- Reusable transfer helper at `S.baseCone i` for Section 7.2 (`t = 3` with `y_i ≥ 1`, or `t = 4`
    with `y_i ≥ 2`): full sections on `C` supply all transfers from `C`, leaving only the `i`-transfer. -/
lemma outside_transfer_slice {F : SmoothFanD 4} (S : SimplexFacet F) (P L : SmoothPolytopeD F)
    (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    {a b c : Fin 4} (hai : a ≠ i) (hbi : b ≠ i) (hci : c ≠ i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t ca cb cc : ℤ} (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hcc : 0 ≤ cc)
    (ht34 : (t = 3 ∧ 1 ≤ S.a L + 3 - ca - cb - cc) ∨ (t = 4 ∧ 2 ≤ S.a L + 4 - ca - cb - cc))
    (hi_trans : ∃ pt ∈ L.toSet, DR L S.xRay pt = (t : ℝ) ∧
      DR L (S.yRay a) pt ≤ (ca : ℝ) ∧ DR L (S.yRay b) pt ≤ (cb : ℝ) ∧ DR L (S.yRay c) pt ≤ (cc : ℝ)) :
    ∃ pt ∈ L.toSet, DR L S.xRay pt = (t : ℝ) ∧
      DR L (S.yRay a) pt = (ca : ℝ) ∧ DR L (S.yRay b) pt = (cb : ℝ) ∧ DR L (S.yRay c) pt = (cc : ℝ) := by
  have hb : 1 ≤ S.b := by omega
  have haL := S.a_pos L i
  have hDL := S.axisLen_pos L j
  have hβ_C0 : ∀ r : Fin 4, r ≠ i → S.β j r = 0 := fun r hri => by
    rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
    · exact (hri hr').elim
    · rw [hr']; exact S.β_self j
    · rw [hr']; exact hβh
    · rw [hr']; exact hβk
  let Y : Fin 4 → ℤ := fun r =>
    if r = a then ca else if r = b then cb else if r = c then cc else S.a L + t - ca - cb - cc
  have hYi_ge : (t = 3 ∧ 1 ≤ Y i) ∨ (t = 4 ∧ 2 ≤ Y i) := by
    dsimp only [Y]; simp only [hai.symm, hbi.symm, hci.symm, ↓reduceIte]
    rcases ht34 with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨rfl, h1⟩
    · exact Or.inr ⟨rfl, h2⟩
  have hY0 : ∀ r : Fin 4, 0 ≤ Y r := fun r => by
    dsimp only [Y]; split_ifs
    · exact hca
    · exact hcb
    · exact hcc
    · rcases ht34 with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ <;> omega
  obtain ⟨pt, hptL, hptx, hpty⟩ := simplex_section_of_transfer S L t Y hY0
    (by rw [sum_fin4_four hai hbi hci hab hac hbc, hb1]; dsimp only [Y]
        simp only [hai.symm, hbi.symm, hci.symm, hab.symm, hac.symm, hbc.symm, ↓reduceIte]; ring)
    (by rcases ht34 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rw [hb1] <;> omega)
    (fun r _ => by
      by_cases hri : r = i
      · obtain ⟨pt, hptL, hptx, hpta, hptb, hptc⟩ := hi_trans
        refine ⟨pt, hptL, hptx, fun s hsr => ?_⟩
        have hsi : s ≠ i := fun e => hsr (e.trans hri.symm)
        rcases fin4_exhaust_four hai hbi hci hab hac hbc s with hs' | hs' | hs' | hs'
        · exact (hsi hs').elim
        · rw [hs']; simpa [Y] using hpta
        · rw [hs']; simpa [Y, hab.symm] using hptb
        · rw [hs']; simpa [Y, hac.symm, hbc.symm] using hptc
      · obtain ⟨s1, s2, hs1i, hs2i, hrs1, hrs2, hs12⟩ := exists_other_two hri
        rcases hYi_ge with ⟨rfl, hYi1⟩ | ⟨rfl, hYi2⟩
        · let Yr : Fin 4 → ℝ := fun s => if s = i then 1 else if s = r then ((S.a L + 2 : ℤ) : ℝ) else 0
          obtain ⟨pt, hptL, hptx, hpty⟩ := full_simplex_on_group_one S P L hb j i hDP1 (by omega) (t := 3)
            (by norm_num) (by have : (3 : ℤ) ≤ S.axisLen L j + S.β j i := by omega
                              have : (3 : ℝ) ≤ ((S.axisLen L j + S.β j i : ℤ) : ℝ) := by exact_mod_cast this
                              simpa using this)
            Yr (fun s => by dsimp only [Yr]; split_ifs <;> [norm_num; exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L + 2); rfl])
            (by simp [Yr]) (fun s hs hsi => (hs (hβ_C0 s hsi)).elim)
            (by rw [sum_fin4_four hri hs1i hs2i hrs1 hrs2 hs12, hb1]; dsimp only [Yr]
                simp only [hri, hs1i, hs2i, hrs1.symm, hrs2.symm, ↓reduceIte]; push_cast; ring)
          refine ⟨pt, hptL, by simpa using hptx, fun s hsr => ?_⟩
          rw [hpty s]; by_cases hsi : s = i
          · subst hsi; simp only [Yr, ↓reduceIte]; exact_mod_cast hYi1
          · simp only [Yr, hsi, hsr, ↓reduceIte]; exact_mod_cast hY0 s
        · let Yr : Fin 4 → ℝ := fun s => if s = i then 2 else if s = r then ((S.a L + 2 : ℤ) : ℝ) else 0
          obtain ⟨pt, hptL, hptx, hpty⟩ := triple_y_i_eq_two_section S P L hb1 hij hih hik hjh hjk hhk
            hDP1 hβh hβk hβi2 (t := 4) (by norm_num) (by norm_num) Yr
            (fun s => by dsimp only [Yr]; split_ifs <;> [norm_num; exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L + 2); rfl])
            (by simp [Yr])
            (by rw [sum_fin4_four hri hs1i hs2i hrs1 hrs2 hs12]; dsimp only [Yr]
                simp only [hri, hs1i, hs2i, hrs1.symm, hrs2.symm, ↓reduceIte]; push_cast; ring)
          refine ⟨pt, hptL, by simpa using hptx, fun s hsr => ?_⟩
          rw [hpty s]; by_cases hsi : s = i
          · subst hsi; simp only [Yr, ↓reduceIte]; exact_mod_cast hYi2
          · simp only [Yr, hsi, hsr, ↓reduceIte]; exact_mod_cast hY0 s)
  exact ⟨pt, hptL, hptx, by rw [hpty a]; simp [Y], by rw [hpty b]; simp [Y, hab.symm],
    by rw [hpty c]; simp [Y, hac.symm, hbc.symm]⟩

/-- When `E_L = 1` and `2 ≤ S.β i a`, releasing `y_a` by `2 / α_a ≤ 1` at `S.topCone i` reaches
    `x = 3` with `y_a ≤ 1` and `y_b = y_c = 0`. -/
lemma outside_unit_release_i_to_3 {F : SmoothFanD 4} (S : SimplexFacet F) (L : SmoothPolytopeD F)
    {i a b c : Fin 4} (hai : a ≠ i) (hbi : b ≠ i) (hci : c ≠ i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hEL1 : S.axisLen L i = 1) (hαa2 : 2 ≤ S.β i a) :
    ∃ pt ∈ L.toSet, DR L S.xRay pt = 3 ∧
      DR L (S.yRay a) pt ≤ 1 ∧ DR L (S.yRay b) pt = 0 ∧ DR L (S.yRay c) pt = 0 := by
  have hα_pos : (0 : ℝ) < (S.β i a : ℝ) := by
    have : (2 : ℝ) ≤ (S.β i a : ℝ) := by exact_mod_cast hαa2
    linarith
  have hα_ne : (S.β i a : ℝ) ≠ 0 := ne_of_gt hα_pos
  let lam : ℝ := 2 / (S.β i a : ℝ)
  have hlam0 : 0 ≤ lam := div_nonneg (by norm_num) (le_of_lt hα_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hα_pos).mpr (by exact_mod_cast hαa2)
  let ma : Fin 4 := topSlot S i a hai
  let pt : Fin 4 → ℝ := toReal (L.vertex (S.topCone i)) + lam • toReal (F.edgeStep (S.topCone i) ma)
  have hlen1 : (1 : ℝ) ≤ (L.edgeLength (S.topCone i) ma : ℝ) := by
    exact_mod_cast L.edgeLength_pos (S.topCone i) ma
  have hptL : pt ∈ L.toSet := edge_point_mem L (S.topCone i) ma hlam0 (hlam1.trans hlen1)
  have hpt_a : DR L (S.yRay a) pt = lam := by
    dsimp only [pt, ma]; rw [← coneRays_topSlot S i a hai, DR_add_smul_int, DR_tight]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
  have hpt_b : DR L (S.yRay b) pt = 0 := by
    dsimp only [pt, ma]; rw [← coneRays_topSlot S i b hbi, DR_add_smul_int, DR_tight]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [topSlot_ne_of_ne S hbi hai hab.symm]
  have hpt_c : DR L (S.yRay c) pt = 0 := by
    dsimp only [pt, ma]; rw [← coneRays_topSlot S i c hci, DR_add_smul_int, DR_tight]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [topSlot_ne_of_ne S hci hai hac.symm]
  have hpt_R : DR L (S.termRay i) pt = 0 := by
    dsimp only [pt, ma]
    change DR L (F.coneRays (S.topCone i) (oppIdx F (S.baseCone i) (S.xIdx i))) _ = 0
    rw [DR_add_smul_int, DR_tight]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [(topSlot_ne_oppIdx S i a hai).symm]
  have hpt_x : DR L S.xRay pt = 3 := by
    have hR := S.DR_termRay_eq L i pt
    rw [hpt_R, hEL1, sum_fin4_four hai hbi hci hab hac hbc, S.β_self, hpt_a, hpt_b, hpt_c] at hR
    dsimp only [lam] at hR
    rw [mul_div_cancel₀ _ hα_ne] at hR
    push_cast at hR; linarith
  exact ⟨pt, hptL, hpt_x, by rw [hpt_a]; exact hlam1, hpt_b, hpt_c⟩

/-- Transfer from `i` at height `t` (`fourBoxShiftQ` at `t = 4`, or `fiveBoxShiftQ` at `t = 3`)
    on `Q` via the full layer `R = 1` of the terminal marked tetrahedron `S'` (`S'.a Q = 1, 2 ≤ S'.b`). -/
lemma outside_R1_lift_transfer {F : SmoothFanD 4} (S S' : SimplexFacet F) (Q : SmoothPolytopeD F)
    {i a b c : Fin 4} (hai : a ≠ i) (hbi : b ≠ i) (hci : c ≠ i)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (uRay : F.RayIdx) (hS'x : S'.xRay = S.termRay i)
    (hS'y : S'.yRay = ![uRay, S.yRay a, S.yRay b, S.yRay c])
    (hS'aQ : S'.a Q = 1) (hS'b2 : 2 ≤ S'.b)
    (hEQ1 : S.axisLen Q i = 1)
    {s_idx : Fin 4} (hs_in : s_idx = 1 ∨ s_idx = 2 ∨ s_idx = 3)
    {t : ℤ} (ht2 : 2 ≤ t)
    (htle : t ≤ S.β i a * (1 + unitVec s_idx 1) + S.β i b * (1 + unitVec s_idx 2) + S.β i c * unitVec s_idx 3) :
    ∃ pt ∈ Q.toSet, DR Q S.xRay pt = (t : ℝ) ∧
      DR Q (S.yRay a) pt ≤ ((1 + unitVec s_idx 1 : ℤ) : ℝ) ∧
      DR Q (S.yRay b) pt ≤ ((1 + unitVec s_idx 2 : ℤ) : ℝ) ∧
      DR Q (S.yRay c) pt ≤ ((unitVec s_idx 3 : ℤ) : ℝ) := by
  let ca : ℤ := 1 + unitVec s_idx 1
  let cb : ℤ := 1 + unitVec s_idx 2
  let cc : ℤ := unitVec s_idx 3
  have hsum3 : ca + cb + cc = 3 := by
    dsimp only [ca, cb, cc, unitVec]
    rcases hs_in with rfl | rfl | rfl <;> decide
  have hca0 : 0 ≤ ca := by dsimp only [ca, unitVec]; split_ifs <;> omega
  have hcb0 : 0 ≤ cb := by dsimp only [cb, unitVec]; split_ifs <;> omega
  have hcc0 : 0 ≤ cc := by dsimp only [cc, unitVec]; split_ifs <;> omega
  let Y' : Fin 4 → ℝ := ![((1 + S'.b - 3 : ℤ) : ℝ), (ca : ℝ), (cb : ℝ), (cc : ℝ)]
  have hY'0 : ∀ m : Fin 4, 0 ≤ Y' m := fun m => by
    rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · dsimp only [Y']; simp only [Matrix.cons_val_zero]; exact_mod_cast (by omega : (0 : ℤ) ≤ 1 + S'.b - 3)
    · dsimp only [Y']; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; exact_mod_cast hca0
    · dsimp only [Y']; simp only [Matrix.cons_val]; exact_mod_cast hcb0
    · dsimp only [Y']; simp only [Matrix.cons_val]; exact_mod_cast hcc0
  have hY'sum : ∑ m : Fin 4, Y' m = (S'.a Q : ℝ) + (S'.b : ℝ) * 1 := by
    rw [Fin.sum_univ_four, hS'aQ]
    dsimp only [Y']; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h3 : (ca : ℝ) + (cb : ℝ) + (cc : ℝ) = 3 := by exact_mod_cast hsum3
    push_cast; linarith
  have hfull1 : ∀ m : Fin 4, (1 : ℝ) ≤ (S'.axisLen Q m : ℝ) := fun m => by
    exact_mod_cast S'.axisLen_pos Q m
  have htot1 : (0 : ℝ) < (S'.a Q : ℝ) + (S'.b : ℝ) * 1 := by
    have : (3 : ℝ) ≤ (S'.a Q : ℝ) + (S'.b : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ S'.a Q + S'.b)
    linarith
  obtain ⟨pt1, hpt1L, hpt1R, hpt1y⟩ := S'.mem_full_layer Q zero_le_one hfull1 htot1 Y' hY'0 hY'sum
  rw [hS'x] at hpt1R
  have hpt1_a : DR Q (S.yRay a) pt1 = (ca : ℝ) := by
    have h := hpt1y 1; rw [hS'y] at h; simpa [Y'] using h
  have hpt1_b : DR Q (S.yRay b) pt1 = (cb : ℝ) := by
    have h := hpt1y 2; rw [hS'y] at h; simpa [Y'] using h
  have hpt1_c : DR Q (S.yRay c) pt1 = (cc : ℝ) := by
    have h := hpt1y 3; rw [hS'y] at h; simpa [Y'] using h
  set x1 : ℤ := S.β i a * ca + S.β i b * cb + S.β i c * cc
  have hpt1_x : DR Q S.xRay pt1 = (x1 : ℝ) := by
    have hR := S.DR_termRay_eq Q i pt1
    rw [hpt1R, hEQ1, sum_fin4_four hai hbi hci hab hac hbc, S.β_self, hpt1_a, hpt1_b, hpt1_c] at hR
    dsimp only [x1]; push_cast at hR ⊢; linarith
  -- Interpolate `Q.vertex (S.topCone i)` (`x = 1, y_a = y_b = y_c = 0`) with `pt1` (`x = x1 ≥ t`).
  have hden_pos : (0 : ℝ) < (x1 : ℝ) - 1 := by
    have : (2 : ℤ) ≤ x1 := le_trans ht2 htle
    have : (2 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast this
    linarith
  let lam : ℝ := ((t : ℝ) - 1) / ((x1 : ℝ) - 1)
  have hlam0 : 0 ≤ lam := div_nonneg (by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith) (le_of_lt hden_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by
    have : (t : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast htle
    linarith)
  let pt : Fin 4 → ℝ := (1 - lam) • toReal (Q.vertex (S.topCone i)) + lam • pt1
  have hptL : pt ∈ Q.toSet := Q.convex_toSet (Q.vertex_mem (S.topCone i)) hpt1L (by linarith) hlam0 (by ring)
  have hpt_x : DR Q S.xRay pt = (t : ℝ) := by
    dsimp only [pt]
    rw [DR_convex_comb Q _ (by ring), DR_toReal, S.D_xRay_topCone, hEQ1, hpt1_x]
    dsimp only [lam]
    have hne : (x1 : ℝ) - 1 ≠ 0 := ne_of_gt hden_pos
    push_cast; field_simp [hne]; ring
  refine ⟨pt, hptL, hpt_x, ?_, ?_, ?_⟩
  · dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), DR_toReal, S.D_yRay_topCone_ne Q i a hai, hpt1_a]
    have hca_r : (0 : ℝ) ≤ (ca : ℝ) := by exact_mod_cast hca0
    change (1 - lam) * (0 : ℝ) + lam * (ca : ℝ) ≤ (ca : ℝ); nlinarith
  · dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), DR_toReal, S.D_yRay_topCone_ne Q i b hbi, hpt1_b]
    have hcb_r : (0 : ℝ) ≤ (cb : ℝ) := by exact_mod_cast hcb0
    change (1 - lam) * (0 : ℝ) + lam * (cb : ℝ) ≤ (cb : ℝ); nlinarith
  · dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), DR_toReal, S.D_yRay_topCone_ne Q i c hci, hpt1_c]
    have hcc_r : (0 : ℝ) ≤ (cc : ℝ) := by exact_mod_cast hcc0
    change (1 - lam) * (0 : ℝ) + lam * (cc : ℝ) ≤ (cc : ℝ); nlinarith

/-- One-side corner verification for `fourBox` (`\eqref{fourbox}`) at `S.baseCone i`. -/
lemma outside_fourBox_side {F : SmoothFanD 4} (S : SimplexFacet F) (P L : SmoothPolytopeD F)
    (hb1 : S.b = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    {a u v : Fin 4} (hai : a ≠ i) (hui : u ≠ i) (hvi : v ≠ i)
    (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v)
    (hαa2 : 2 ≤ S.β i a) (hαu1 : 1 ≤ S.β i u)
    (hdiff_ir : ∀ r : Fin 4, r ≠ i → ¬ S.sameStopGroup L 1 i r)
    (htop : 5 ≤ S.axisLen L i + S.β i a + S.β i u ∨
      ∃ pt ∈ L.toSet, DR L (S.termRay i) pt = 0 ∧ DR L (S.yRay a) pt = 1 ∧
        DR L (S.yRay u) pt = 1 ∧ ∀ r : Fin 4, r ≠ i → r ≠ a → r ≠ u → DR L (S.yRay r) pt = 0) :
    let π := baseChartPerm S i a u v hai hui hvi hau hav huv
    ∀ S_sub : Finset (Fin 4),
      InP L (chartPt L (S.baseCone i) (fun m => corner fourBox.p_sh fourBox.steps S_sub (π.symm m))) := by
  intro π S_sub
  have hb : 1 ≤ S.b := by omega
  have haL := S.a_pos L i
  have hEL := S.axisLen_pos L i
  refine inP_baseCone_of_slice S L i a u v hai hui hvi hau hav huv
    (corner fourBox.p_sh fourBox.steps S_sub) ?_
  have hc := fourBox_corners S_sub
  set x := corner fourBox.p_sh fourBox.steps S_sub 0
  set ca := corner fourBox.p_sh fourBox.steps S_sub 1
  set cu := corner fourBox.p_sh fourBox.steps S_sub 2
  set cv := corner fourBox.p_sh fourBox.steps S_sub 3
  rcases (by omega : x ≤ 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with hx01 | hx2 | hx3 | hx4
  · exact baseCone_full_layer_slice S L hb i a u v hai hui hvi hau hav huv
      (by omega) hx01 (by omega) (by omega) (by omega) (by rw [hb1]; omega)
  · rw [hx2]
    by_cases hca1 : ca = 1
    · exact baseCone_height_two_of_diff S L hb i a u v hai hui hvi hau hav huv
        (by omega) (by omega) (by omega) (by rw [hb1]; omega) i a
        (by simp [hai.symm, hui.symm, hvi.symm, hb1]; omega) (by simp [hca1]) (hdiff_ir a hai)
    · have hcu1 : cu = 1 := by omega
      exact baseCone_height_two_of_diff S L hb i a u v hai hui hvi hau hav huv
        (by omega) (by omega) (by omega) (by rw [hb1]; omega) i u
        (by simp [hai.symm, hui.symm, hvi.symm, hb1]; omega) (by simp [hau.symm, hcu1]) (hdiff_ir u hui)
  · rw [hx3]
    have hca1 : ca = 1 := by omega
    refine outside_transfer_slice S P L hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
      hai hui hvi hau hav huv (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩) ?_
    by_cases hEL3 : 3 ≤ S.axisLen L i
    · refine ⟨S.purePtR L i 3, S.purePtR_mem L i (by norm_num) (by exact_mod_cast hEL3),
        by rw [S.DR_xRay_purePtR]; norm_num,
        by rw [S.DR_yRay_purePtR_ne L i a hai 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ ca),
        by rw [S.DR_yRay_purePtR_ne L i u hui 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ cu),
        by rw [S.DR_yRay_purePtR_ne L i v hvi 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ cv)⟩
    · by_cases hEL2 : S.axisLen L i = 2
      · obtain ⟨pt, hptL, hptx, _, hpta, hpto⟩ := S.one_step_release_step L i a (by omega)
        have hα_r : (1 : ℝ) ≤ (S.β i a : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ S.β i a)
        refine ⟨pt, hptL, by rw [hptx, hEL2]; norm_num,
          by rw [hpta, hca1, Int.cast_one]; exact (div_le_one (by linarith)).mpr hα_r,
          by rw [hpto u hui hau.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cu),
          by rw [hpto v hvi hav.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cv)⟩
      · have hEL1 : S.axisLen L i = 1 := by omega
        obtain ⟨pt, hptL, hptx, hpta, hptu, hptv⟩ :=
          outside_unit_release_i_to_3 S L hai hui hvi hau hav huv hEL1 hαa2
        exact ⟨pt, hptL, by simpa using hptx, by rw [hca1, Int.cast_one]; exact hpta,
          by rw [hptu]; exact_mod_cast (by omega : (0 : ℤ) ≤ cu),
          by rw [hptv]; exact_mod_cast (by omega : (0 : ℤ) ≤ cv)⟩
  · rw [hx4]
    have hca1 : ca = 1 := by omega
    have hcu1 : cu = 1 := by omega
    refine outside_transfer_slice S P L hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
      hai hui hvi hau hav huv (by omega) (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩) ?_
    have htm := two_prescribed_masses S L hai hui hau (by omega)
    rcases htop with h5 | hsq
    · obtain ⟨pt, hptL, hptx, hpta, hptu, hpto⟩ := htm.1 4 (by norm_num)
        (by have : (4 : ℤ) ≤ S.axisLen L i + S.β i a + S.β i u - 1 := by omega
            have : (4 : ℝ) ≤ ((S.axisLen L i + S.β i a + S.β i u - 1 : ℤ) : ℝ) := by exact_mod_cast this
            simpa using this)
      exact ⟨pt, hptL, by simpa using hptx, by rw [hpta, hca1]; norm_num, by rw [hptu, hcu1]; norm_num,
        by rw [hpto v hvi hav.symm huv.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cv)⟩
    · obtain ⟨pt, hptL, hptx, hpta, hptu, hpto⟩ := htm.2 hsq 4 (by norm_num)
        (by have : (4 : ℤ) ≤ S.axisLen L i + S.β i a + S.β i u := by omega
            have : (4 : ℝ) ≤ ((S.axisLen L i + S.β i a + S.β i u : ℤ) : ℝ) := by exact_mod_cast this
            simpa using this)
      exact ⟨pt, hptL, by simpa using hptx, by rw [hpta, hca1]; norm_num, by rw [hptu, hcu1]; norm_num,
        by rw [hpto v hvi hav.symm huv.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cv)⟩

/-- `P`-side corner verification for `fiveBox` (`\eqref{fivebox}`) at `S.baseCone i` (`α = (1, 1, 1)`). -/
lemma outside_fiveBox_pSide {F : SmoothFanD 4} (S : SimplexFacet F) (P : SmoothPolytopeD F)
    (hb1 : S.b = 1) (haP1 : S.a P = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    {u v w : Fin 4} (hui : u ≠ i) (hvi : v ≠ i) (hwi : w ≠ i)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hEP2 : 2 ≤ S.axisLen P i) (hαu : S.β i u = 1) (hαv : S.β i v = 1)
    (hdiff_ir : ∀ r : Fin 4, r ≠ i → ¬ S.sameStopGroup P 1 i r)
    (htop : 3 ≤ S.axisLen P i ∨
      ∃ pt ∈ P.toSet, DR P (S.termRay i) pt = 0 ∧ DR P (S.yRay u) pt = 1 ∧
        DR P (S.yRay v) pt = 1 ∧ ∀ r : Fin 4, r ≠ i → r ≠ u → r ≠ v → DR P (S.yRay r) pt = 0) :
    let π := baseChartPerm S i u v w hui hvi hwi huv huw hvw
    ∀ S_sub : Finset (Fin 4),
      InP P (chartPt P (S.baseCone i) (fun m => corner fiveBox.p_sh fiveBox.steps S_sub (π.symm m))) := by
  intro π S_sub
  have hb : 1 ≤ S.b := by omega
  refine inP_baseCone_of_slice S P i u v w hui hvi hwi huv huw hvw
    (corner fiveBox.p_sh fiveBox.steps S_sub) ?_
  have hc := fiveBox_pCorners S_sub
  set x := corner fiveBox.p_sh fiveBox.steps S_sub 0
  set cu := corner fiveBox.p_sh fiveBox.steps S_sub 1
  set cv := corner fiveBox.p_sh fiveBox.steps S_sub 2
  set cw := corner fiveBox.p_sh fiveBox.steps S_sub 3
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with hx1 | hx2 | hx3 | hx4
  · rw [hx1]
    exact baseCone_full_layer_slice S P hb i u v w hui hvi hwi huv huw hvw
      zero_le_one le_rfl (by omega) (by omega) (by omega) (by rw [haP1, hb1]; omega)
  · rw [hx2]
    by_cases hzero : cu + cv + cw = 0
    · have hcu0 : cu = 0 := by omega
      have hcv0 : cv = 0 := by omega
      have hcw0 : cw = 0 := by omega
      refine ⟨S.purePtR P i 2, S.purePtR_mem P i (by norm_num) (by exact_mod_cast hEP2),
        by rw [S.DR_xRay_purePtR]; norm_num,
        by rw [S.DR_yRay_purePtR_ne P i u hui 2, hcu0, Int.cast_zero],
        by rw [S.DR_yRay_purePtR_ne P i v hvi 2, hcv0, Int.cast_zero],
        by rw [S.DR_yRay_purePtR_ne P i w hwi 2, hcw0, Int.cast_zero]⟩
    · by_cases hcu1 : cu = 1
      · exact baseCone_height_two_of_diff S P hb i u v w hui hvi hwi huv huw hvw
          (by omega) (by omega) (by omega) (by rw [haP1, hb1]; omega) i u
          (by simp [hui.symm, hvi.symm, hwi.symm, haP1, hb1]; omega) (by simp [hcu1]) (hdiff_ir u hui)
      · by_cases hcv1 : cv = 1
        · exact baseCone_height_two_of_diff S P hb i u v w hui hvi hwi huv huw hvw
            (by omega) (by omega) (by omega) (by rw [haP1, hb1]; omega) i v
            (by simp [hui.symm, hvi.symm, hwi.symm, haP1, hb1]; omega) (by simp [huv.symm, hcv1]) (hdiff_ir v hvi)
        · have hcw1 : cw = 1 := by omega
          exact baseCone_height_two_of_diff S P hb i u v w hui hvi hwi huv huw hvw
            (by omega) (by omega) (by omega) (by rw [haP1, hb1]; omega) i w
            (by simp [hui.symm, hvi.symm, hwi.symm, haP1, hb1]; omega) (by simp [huw.symm, hvw.symm, hcw1]) (hdiff_ir w hwi)
  · rw [hx3]
    refine outside_transfer_slice S P P hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
      hui hvi hwi huv huw hvw (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩) ?_
    by_cases hEP3 : 3 ≤ S.axisLen P i
    · refine ⟨S.purePtR P i 3, S.purePtR_mem P i (by norm_num) (by exact_mod_cast hEP3),
        by rw [S.DR_xRay_purePtR]; norm_num,
        by rw [S.DR_yRay_purePtR_ne P i u hui 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ cu),
        by rw [S.DR_yRay_purePtR_ne P i v hvi 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ cv),
        by rw [S.DR_yRay_purePtR_ne P i w hwi 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ cw)⟩
    · have hEP_eq2 : S.axisLen P i = 2 := by omega
      by_cases hcu1 : cu = 1
      · obtain ⟨pt, hptL, hptx, _, hptu, hpto⟩ := S.one_step_release_step P i u (by omega)
        exact ⟨pt, hptL, by rw [hptx, hEP_eq2]; norm_num,
          by rw [hptu, hαu, hcu1]; norm_num,
          by rw [hpto v hvi huv.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cv),
          by rw [hpto w hwi huw.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cw)⟩
      · have hcv1 : cv = 1 := by omega
        obtain ⟨pt, hptL, hptx, _, hptv, hpto⟩ := S.one_step_release_step P i v (by omega)
        exact ⟨pt, hptL, by rw [hptx, hEP_eq2]; norm_num,
          by rw [hpto u hui huv]; exact_mod_cast (by omega : (0 : ℤ) ≤ cu),
          by rw [hptv, hαv, hcv1]; norm_num,
          by rw [hpto w hwi hvw.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cw)⟩
  · rw [hx4]
    have hcu1 : cu = 1 := by omega
    have hcv1 : cv = 1 := by omega
    refine outside_transfer_slice S P P hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
      hui hvi hwi huv huw hvw (by omega) (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩) ?_
    have htm := two_prescribed_masses S P hui hvi huv (by omega)
    rcases htop with h3 | hsq
    · obtain ⟨pt, hptL, hptx, hptu, hptv, hpto⟩ := htm.1 4 (by norm_num)
        (by have : (4 : ℤ) ≤ S.axisLen P i + S.β i u + S.β i v - 1 := by omega
            have : (4 : ℝ) ≤ ((S.axisLen P i + S.β i u + S.β i v - 1 : ℤ) : ℝ) := by exact_mod_cast this
            simpa using this)
      exact ⟨pt, hptL, by simpa using hptx, by rw [hptu, hcu1]; norm_num, by rw [hptv, hcv1]; norm_num,
        by rw [hpto w hwi huw.symm hvw.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cw)⟩
    · obtain ⟨pt, hptL, hptx, hptu, hptv, hpto⟩ := htm.2 hsq 4 (by norm_num)
        (by have : (4 : ℤ) ≤ S.axisLen P i + S.β i u + S.β i v := by omega
            have : (4 : ℝ) ≤ ((S.axisLen P i + S.β i u + S.β i v : ℤ) : ℝ) := by exact_mod_cast this
            simpa using this)
      exact ⟨pt, hptL, by simpa using hptx, by rw [hptu, hcu1]; norm_num, by rw [hptv, hcv1]; norm_num,
        by rw [hpto w hwi huw.symm hvw.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cw)⟩

/-- `Q`-side corner verification for `fiveBox` (`\eqref{fivebox}`) at `S.baseCone i` (`α = (1, 1, 1)`). -/
lemma outside_fiveBox_qSide {F : SmoothFanD 4} (S : SimplexFacet F) (P Q : SmoothPolytopeD F)
    (hb1 : S.b = 1) (haQ2 : 2 ≤ S.a Q)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    {u v w : Fin 4} (hui : u ≠ i) (hvi : v ≠ i) (hwi : w ≠ i)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hEQ1 : S.axisLen Q i = 1) (hαu : S.β i u = 1) (hαv : S.β i v = 1)
    (hdiff_ir : ∀ r : Fin 4, r ≠ i → ¬ S.sameStopGroup Q 1 i r)
    (hsq : ∃ pt ∈ Q.toSet, DR Q (S.termRay i) pt = 0 ∧ DR Q (S.yRay u) pt = 1 ∧
      DR Q (S.yRay v) pt = 1 ∧ ∀ r : Fin 4, r ≠ i → r ≠ u → r ≠ v → DR Q (S.yRay r) pt = 0) :
    let π := baseChartPerm S i u v w hui hvi hwi huv huw hvw
    ∀ S_sub : Finset (Fin 4),
      InP Q (chartPt Q (S.baseCone i) (fun m => corner fiveBox.q_sh fiveBox.steps S_sub (π.symm m))) := by
  intro π S_sub
  have hb : 1 ≤ S.b := by omega
  refine inP_baseCone_of_slice S Q i u v w hui hvi hwi huv huw hvw
    (corner fiveBox.q_sh fiveBox.steps S_sub) ?_
  have hc := fiveBox_qCorners S_sub
  set x := corner fiveBox.q_sh fiveBox.steps S_sub 0
  set cu := corner fiveBox.q_sh fiveBox.steps S_sub 1
  set cv := corner fiveBox.q_sh fiveBox.steps S_sub 2
  set cw := corner fiveBox.q_sh fiveBox.steps S_sub 3
  rcases (by omega : x ≤ 1 ∨ x = 2 ∨ x = 3) with hx01 | hx2 | hx3
  · exact baseCone_full_layer_slice S Q hb i u v w hui hvi hwi huv huw hvw
      (by omega) hx01 (by omega) (by omega) (by omega) (by rw [hb1]; omega)
  · rw [hx2]
    by_cases hcu1 : cu = 1
    · exact baseCone_height_two_of_diff S Q hb i u v w hui hvi hwi huv huw hvw
        (by omega) (by omega) (by omega) (by rw [hb1]; omega) i u
        (by simp [hui.symm, hvi.symm, hwi.symm, hb1]; omega) (by simp [hcu1]) (hdiff_ir u hui)
    · have hcv1 : cv = 1 := by omega
      exact baseCone_height_two_of_diff S Q hb i u v w hui hvi hwi huv huw hvw
        (by omega) (by omega) (by omega) (by rw [hb1]; omega) i v
        (by simp [hui.symm, hvi.symm, hwi.symm, hb1]; omega) (by simp [huv.symm, hcv1]) (hdiff_ir v hvi)
  · rw [hx3]
    have hcu1 : cu = 1 := by omega
    have hcv1 : cv = 1 := by omega
    refine outside_transfer_slice S P Q hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
      hui hvi hwi huv huw hvw (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩) ?_
    obtain ⟨pt, hptL, hptx, hptu, hptv, hpto⟩ :=
      (two_prescribed_masses S Q hui hvi huv (by omega)).2 hsq 3 (by norm_num)
        (by rw [hEQ1, hαu, hαv]; norm_num)
    exact ⟨pt, hptL, by simpa using hptx, by rw [hptu, hcu1]; norm_num, by rw [hptv, hcv1]; norm_num,
      by rw [hpto w hwi huw.symm hvw.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ cw)⟩

/-- **Section 7.2 (`l = i`, the outside vertex):**
    When `b = 1`, `a_P = 1`, `D_P = 1`, `2 ≤ β`, and `H_x ≥ 5`, prove
    `Split P Q z ∨ HasConeBox P Q z (S.baseCone i)`. -/
lemma marked_tet_section7_2_outside_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1) (haP1 : S.a P = 1)
    {i j h k : Fin 4} (hij : i ≠ j) (hih : i ≠ h) (hik : i ≠ k)
    (hjh : j ≠ h) (hjk : j ≠ k) (hhk : h ≠ k)
    (hDP1 : S.axisLen P j = 1) (hβh : S.β j h = 0) (hβk : S.β j k = 0) (hβi2 : 2 ≤ S.β j i)
    (hHx5 : 5 ≤ D (P.add Q) S.xRay z) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone i) := by
  have hb : 1 ≤ S.b := by omega
  have htermP := S.one_step_terminal_facet P j
    (fun r => by rw [hDP1]; exact S.axisLen_pos P r) (by rw [hDP1, haP1, hb1]; omega)
  have hβ_C0 : ∀ r : Fin 4, r ≠ i → S.β j r = 0 := fun r hri => by
    rcases fin4_exhaust_four hij.symm hih.symm hik.symm hjh hjk hhk r with hr' | hr' | hr' | hr'
    · exact (hri hr').elim
    · rw [hr']; exact S.β_self j
    · rw [hr']; exact hβh
    · rw [hr']; exact hβk
  have hcom_C : ∀ (r : Fin 4), r ≠ i → ∀ L : SmoothPolytopeD F,
      S.termRay r = S.termRay j ∧ S.β r = S.β j ∧ S.axisLen L r = S.axisLen L j :=
    fun r hri L => htermP.2.2 r (hβ_C0 r hri) L
  have hdiff_ir : ∀ (L : SmoothPolytopeD F) (r : Fin 4), r ≠ i → ¬ S.sameStopGroup L 1 i r := fun L r hri => by
    rintro (e | ⟨hi1, hr1, htr⟩)
    · exact hri e.symm
    · have haL := S.a_pos L r
      have ht := S.one_step_terminal_facet L r
        (fun s => by rw [hr1]; exact S.axisLen_pos L s) (by rw [hr1, hb1]; omega)
      have h0 : S.β r i = 0 := (ht.2.1 i).mpr ⟨hi1.trans hr1.symm, htr⟩
      rw [(hcom_C r hri L).2.1] at h0; omega
  by_cases hE2 : 2 ≤ S.axisLen P i ∧ 2 ≤ S.axisLen Q i
  · -- **Case A (`E ≥ 2`):** `tripleOutsideE2` places a box at `S.baseCone i`!
    right
    let π := baseChartPerm S i j h k hij.symm hih.symm hik.symm hjh hjk hhk
    have hπ := coneRays_baseChartPerm S i j h k hij.symm hih.symm hik.symm hjh hjk hhk
    have hside : ∀ (L : SmoothPolytopeD F), 2 ≤ S.axisLen L i →
        ∀ S_sub : Finset (Fin 4),
          InP L (chartPt L (S.baseCone i) (fun m => corner tripleOutsideE2.p_sh tripleOutsideE2.steps S_sub (π.symm m))) := by
      intro L hEL2 S_sub
      have haL := S.a_pos L i
      refine inP_baseCone_of_slice S L i j h k hij.symm hih.symm hik.symm hjh hjk hhk
        (corner tripleOutsideE2.p_sh tripleOutsideE2.steps S_sub) ?_
      have hc := tripleOutsideE2_corners S_sub
      set x := corner tripleOutsideE2.p_sh tripleOutsideE2.steps S_sub 0
      set cj := corner tripleOutsideE2.p_sh tripleOutsideE2.steps S_sub 1
      set ch := corner tripleOutsideE2.p_sh tripleOutsideE2.steps S_sub 2
      set ck := corner tripleOutsideE2.p_sh tripleOutsideE2.steps S_sub 3
      rcases (by omega : x ≤ 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with hx01 | hx2 | hx3 | hx4
      · exact baseCone_full_layer_slice S L hb i j h k hij.symm hih.symm hik.symm hjh hjk hhk
          (by omega) hx01 (by omega) (by omega) (by omega) (by rw [hb1]; omega)
      · rw [hx2]
        by_cases hcj1 : cj = 1
        · exact baseCone_height_two_of_diff S L hb i j h k hij.symm hih.symm hik.symm hjh hjk hhk
            (by omega) (by omega) (by omega) (by rw [hb1]; omega) i j
            (by simp [hij, hih, hik, hb1]; omega) (by simp [hcj1]) (hdiff_ir L j hij.symm)
        · by_cases hch1 : ch = 1
          · exact baseCone_height_two_of_diff S L hb i j h k hij.symm hih.symm hik.symm hjh hjk hhk
              (by omega) (by omega) (by omega) (by rw [hb1]; omega) i h
              (by simp [hij, hih, hik, hb1]; omega) (by simp [hjh.symm, hch1]) (hdiff_ir L h hih.symm)
          · have hck1 : ck = 1 := by omega
            exact baseCone_height_two_of_diff S L hb i j h k hij.symm hih.symm hik.symm hjh hjk hhk
              (by omega) (by omega) (by omega) (by rw [hb1]; omega) i k
              (by simp [hij, hih, hik, hb1]; omega) (by simp [hjk.symm, hhk.symm, hck1]) (hdiff_ir L k hik.symm)
      · rw [hx3]
        refine outside_transfer_slice S P L hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
          hij.symm hih.symm hik.symm hjh hjk hhk (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩) ?_
        by_cases hEL3 : 3 ≤ S.axisLen L i
        · refine ⟨S.purePtR L i 3, S.purePtR_mem L i (by norm_num) (by exact_mod_cast hEL3),
            by rw [S.DR_xRay_purePtR]; norm_num,
            by rw [S.DR_yRay_purePtR_ne L i j hij.symm 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ cj),
            by rw [S.DR_yRay_purePtR_ne L i h hih.symm 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ ch),
            by rw [S.DR_yRay_purePtR_ne L i k hik.symm 3]; exact_mod_cast (by omega : (0 : ℤ) ≤ ck)⟩
        · have hEL_eq2 : S.axisLen L i = 2 := by omega
          have hαpos := outside_alpha_pos_of_len_le_three S P L hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2 (by omega)
          by_cases hcj1 : cj = 1
          · obtain ⟨pt, hptL, hptx, _, hptj, hpto⟩ := S.one_step_release_step L i j (hαpos j hij.symm)
            have h1 : (1 : ℝ) ≤ (S.β i j : ℝ) := by exact_mod_cast hαpos j hij.symm
            exact ⟨pt, hptL, by rw [hptx, hEL_eq2]; norm_num,
              by rw [hptj, hcj1, Int.cast_one]; exact (div_le_one (by linarith)).mpr h1,
              by rw [hpto h hih.symm hjh.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ ch),
              by rw [hpto k hik.symm hjk.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ ck)⟩
          · have hch1 : ch = 1 := by omega
            obtain ⟨pt, hptL, hptx, _, hpth, hpto⟩ := S.one_step_release_step L i h (hαpos h hih.symm)
            have h1 : (1 : ℝ) ≤ (S.β i h : ℝ) := by exact_mod_cast hαpos h hih.symm
            exact ⟨pt, hptL, by rw [hptx, hEL_eq2]; norm_num,
              by rw [hpto j hij.symm hjh]; exact_mod_cast (by omega : (0 : ℤ) ≤ cj),
              by rw [hpth, hch1, Int.cast_one]; exact (div_le_one (by linarith)).mpr h1,
              by rw [hpto k hik.symm hhk.symm]; exact_mod_cast (by omega : (0 : ℤ) ≤ ck)⟩
      · rw [hx4]
        have hcj1 : cj = 1 := by omega
        have hch1 : ch = 1 := by omega
        have hck1 : ck = 1 := by omega
        refine outside_transfer_slice S P L hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
          hij.symm hih.symm hik.symm hjh hjk hhk (by omega) (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩) ?_
        by_cases hEL4 : 4 ≤ S.axisLen L i
        · refine ⟨S.purePtR L i 4, S.purePtR_mem L i (by norm_num) (by exact_mod_cast hEL4),
            by rw [S.DR_xRay_purePtR]; norm_num,
            by rw [S.DR_yRay_purePtR_ne L i j hij.symm 4, hcj1]; norm_num,
            by rw [S.DR_yRay_purePtR_ne L i h hih.symm 4, hch1]; norm_num,
            by rw [S.DR_yRay_purePtR_ne L i k hik.symm 4, hck1]; norm_num⟩
        · have hαpos := outside_alpha_pos_of_len_le_three S P L hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2 (by omega)
          by_cases hEL3 : S.axisLen L i = 3
          · obtain ⟨pt, hptL, hptx, _, hptj, hpto⟩ := S.one_step_release_step L i j (hαpos j hij.symm)
            have h1 : (1 : ℝ) ≤ (S.β i j : ℝ) := by exact_mod_cast hαpos j hij.symm
            exact ⟨pt, hptL, by rw [hptx, hEL3]; norm_num,
              by rw [hptj, hcj1, Int.cast_one]; exact (div_le_one (by linarith)).mpr h1,
              by rw [hpto h hih.symm hjh.symm, hch1]; norm_num,
              by rw [hpto k hik.symm hjk.symm, hck1]; norm_num⟩
          · -- `E_L = 2`: Lemma `multi` (`several_height_criteria`) with `p = 1, m = 2`, budget ≥ 3!
            have hEL_eq2 : S.axisLen L i = 2 := by omega
            let split0 : Unit ⊕ Fin 3 ≃ Fin 4 :=
              { toFun := fun s => match s with
                  | Sum.inl () => 0 | Sum.inr 0 => 1 | Sum.inr 1 => 2 | Sum.inr 2 => 3
                invFun := fun m => match m with
                  | 0 => Sum.inl () | 1 => Sum.inr 0 | 2 => Sum.inr 1 | 3 => Sum.inr 2
                left_inv := by rintro (⟨⟩ | m); rfl; fin_cases m <;> rfl
                right_inv := by intro m; fin_cases m <;> rfl }
            let split : Unit ⊕ Fin 3 ≃ Fin 4 := split0.trans π
            let β3 : Fin 3 → ℤ := ![S.β i j, S.β i h, S.β i k]
            have hβ3_nn : ∀ r : Fin 3, 0 ≤ β3 r := fun r => by
              rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
              · dsimp only [β3]; simp only [Matrix.cons_val_zero]; have := hαpos j hij.symm; omega
              · dsimp only [β3]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; have := hαpos h hih.symm; omega
              · dsimp only [β3]; simp only [Matrix.cons_val]; have := hαpos k hik.symm; omega
            have hsplit_x : F.coneRays (S.baseCone i) (split (Sum.inl ())) = S.xRay := hπ.1
            have hsplit_y0 : F.coneRays (S.baseCone i) (split (Sum.inr 0)) = S.yRay j := hπ.2.1
            have hsplit_y1 : F.coneRays (S.baseCone i) (split (Sum.inr 1)) = S.yRay h := hπ.2.2.1
            have hsplit_y2 : F.coneRays (S.baseCone i) (split (Sum.inr 2)) = S.yRay k := hπ.2.2.2
            have hW_eq : ∀ pt : Fin 4 → ℝ,
                DR L (S.termRay i) pt = (2 : ℝ) - (∑ u : Unit, DR L (F.coneRays (S.baseCone i) (split (Sum.inl u))) pt)
                  + ∑ r : Fin 3, (β3 r : ℝ) * DR L (F.coneRays (S.baseCone i) (split (Sum.inr r))) pt := by
              intro pt
              rw [Fintype.sum_unique, Fin.sum_univ_three, hsplit_x, hsplit_y0, hsplit_y1, hsplit_y2]
              have hR := S.DR_termRay_eq L i pt
              rw [hEL_eq2, sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk, S.β_self] at hR
              dsimp only [β3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              push_cast at hR ⊢; linarith
            have hedge_eq : ∀ u : Unit, L.edgeLength (S.baseCone i) (split (Sum.inl u)) = 2 := by
              rintro ⟨⟩
              have hslot : split (Sum.inl ()) = S.xIdx i := by
                change π 0 = S.xIdx i; simp [π, baseChartPerm]
              rw [hslot]; exact hEL_eq2
            have hB_eq : ∑ r : Fin 3, (β3 r : ℝ) * (1 : ℝ) = ((S.β i j + S.β i h + S.β i k : ℤ) : ℝ) := by
              rw [Fin.sum_univ_three]; dsimp only [β3]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              push_cast; ring
            have hB_ge3 : (3 : ℝ) ≤ ∑ r : Fin 3, (β3 r : ℝ) * (1 : ℝ) := by
              rw [hB_eq]
              have := hαpos j hij.symm; have := hαpos h hih.symm; have := hαpos k hik.symm
              exact_mod_cast (by omega : (3 : ℤ) ≤ S.β i j + S.β i h + S.β i k)
            -- Witness `pt_4 ∈ L.toSet` at `x = 4` from `triple_y_i_eq_two_section`.
            let Y4 : Fin 4 → ℝ := fun r => if r = i then 2 else if r = j then ((S.a L + 2 : ℤ) : ℝ) else 0
            obtain ⟨pt4, hpt4L, hpt4x, _⟩ := triple_y_i_eq_two_section S P L hb1 hij hih hik hjh hjk hhk
              hDP1 hβh hβk hβi2 (t := 4) (by norm_num) (by norm_num) Y4
              (fun r => by dsimp only [Y4]; split_ifs <;> [norm_num; exact_mod_cast (by omega : (0 : ℤ) ≤ S.a L + 2); rfl])
              (by simp [Y4])
              (by rw [sum_fin4_four hij.symm hih.symm hik.symm hjh hjk hhk]; dsimp only [Y4]
                  simp only [hij.symm, hih.symm, hik.symm, hjh.symm, hjk.symm, ↓reduceIte]; push_cast; ring)
            have hcrit := (several_height_criteria L (S.baseCone i) split (S.termRay i) 2 β3
              (by omega) hβ3_nn hW_eq hedge_eq (fun _ => (4 : ℝ)) (fun _ => by norm_num)
              (by rw [Fintype.sum_unique]; norm_num) (fun _ => (1 : ℝ)) (fun _ => Or.inr le_rfl)
              ⟨S.β i j + S.β i h + S.β i k, hB_eq.symm⟩).mpr
            obtain ⟨pt, hptL, hptx, hpty⟩ := hcrit ⟨by linarith,
              ⟨pt4, ⟨hpt4L, fun _ h0 => by norm_num at h0⟩,
                by rw [Fintype.sum_unique]; dsimp only
                   change ((2 : ℤ) : ℝ) + 2 ≤ DR L (F.coneRays (S.baseCone i) (split (Sum.inl ()))) pt4
                   rw [hsplit_x, hpt4x]; norm_num⟩,
              fun hB2 => by linarith⟩
            refine ⟨pt, hptL, ?_, ?_, ?_, ?_⟩
            · have := hptx (); dsimp only at this; rw [hsplit_x] at this; exact_mod_cast this
            · have := hpty 0; dsimp only at this; rw [hsplit_y0] at this; rw [hcj1, Int.cast_one]; exact this
            · have := hpty 1; dsimp only at this; rw [hsplit_y1] at this; rw [hch1, Int.cast_one]; exact this
            · have := hpty 2; dsimp only at this; rw [hsplit_y2] at this; rw [hck1, Int.cast_one]; exact this
    exact ⟨tripleOutsideE2, π, hside P hE2.1, hside Q hE2.2,
      cost_baseChartPerm S tripleOutsideE2 i j h k hij.symm hih.symm hik.symm hjh hjk hhk
        (by simpa [tripleOutsideE2] using (by omega : 4 ≤ D (P.add Q) S.xRay z))
        (by simpa [tripleOutsideE2] using hpos (S.yRay j))
        (by simpa [tripleOutsideE2] using hpos (S.yRay h))
        (by simpa [tripleOutsideE2] using hpos (S.yRay k))⟩
  · -- **Case B (`E = 1`, i.e., `E_P = 1 ∨ E_Q = 1`):**
    have hE1 : S.axisLen P i = 1 ∨ S.axisLen Q i = 1 := by
      have := S.axisLen_pos P i; have := S.axisLen_pos Q i; omega
    have hα_pos : ∀ r : Fin 4, r ≠ i → 1 ≤ S.β i r := by
      rcases hE1 with h1 | h1
      · exact outside_alpha_pos_of_len_le_three S P P hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2 (by omega)
      · exact outside_alpha_pos_of_len_le_three S P Q hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2 (by omega)
    -- Pick `a ∈ {j, h, k}` maximizing `S.β i r` and let `b, c` be the other two with `S.β i b ≥ S.β i c`.
    have hsort : ∃ a b c : Fin 4,
        a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        S.β i b ≤ S.β i a ∧ S.β i c ≤ S.β i b := by
      have hord3 : ∀ x y z : Fin 4, x ≠ i → y ≠ i → z ≠ i → x ≠ y → x ≠ z → y ≠ z →
          ∃ a b c : Fin 4, a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            S.β i b ≤ S.β i a ∧ S.β i c ≤ S.β i b := by
        intro x y z hxi hyi hzi hxy hxz hyz
        by_cases h1 : S.β i y ≤ S.β i x ∧ S.β i z ≤ S.β i x
        · by_cases h2 : S.β i z ≤ S.β i y
          · exact ⟨x, y, z, hxi, hyi, hzi, hxy, hxz, hyz, h1.1, h2⟩
          · exact ⟨x, z, y, hxi, hzi, hyi, hxz, hxy, hyz.symm, h1.2, by omega⟩
        · by_cases h2 : S.β i x ≤ S.β i y ∧ S.β i z ≤ S.β i y
          · by_cases h3 : S.β i z ≤ S.β i x
            · exact ⟨y, x, z, hyi, hxi, hzi, hxy.symm, hyz, hxz, h2.1, h3⟩
            · exact ⟨y, z, x, hyi, hzi, hxi, hyz, hxy.symm, hxz.symm, h2.2, by omega⟩
          · by_cases h3 : S.β i y ≤ S.β i x
            · exact ⟨z, x, y, hzi, hxi, hyi, hxz.symm, hyz.symm, hxy, by omega, h3⟩
            · exact ⟨z, y, x, hzi, hyi, hxi, hyz.symm, hxz.symm, hxy.symm, by omega, by omega⟩
      exact hord3 j h k hij.symm hih.symm hik.symm hjh hjk hhk
    obtain ⟨a, b, c, hai, hbi, hci, hab, hac, hbc, hα_ab, hα_bc⟩ := hsort
    have hαa1 : 1 ≤ S.β i a := hα_pos a hai
    have hαb1 : 1 ≤ S.β i b := hα_pos b hbi
    have hαc1 : 1 ≤ S.β i c := hα_pos c hci
    by_cases hαa2 : 2 ≤ S.β i a
    · -- **Subcase B1 (`2 ≤ α_a`, Eq. `(fourbox)`):**
      -- Unit-side non-obstruction (`a_L = 1, E_L = 1, α = (2, 1, 1)`): turning lemma on `{y_a = y_v = 0}`!
      have hunit_sq : ∀ (L : SmoothPolytopeD F) (u v : Fin 4),
          u ≠ i → v ≠ i → a ≠ u → a ≠ v → u ≠ v →
          S.a L = 1 → S.axisLen L i = 1 → S.β i u = 1 →
          ∃ pt ∈ L.toSet, DR L (S.termRay i) pt = 0 ∧ DR L (S.yRay a) pt = 1 ∧
            DR L (S.yRay u) pt = 1 ∧ ∀ r : Fin 4, r ≠ i → r ≠ a → r ≠ u → DR L (S.yRay r) pt = 0 := by
        intro L u v hui hvi hau hav huv haL1 hEL1 hαu1
        by_contra hno
        have htri := (missing_square_implies_unit_triangle S L hai hui hau hno).2.2.2.2.2
        have hDL := S.axisLen_pos L j
        have hturn_form : ∀ pt : Fin 4 → ℝ, DR L (S.yRay a) pt = 0 → DR L (S.yRay v) pt = 0 →
            DR L (S.termRay u) pt = ((1 + S.axisLen L j : ℤ) : ℝ) +
              ((S.β j i - 1 : ℤ) : ℝ) * DR L (S.yRay i) pt - DR L (S.yRay u) pt := by
          intro pt hpta hptv
          have hW := S.DR_termRay_eq L u pt
          rw [(hcom_C u hui L).2.1, (hcom_C u hui L).2.2, sum_fin4_four hai hui hvi hau hav huv,
              hpta, hptv, hβ_C0 u hui] at hW
          have hM := S.mass_sum_real L pt
          rw [sum_fin4_four hai hui hvi hau hav huv, hpta, hptv, haL1, hb1] at hM
          push_cast at hW hM ⊢; linarith
        have hreach2 : ∃ pt_hi ∈ L.toSet,
            DR L (S.yRay a) pt_hi = 0 ∧ DR L (S.yRay v) pt_hi = 0 ∧ (2 : ℝ) ≤ DR L (S.yRay i) pt_hi := by
          refine ⟨toReal (L.vertex (S.topCone i)), L.vertex_mem (S.topCone i),
            by rw [DR_toReal, S.D_yRay_topCone_ne L i a hai, Int.cast_zero],
            by rw [DR_toReal, S.D_yRay_topCone_ne L i v hvi, Int.cast_zero], ?_⟩
          rw [DR_toReal, S.D_yRay_topCone_self, haL1, hb1, hEL1]; norm_num
        obtain ⟨pt_t, hpt_tL, hpt_ta, hpt_tv, hpt_ti, hpt_tu⟩ :=
          smooth_twoface_turning L (S.yRay a) (S.yRay v) (S.yRay u) (S.yRay i) (S.termRay u)
            (S.topCone u) (topSlot S u a hau) (topSlot S u v huv.symm)
            (oppIdx F (S.baseCone u) (S.xIdx u)) (topSlot S u i hui.symm)
            (topSlot_ne_of_ne S hau huv.symm hav) (topSlot_ne_oppIdx S u a hau)
            (topSlot_ne_of_ne S hau hui.symm hai) (topSlot_ne_oppIdx S u v huv.symm)
            (topSlot_ne_of_ne S huv.symm hui.symm hvi) (topSlot_ne_oppIdx S u i hui.symm).symm
            (coneRays_topSlot S u a hau) (coneRays_topSlot S u v huv.symm) rfl
            (coneRays_topSlot S u i hui.symm) (1 + S.axisLen L j) (S.β j i - 1) hturn_form 2
            (by omega) hreach2
        have hpt_tR : DR L (S.termRay i) pt_t = 0 := by
          have hR := S.DR_termRay_eq L i pt_t
          rw [sum_fin4_four hai hui hvi hau hav huv, S.β_self, hpt_ta, hpt_tv, hEL1, hαu1] at hR
          have hM := S.mass_sum_real L pt_t
          rw [sum_fin4_four hai hui hvi hau hav huv, hpt_ta, hpt_tv, hpt_ti, haL1, hb1] at hM
          push_cast at hR hM; linarith
        have hsum_le1 := htri pt_t hpt_tL hpt_tR (fun r hri hra hru => by
          rcases fin4_exhaust_four hai hui hvi hau hav huv r with hr' | hr' | hr' | hr'
          · exact (hri hr').elim
          · exact (hra hr').elim
          · exact (hru hr').elim
          · rw [hr']; exact hpt_tv)
        have hDL_r : (1 : ℝ) ≤ (S.axisLen L j : ℝ) := by exact_mod_cast hDL
        have hβ_r : (2 : ℝ) ≤ (S.β j i : ℝ) := by exact_mod_cast hβi2
        push_cast at hpt_tu; linarith
      -- Therefore `fourBox` ALWAYS works on `P` (`a_P = 1`) for BOTH `(a, b, c)` and `(a, c, b)`!
      have hfour_P : ∀ (u v : Fin 4) (hui : u ≠ i) (hvi : v ≠ i) (hau : a ≠ u) (hav : a ≠ v) (huv : u ≠ v),
          1 ≤ S.β i u →
          let π := baseChartPerm S i a u v hai hui hvi hau hav huv
          ∀ S_sub : Finset (Fin 4),
            InP P (chartPt P (S.baseCone i) (fun m => corner fourBox.p_sh fourBox.steps S_sub (π.symm m))) := by
        intro u v hui hvi hau hav huv hαu1
        refine outside_fourBox_side S P P hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
          hai hui hvi hau hav huv hαa2 hαu1 (hdiff_ir P) ?_
        by_cases h5 : 5 ≤ S.axisLen P i + S.β i a + S.β i u
        · exact Or.inl h5
        · have hEP1 : S.axisLen P i = 1 := by have := S.axisLen_pos P i; omega
          have hαu_eq1 : S.β i u = 1 := by have := S.axisLen_pos P i; omega
          exact Or.inr (hunit_sq P u v hui hvi hau hav huv haP1 hEP1 hαu_eq1)
      -- Try `fourBox` on `(a, b, c)` first, then `(a, c, b)`.
      by_cases hQ_ab : 5 ≤ S.axisLen Q i + S.β i a + S.β i b ∨
          ∃ pt ∈ Q.toSet, DR Q (S.termRay i) pt = 0 ∧ DR Q (S.yRay a) pt = 1 ∧
            DR Q (S.yRay b) pt = 1 ∧ ∀ r : Fin 4, r ≠ i → r ≠ a → r ≠ b → DR Q (S.yRay r) pt = 0
      · exact Or.inr ⟨fourBox, baseChartPerm S i a b c hai hbi hci hab hac hbc,
          hfour_P b c hbi hci hab hac hbc hαb1,
          outside_fourBox_side S P Q hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
            hai hbi hci hab hac hbc hαa2 hαb1 (hdiff_ir Q) hQ_ab,
          cost_baseChartPerm S fourBox i a b c hai hbi hci hab hac hbc
            (by simpa [fourBox] using (by omega : 4 ≤ D (P.add Q) S.xRay z))
            (by simpa [fourBox] using hpos (S.yRay a))
            (by simpa [fourBox] using hpos (S.yRay b))
            (by simpa [fourBox] using hpos (S.yRay c))⟩
      · by_cases hQ_ac : 5 ≤ S.axisLen Q i + S.β i a + S.β i c ∨
            ∃ pt ∈ Q.toSet, DR Q (S.termRay i) pt = 0 ∧ DR Q (S.yRay a) pt = 1 ∧
              DR Q (S.yRay c) pt = 1 ∧ ∀ r : Fin 4, r ≠ i → r ≠ a → r ≠ c → DR Q (S.yRay r) pt = 0
        · exact Or.inr ⟨fourBox, baseChartPerm S i a c b hai hci hbi hac hab hbc.symm,
            hfour_P c b hci hbi hac hab hbc.symm hαc1,
            outside_fourBox_side S P Q hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
              hai hci hbi hac hab hbc.symm hαa2 hαc1 (hdiff_ir Q) hQ_ac,
            cost_baseChartPerm S fourBox i a c b hai hci hbi hac hab hbc.symm
              (by simpa [fourBox] using (by omega : 4 ≤ D (P.add Q) S.xRay z))
              (by simpa [fourBox] using hpos (S.yRay a))
              (by simpa [fourBox] using hpos (S.yRay c))
              (by simpa [fourBox] using hpos (S.yRay b))⟩
        · -- BOTH `(a, b)` and `(a, c)` fail on `Q`: forces `E_Q = 1, α = (2, 1, 1), a_Q ≥ 2`,
          -- and `R = 0` is a terminal marked tetrahedron `S'` on `Q` with `S'.a Q = 1` and `2 ≤ S'.b`!
          rw [not_or] at hQ_ab hQ_ac
          have h5ab : S.axisLen Q i + S.β i a + S.β i b < 5 := by omega
          have h5ac : S.axisLen Q i + S.β i a + S.β i c < 5 := by omega
          have hEQ1 : S.axisLen Q i = 1 := by have := S.axisLen_pos Q i; omega
          have hαa_eq2 : S.β i a = 2 := by omega
          have hαb_eq1 : S.β i b = 1 := by omega
          have hαc_eq1 : S.β i c = 1 := by omega
          have haQ2 : 2 ≤ S.a Q := by
            by_contra hlt; push Not at hlt
            have haQ1 : S.a Q = 1 := by have := S.a_pos Q i; omega
            exact hQ_ab.2 (hunit_sq Q b c hbi hci hab hac hbc haQ1 hEQ1 hαb_eq1)
          obtain ⟨S', hS'x, hS'y, _, _, hS'aQ, _⟩ :=
            terminal_marked_tetrahedron_of_two_missing_squares S Q Q hai hbi hci hab hac hbc hQ_ab.2 hQ_ac.2
          rcases marked_tet_slope_pos hz S' (Or.inr hS'aQ) with hsp | hS'b1
          · exact Or.inl hsp
          · -- Prove `2 ≤ S'.b` by testing `(x = 3, y_i = 1, y_b = a_Q + 2, y_a = y_c = 0)` on `Q`!
            have hS'b2 : 2 ≤ S'.b := by
              by_contra hlt; push Not at hlt
              have hS'b_eq1 : S'.b = 1 := by omega
              let Y3 : Fin 4 → ℝ := fun r => if r = i then 1 else if r = b then ((S.a Q + 2 : ℤ) : ℝ) else 0
              have hDQ := S.axisLen_pos Q j
              obtain ⟨pt, hptQ, hptx, hpty⟩ := full_simplex_on_group_one S P Q hb j i hDP1 (by omega) (t := 3)
                (by norm_num) (by have : (3 : ℤ) ≤ S.axisLen Q j + S.β j i := by omega
                                  have : (3 : ℝ) ≤ ((S.axisLen Q j + S.β j i : ℤ) : ℝ) := by exact_mod_cast this
                                  simpa using this)
                Y3 (fun r => by dsimp only [Y3]; split_ifs <;> [norm_num; exact_mod_cast (by omega : (0 : ℤ) ≤ S.a Q + 2); rfl])
                (by simp [Y3]) (fun r hr hri => (hr (hβ_C0 r hri)).elim)
                (by rw [sum_fin4_four hai hbi hci hab hac hbc, hb1]; dsimp only [Y3]
                    simp only [hai, hbi, hci, hab, hbc.symm, ↓reduceIte]; push_cast; ring)
              have hptR : DR Q (S.termRay i) pt = (S.a Q : ℝ) := by
                have hR := S.DR_termRay_eq Q i pt
                rw [hptx, hEQ1, sum_fin4_four hai hbi hci hab hac hbc, S.β_self,
                    hpty a, hpty b, hpty c, hαb_eq1] at hR
                dsimp only [Y3] at hR; simp only [hai, hbi, hci, hab, hbc.symm, ↓reduceIte] at hR
                push_cast at hR; linarith
              have hM' := S'.mass_sum_real Q pt
              rw [Fin.sum_univ_four, hS'x, hS'y, hptR, hS'aQ, hS'b_eq1] at hM'
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                hpty a, hpty b, hpty c] at hM'
              dsimp only [Y3] at hM'; simp only [hai, hbi, hci, hab, hbc.symm, ↓reduceIte] at hM'
              have hu_nn : 0 ≤ DR Q (oppRay F (S.topCone i) (topSlot S i a hai)) pt :=
                mem_toSet_iff_DR.mp hptQ _
              push_cast at hM'; linarith
            -- Check whether all three `H_r = 1` (`r ≠ i`) → Lemma `allone`, or some `H_s ≥ 2` → `fourBoxShiftQ`!
            by_cases hall1 : ∀ r : Fin 4, r ≠ i → D (P.add Q) (S.yRay r) z = 1
            · rcases marked_tet_depth_ge_five hz hpos S' hS'b1 with hsp | hHR5
              · exact Or.inl hsp
              · left
                rw [hS'x] at hHR5
                have hsum_α : ∑ r ∈ Finset.univ.erase i, S.β i r = 4 := by
                  have htot := sum_fin4_four hai hbi hci hab hac hbc (S.β i)
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), S.β_self, hαa_eq2, hαb_eq1, hαc_eq1] at htot
                  omega
                exact all_one_terminal_tetrahedron S P Q z i hHR5 hHx5 hall1 (Or.inr ⟨by omega, by omega⟩)
            · right
              push Not at hall1
              obtain ⟨s, hsi, hs_ne1⟩ := hall1
              have hHs2 : 2 ≤ D (P.add Q) (S.yRay s) z := by have := hpos (S.yRay s); omega
              let s_idx : Fin 4 := if s = a then 1 else if s = b then 2 else 3
              have hs_in : s_idx = 1 ∨ s_idx = 2 ∨ s_idx = 3 := by dsimp only [s_idx]; split_ifs <;> simp
              let π := baseChartPerm S i a b c hai hbi hci hab hac hbc
              refine ⟨fourBoxShiftQ s_idx, π, hfour_P b c hbi hci hab hac hbc hαb1, ?_, ?_⟩
              · intro S_sub
                refine inP_baseCone_of_slice S Q i a b c hai hbi hci hab hac hbc
                  (corner (fourBoxShiftQ s_idx).q_sh (fourBoxShiftQ s_idx).steps S_sub) ?_
                have hsh := fun m => fourBoxShiftQ_qCorners s_idx S_sub m
                have hc0 := fourBox_corners S_sub
                set x0 := corner fourBox.p_sh fourBox.steps S_sub 0
                set ca0 := corner fourBox.p_sh fourBox.steps S_sub 1
                set cb0 := corner fourBox.p_sh fourBox.steps S_sub 2
                set cc0 := corner fourBox.p_sh fourBox.steps S_sub 3
                set x := corner (fourBoxShiftQ s_idx).q_sh (fourBoxShiftQ s_idx).steps S_sub 0
                set ca := corner (fourBoxShiftQ s_idx).q_sh (fourBoxShiftQ s_idx).steps S_sub 1
                set cb := corner (fourBoxShiftQ s_idx).q_sh (fourBoxShiftQ s_idx).steps S_sub 2
                set cc := corner (fourBoxShiftQ s_idx).q_sh (fourBoxShiftQ s_idx).steps S_sub 3
                have hx_eq : x = x0 := by
                  have h := hsh 0
                  have hu0 : unitVec s_idx 0 = 0 := by rcases hs_in with hs | hs | hs <;> simp [hs, unitVec]
                  omega
                have hca_eq : ca = ca0 + unitVec s_idx 1 := hsh 1
                have hcb_eq : cb = cb0 + unitVec s_idx 2 := hsh 2
                have hcc_eq : cc = cc0 + unitVec s_idx 3 := hsh 3
                have hu_sum : unitVec s_idx 1 + unitVec s_idx 2 + unitVec s_idx 3 = 1 := by
                  rcases hs_in with hs | hs | hs <;> simp [hs, unitVec]
                have hu1_nn : 0 ≤ unitVec s_idx 1 := by dsimp [unitVec]; split_ifs <;> omega
                have hu2_nn : 0 ≤ unitVec s_idx 2 := by dsimp [unitVec]; split_ifs <;> omega
                have hu3_nn : 0 ≤ unitVec s_idx 3 := by dsimp [unitVec]; split_ifs <;> omega
                rcases (by omega : x0 ≤ 1 ∨ x0 = 2 ∨ x0 = 3 ∨ x0 = 4) with hx01 | hx2 | hx3 | hx4
                · exact baseCone_full_layer_slice S Q hb i a b c hai hbi hci hab hac hbc
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hb1]; omega)
                · rw [hx_eq, hx2]
                  by_cases hca01 : ca0 = 1
                  · exact baseCone_height_two_of_diff S Q hb i a b c hai hbi hci hab hac hbc
                      (by omega) (by omega) (by omega) (by rw [hb1]; omega) i a
                      (by simp [hai.symm, hbi.symm, hci.symm, hb1]; omega) (by simp; omega) (hdiff_ir Q a hai)
                  · have hcb01 : cb0 = 1 := by omega
                    exact baseCone_height_two_of_diff S Q hb i a b c hai hbi hci hab hac hbc
                      (by omega) (by omega) (by omega) (by rw [hb1]; omega) i b
                      (by simp [hai.symm, hbi.symm, hci.symm, hb1]; omega) (by simp [hab.symm]; omega) (hdiff_ir Q b hbi)
                · rw [hx_eq, hx3]
                  have hca01 : ca0 = 1 := by omega
                  refine outside_transfer_slice S P Q hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
                    hai hbi hci hab hac hbc (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩) ?_
                  obtain ⟨pt, hptL, hptx, hpta, hptb, hptc⟩ :=
                    outside_unit_release_i_to_3 S Q hai hbi hci hab hac hbc hEQ1 hαa2
                  exact ⟨pt, hptL, by simpa using hptx,
                    le_trans hpta (by exact_mod_cast (by omega : (1 : ℤ) ≤ ca)),
                    by rw [hptb]; exact_mod_cast (by omega : (0 : ℤ) ≤ cb),
                    by rw [hptc]; exact_mod_cast (by omega : (0 : ℤ) ≤ cc)⟩
                · rw [hx_eq, hx4]
                  have hca01 : ca0 = 1 := by omega
                  have hcb01 : cb0 = 1 := by omega
                  refine outside_transfer_slice S P Q hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
                    hai hbi hci hab hac hbc (by omega) (by omega) (by omega) (Or.inr ⟨rfl, by omega⟩) ?_
                  obtain ⟨pt, hptL, hptx, hpta, hptb, hptc⟩ :=
                    outside_R1_lift_transfer S S' Q hai hbi hci hab hac hbc
                      (oppRay F (S.topCone i) (topSlot S i a hai)) hS'x hS'y hS'aQ hS'b2 hEQ1 hs_in
                      (t := 4) (by omega) (by rw [hαa_eq2, hαb_eq1, hαc_eq1]; omega)
                  exact ⟨pt, hptL, by simpa using hptx,
                    le_trans hpta (by exact_mod_cast (by omega : 1 + unitVec s_idx 1 ≤ ca)),
                    le_trans hptb (by exact_mod_cast (by omega : 1 + unitVec s_idx 2 ≤ cb)),
                    le_trans hptc (by exact_mod_cast (by omega : unitVec s_idx 3 ≤ cc))⟩
              · refine cost_baseChartPerm S (fourBoxShiftQ s_idx) i a b c hai hbi hci hab hac hbc ?_ ?_ ?_ ?_
                · have hu0 : unitVec s_idx 0 = 0 := by rcases hs_in with hs | hs | hs <;> simp [hs, unitVec]
                  change fourBox.cost 0 + unitVec s_idx 0 ≤ _; simp [fourBox, hu0]; omega
                · change fourBox.cost 1 + unitVec s_idx 1 ≤ _
                  have := hpos (S.yRay a)
                  by_cases hsa : s = a
                  · have hv : s_idx = 1 := ite_eq_left hsa
                    rw [hv, ← hsa]; simp [unitVec, fourBox]; omega
                  · by_cases hsb : s = b
                    · have hv : s_idx = 2 := by dsimp only [s_idx]; rw [ite_eq_right hsa, ite_eq_left hsb]
                      rw [hv]; simp [unitVec, fourBox]; omega
                    · have hv : s_idx = 3 := by dsimp only [s_idx]; rw [ite_eq_right hsa, ite_eq_right hsb]
                      rw [hv]; simp [unitVec, fourBox]; omega
                · change fourBox.cost 2 + unitVec s_idx 2 ≤ _
                  have := hpos (S.yRay b)
                  by_cases hsa : s = a
                  · have hv : s_idx = 1 := ite_eq_left hsa
                    rw [hv]; simp [unitVec, fourBox]; omega
                  · by_cases hsb : s = b
                    · have hv : s_idx = 2 := by dsimp only [s_idx]; rw [ite_eq_right hsa, ite_eq_left hsb]
                      rw [hv, ← hsb]; simp [unitVec, fourBox]; omega
                    · have hv : s_idx = 3 := by dsimp only [s_idx]; rw [ite_eq_right hsa, ite_eq_right hsb]
                      rw [hv]; simp [unitVec, fourBox]; omega
                · change fourBox.cost 3 + unitVec s_idx 3 ≤ _
                  have := hpos (S.yRay c)
                  by_cases hsa : s = a
                  · have hv : s_idx = 1 := ite_eq_left hsa
                    rw [hv]; simp [unitVec, fourBox]; omega
                  · by_cases hsb : s = b
                    · have hv : s_idx = 2 := by dsimp only [s_idx]; rw [ite_eq_right hsa, ite_eq_left hsb]
                      rw [hv]; simp [unitVec, fourBox]; omega
                    · have hv : s_idx = 3 := by dsimp only [s_idx]; rw [ite_eq_right hsa, ite_eq_right hsb]
                      have hsc : s = c := by
                        rcases fin4_exhaust_four hai hbi hci hab hac hbc s with hs' | hs' | hs' | hs'
                        · exact (hsi hs').elim
                        · exact (hsa hs').elim
                        · exact (hsb hs').elim
                        · exact hs'
                      rw [hv, ← hsc]; simp [unitVec, fourBox]; omega
    · -- **Subcase B2 (`α_a = α_b = α_c = 1`, Eq. `(fivebox)`):**
      have hα_all1 : ∀ r : Fin 4, r ≠ i → S.β i r = 1 := fun r hri => by
        rcases fin4_exhaust_four hai hbi hci hab hac hbc r with hr' | hr' | hr' | hr'
        · exact (hri hr').elim
        · rw [hr']; omega
        · rw [hr']; omega
        · rw [hr']; omega
      have hαj1 : S.β i j = 1 := hα_all1 j hij.symm
      have hαh1 : S.β i h = 1 := hα_all1 h hih.symm
      have hαk1 : S.β i k = 1 := hα_all1 k hik.symm
      -- Width-two exclusion forces `E_P ≥ 2`, `E_Q = 1`, and `a_Q ≥ 2`!
      by_cases hEP1 : S.axisLen P i = 1
      · exact Or.inl (triple_width_two_exclusion hNarrow2 S hb1 hij hih hik hjh hjk hhk
          (Or.inl hDP1) hβh hβk (by omega) (Or.inl rfl) haP1 hEP1 hαj1 hαh1 hαk1)
      have hEP2 : 2 ≤ S.axisLen P i := by have := S.axisLen_pos P i; omega
      have hEQ1 : S.axisLen Q i = 1 := hE1.resolve_left hEP1
      by_cases haQ1 : S.a Q = 1
      · exact Or.inl (triple_width_two_exclusion hNarrow2 S hb1 hij hih hik hjh hjk hhk
          (Or.inl hDP1) hβh hβk (by omega) (Or.inr rfl) haQ1 hEQ1 hαj1 hαh1 hαk1)
      have haQ2 : 2 ≤ S.a Q := by have := S.a_pos Q i; omega
      -- Helper: attempt `fiveBox` on `(u, v, w)` — succeeds unless `P` (with `E_P = 2`) or `Q` misses `(u, v)`.
      let hasSq (L : SmoothPolytopeD F) (u v : Fin 4) : Prop :=
        ∃ pt ∈ L.toSet, DR L (S.termRay i) pt = 0 ∧ DR L (S.yRay u) pt = 1 ∧
          DR L (S.yRay v) pt = 1 ∧ ∀ r : Fin 4, r ≠ i → r ≠ u → r ≠ v → DR L (S.yRay r) pt = 0
      have hasSq_symm : ∀ L u v, hasSq L u v → hasSq L v u := by
        rintro L u v ⟨pt, h1, h2, h3, h4, h5⟩
        exact ⟨pt, h1, h2, h4, h3, fun r hri hrv hru => h5 r hri hru hrv⟩
      have htry_five : ∀ (u v w : Fin 4) (hui : u ≠ i) (hvi : v ≠ i) (hwi : w ≠ i)
          (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
          HasConeBox P Q z (S.baseCone i) ∨
            ((S.axisLen P i = 2 ∧ ¬ hasSq P u v) ∨ ¬ hasSq Q u v) := by
        intro u v w hui hvi hwi huv huw hvw
        by_cases hP_ok : 3 ≤ S.axisLen P i ∨ hasSq P u v
        · by_cases hQ_ok : hasSq Q u v
          · exact Or.inl ⟨fiveBox, baseChartPerm S i u v w hui hvi hwi huv huw hvw,
              outside_fiveBox_pSide S P hb1 haP1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
                hui hvi hwi huv huw hvw hEP2 (hα_all1 u hui) (hα_all1 v hvi) (hdiff_ir P) hP_ok,
              outside_fiveBox_qSide S P Q hb1 haQ2 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
                hui hvi hwi huv huw hvw hEQ1 (hα_all1 u hui) (hα_all1 v hvi) (hdiff_ir Q) hQ_ok,
              cost_baseChartPerm S fiveBox i u v w hui hvi hwi huv huw hvw
                (by simpa [fiveBox] using (by omega : 4 ≤ D (P.add Q) S.xRay z))
                (by simpa [fiveBox] using hpos (S.yRay u))
                (by simpa [fiveBox] using hpos (S.yRay v))
                (by simpa [fiveBox] using hpos (S.yRay w))⟩
          · exact Or.inr (Or.inr hQ_ok)
        · push Not at hP_ok
          exact Or.inr (Or.inl ⟨by omega, hP_ok.2⟩)
      -- Try all three pairs `{j, h}`, `{j, k}`, `{h, k}`!
      rcases htry_five j h k hij.symm hih.symm hik.symm hjh hjk hhk with hbox | hfail1
      · exact Or.inr hbox
      rcases htry_five j k h hij.symm hik.symm hih.symm hjk hjh hhk.symm with hbox | hfail2
      · exact Or.inr hbox
      rcases htry_five h k j hih.symm hik.symm hij.symm hhk hjh.symm hjk.symm with hbox | hfail3
      · exact Or.inr hbox
      -- Pigeonhole: some side `L_w ∈ {P (with E_P = 2), Q}` misses TWO pairs sharing `u₀`!
      have hpigeon : ∃ (L_w : SmoothPolytopeD F) (u₀ v₀ w₀ : Fin 4),
          ((L_w = P ∧ S.axisLen P i = 2) ∨ L_w = Q) ∧
          u₀ ≠ i ∧ v₀ ≠ i ∧ w₀ ≠ i ∧ u₀ ≠ v₀ ∧ u₀ ≠ w₀ ∧ v₀ ≠ w₀ ∧
          ¬ hasSq L_w u₀ v₀ ∧ ¬ hasSq L_w u₀ w₀ := by
        rcases hfail1 with ⟨hP2, hPjh⟩ | hQjh
        · rcases hfail2 with ⟨_, hPjk⟩ | hQjk
          · exact ⟨P, j, h, k, Or.inl ⟨rfl, hP2⟩, hij.symm, hih.symm, hik.symm, hjh, hjk, hhk, hPjh, hPjk⟩
          · rcases hfail3 with ⟨_, hPhk⟩ | hQhk
            · exact ⟨P, h, j, k, Or.inl ⟨rfl, hP2⟩, hih.symm, hij.symm, hik.symm, hjh.symm, hhk, hjk,
                fun h1 => hPjh (hasSq_symm P h j h1), hPhk⟩
            · exact ⟨Q, k, j, h, Or.inr rfl, hik.symm, hij.symm, hih.symm, hjk.symm, hhk.symm, hjh,
                fun h1 => hQjk (hasSq_symm Q k j h1), fun h1 => hQhk (hasSq_symm Q k h h1)⟩
        · rcases hfail2 with ⟨hP2, hPjk⟩ | hQjk
          · rcases hfail3 with ⟨_, hPhk⟩ | hQhk
            · exact ⟨P, k, j, h, Or.inl ⟨rfl, hP2⟩, hik.symm, hij.symm, hih.symm, hjk.symm, hhk.symm, hjh,
                fun h1 => hPjk (hasSq_symm P k j h1), fun h1 => hPhk (hasSq_symm P k h h1)⟩
            · exact ⟨Q, h, j, k, Or.inr rfl, hih.symm, hij.symm, hik.symm, hjh.symm, hhk, hjk,
                fun h1 => hQjh (hasSq_symm Q h j h1), hQhk⟩
          · exact ⟨Q, j, h, k, Or.inr rfl, hij.symm, hih.symm, hik.symm, hjh, hjk, hhk, hQjh, hQjk⟩
      obtain ⟨L_w, u₀, v₀, w₀, hLw, hu₀i, hv₀i, hw₀i, hu₀v₀, hu₀w₀, hv₀w₀, hno1, hno2⟩ := hpigeon
      obtain ⟨S', hS'x, hS'y, _, _, hS'aLw, _⟩ :=
        terminal_marked_tetrahedron_of_two_missing_squares S L_w L_w hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀ hno1 hno2
      have hmark' : S'.a P = 1 ∨ S'.a Q = 1 := by
        rcases hLw with ⟨rfl, _⟩ | rfl; exact Or.inl hS'aLw; exact Or.inr hS'aLw
      rcases marked_tet_slope_pos hz S' hmark' with hsp | hS'b1
      · exact Or.inl hsp
      have hcom_u₀P := hcom_C u₀ hu₀i P
      have hDP_u₀ : S.axisLen P u₀ = 1 := hcom_u₀P.2.2.trans hDP1
      have hβ_u₀v₀ : S.β u₀ v₀ = 0 := by rw [hcom_u₀P.2.1]; exact hβ_C0 v₀ hv₀i
      have hβ_u₀w₀ : S.β u₀ w₀ = 0 := by rw [hcom_u₀P.2.1]; exact hβ_C0 w₀ hw₀i
      have hβ_u₀i : 1 ≤ S.β u₀ i := by rw [hcom_u₀P.2.1]; omega
      -- Check if either `P` (with `E_P = 2, S'.a P = 1`) or `Q` (with `a_Q = 2, S'.a Q = 1`) hits `exceptional_tetrahedron_split`!
      rcases hLw with ⟨hLwP, hEP_eq2⟩ | hLwQ
      · -- `L_w = P` with `E_P = 2` → `a_P + E_P = 3` → `exceptional_tetrahedron_split`!
        rw [hLwP] at hS'aLw
        exact Or.inl (exceptional_tetrahedron_split hz S hb1 hu₀i.symm hv₀i.symm hw₀i.symm
          hu₀v₀ hu₀w₀ hv₀w₀ hDP_u₀ hβ_u₀v₀ hβ_u₀w₀ hβ_u₀i
          (hα_all1 u₀ hu₀i) (hα_all1 v₀ hv₀i) (hα_all1 w₀ hw₀i)
          S' (oppRay F (S.topCone i) (topSlot S i u₀ hu₀i)) hS'x hS'y hS'b1 P hS'aLw (by omega))
      · -- `L_w = Q` (`S'.a Q = 1, E_Q = 1`).
        rw [hLwQ] at hS'aLw
        by_cases haQ_eq2 : S.a Q = 2
        · -- `a_Q + E_Q = 3` → `exceptional_tetrahedron_split`!
          exact Or.inl (exceptional_tetrahedron_split hz S hb1 hu₀i.symm hv₀i.symm hw₀i.symm
            hu₀v₀ hu₀w₀ hv₀w₀ hDP_u₀ hβ_u₀v₀ hβ_u₀w₀ hβ_u₀i
            (hα_all1 u₀ hu₀i) (hα_all1 v₀ hv₀i) (hα_all1 w₀ hw₀i)
            S' (oppRay F (S.topCone i) (topSlot S i u₀ hu₀i)) hS'x hS'y hS'b1 Q hS'aLw (by omega))
        by_cases hP_exc : S.axisLen P i = 2 ∧ S'.a P = 1
        · -- `P` is also a witnessing side with `a_P + E_P = 3` → `exceptional_tetrahedron_split`!
          exact Or.inl (exceptional_tetrahedron_split hz S hb1 hu₀i.symm hv₀i.symm hw₀i.symm
            hu₀v₀ hu₀w₀ hv₀w₀ hDP_u₀ hβ_u₀v₀ hβ_u₀w₀ hβ_u₀i
            (hα_all1 u₀ hu₀i) (hα_all1 v₀ hv₀i) (hα_all1 w₀ hw₀i)
            S' (oppRay F (S.topCone i) (topSlot S i u₀ hu₀i)) hS'x hS'y hS'b1 P hP_exc.2 (by omega))
        -- Remaining tetrahedral case (`3 ≤ S.a Q`, `E_Q = 1`, `S'.a Q = 1`, and `3 ≤ E_P ∨ 2 ≤ S'.a P`)!
        have haQ3 : 3 ≤ S.a Q := by omega
        -- Prove `2 ≤ S'.b` (if `S'.b = 1`, `x = 4, y_i = 2, y_{u₀} = a_Q + 2` gives `y_u' = -2 < 0`).
        have hS'b2 : 2 ≤ S'.b := by
          by_contra hlt; push Not at hlt
          have hS'b_eq1 : S'.b = 1 := by omega
          let Y4 : Fin 4 → ℝ := fun r => if r = i then 2 else if r = u₀ then ((S.a Q + 2 : ℤ) : ℝ) else 0
          obtain ⟨pt, hptQ, hptx, hpty⟩ := triple_y_i_eq_two_section S P Q hb1 hij hih hik hjh hjk hhk
            hDP1 hβh hβk hβi2 (t := 4) (by norm_num) (by norm_num) Y4
            (fun r => by dsimp only [Y4]; split_ifs <;> [norm_num; exact_mod_cast (by omega : (0 : ℤ) ≤ S.a Q + 2); rfl])
            (by simp [Y4])
            (by rw [sum_fin4_four hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀]; dsimp only [Y4]
                simp only [hu₀i, hv₀i, hw₀i, hu₀v₀.symm, hu₀w₀.symm, ↓reduceIte]; push_cast; ring)
          have hptR : DR Q (S.termRay i) pt = ((S.a Q - 1 : ℤ) : ℝ) := by
            have hR := S.DR_termRay_eq Q i pt
            rw [hptx, hEQ1, sum_fin4_four hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀, S.β_self,
                hα_all1 u₀ hu₀i, hα_all1 v₀ hv₀i, hα_all1 w₀ hw₀i, hpty u₀, hpty v₀, hpty w₀] at hR
            dsimp only [Y4] at hR; simp only [hu₀i, hv₀i, hw₀i, hu₀v₀.symm, hu₀w₀.symm, ↓reduceIte] at hR
            push_cast at hR ⊢; linarith
          have hM' := S'.mass_sum_real Q pt
          rw [Fin.sum_univ_four, hS'x, hS'y, hptR, hS'aLw, hS'b_eq1] at hM'
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hpty u₀, hpty v₀, hpty w₀] at hM'
          dsimp only [Y4] at hM'; simp only [hu₀i, hv₀i, hw₀i, hu₀v₀.symm, hu₀w₀.symm, ↓reduceIte] at hM'
          have hu_nn : 0 ≤ DR Q (oppRay F (S.topCone i) (topSlot S i u₀ hu₀i)) pt :=
            mem_toSet_iff_DR.mp hptQ _
          push_cast at hM'; linarith
        by_cases hall1 : ∀ r : Fin 4, r ≠ i → D (P.add Q) (S.yRay r) z = 1
        · -- All three `H_r = 1`: Lemma `allone`!
          rcases marked_tet_depth_ge_five hz hpos S' hS'b1 with hsp | hHR5
          · exact Or.inl hsp
          · left
            rw [hS'x] at hHR5
            have hsum_α : ∑ r ∈ Finset.univ.erase i, S.β i r = 3 := by
              have htot := sum_fin4_four hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀ (S.β i)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), S.β_self,
                  hα_all1 u₀ hu₀i, hα_all1 v₀ hv₀i, hα_all1 w₀ hw₀i] at htot
              omega
            exact all_one_terminal_tetrahedron S P Q z i hHR5 hHx5 hall1 (Or.inr ⟨by omega, by omega⟩)
        · -- Some `s ∈ C` has `H_s ≥ 2`: use `fiveBoxShiftQ s_idx`!
          right
          push Not at hall1
          obtain ⟨s, hsi, hs_ne1⟩ := hall1
          have hHs2 : 2 ≤ D (P.add Q) (S.yRay s) z := by have := hpos (S.yRay s); omega
          let s_idx : Fin 4 := if s = u₀ then 1 else if s = v₀ then 2 else 3
          have hs_in : s_idx = 1 ∨ s_idx = 2 ∨ s_idx = 3 := by dsimp only [s_idx]; split_ifs <;> simp
          let π := baseChartPerm S i u₀ v₀ w₀ hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀
          -- `P`-side of `fiveBoxShiftQ` = `fiveBox` `P`-side (holds since `3 ≤ E_P ∨ 2 ≤ S'.a P`)!
          have hP_top : 3 ≤ S.axisLen P i ∨ hasSq P u₀ v₀ := by
            by_cases h3 : 3 ≤ S.axisLen P i
            · exact Or.inl h3
            · right
              have hS'aP2 : 2 ≤ S'.a P := by have := S'.a_pos P 0; omega
              let YP0 : Fin 4 → ℝ := ![((S'.a P - 2 : ℤ) : ℝ), 1, 1, 0]
              have hYP0_nn : ∀ m : Fin 4, 0 ≤ YP0 m := fun m => by
                rcases (by fin_cases m <;> simp : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
                · dsimp only [YP0]; simp only [Matrix.cons_val_zero]; exact_mod_cast (by omega : (0 : ℤ) ≤ S'.a P - 2)
                · dsimp only [YP0]; simp only [Matrix.cons_val_one]; norm_num
                · dsimp only [YP0]; simp only [Matrix.cons_val]; norm_num
                · dsimp only [YP0]; simp only [Matrix.cons_val]; rfl
              have hYP0_sum : ∑ m : Fin 4, YP0 m = (S'.a P : ℝ) + (S'.b : ℝ) * 0 := by
                rw [Fin.sum_univ_four]; dsimp only [YP0]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
              have hfull0 : ∀ m : Fin 4, (0 : ℝ) ≤ (S'.axisLen P m : ℝ) := fun m => by
                exact_mod_cast (by have := S'.axisLen_pos P m; omega : (0 : ℤ) ≤ S'.axisLen P m)
              have htot0 : (0 : ℝ) < (S'.a P : ℝ) + (S'.b : ℝ) * 0 := by
                have : (2 : ℝ) ≤ (S'.a P : ℝ) := by exact_mod_cast hS'aP2
                linarith
              obtain ⟨pt, hptP, hptR, hpty⟩ := S'.mem_full_layer P le_rfl hfull0 htot0 YP0 hYP0_nn hYP0_sum
              rw [hS'x] at hptR
              refine ⟨pt, hptP, hptR, ?_, ?_, fun r hri hru hrv => ?_⟩
              · have h := hpty 1; rw [hS'y] at h; simpa [YP0] using h
              · have h := hpty 2; rw [hS'y] at h; simpa [YP0] using h
              · have hrw : r = w₀ := by
                  rcases fin4_exhaust_four hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀ r with hr' | hr' | hr' | hr'
                  · exact (hri hr').elim
                  · exact (hru hr').elim
                  · exact (hrv hr').elim
                  · exact hr'
                rw [hrw]; have h := hpty 3; rw [hS'y] at h; simpa [YP0] using h
          refine ⟨fiveBoxShiftQ s_idx, π,
            outside_fiveBox_pSide S P hb1 haP1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
              hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀ hEP2 (hα_all1 u₀ hu₀i) (hα_all1 v₀ hv₀i) (hdiff_ir P) hP_top,
            ?_, ?_⟩
          · -- `Q`-corners of `fiveBoxShiftQ s_idx`: `c = c0 + unitVec s_idx`.
            intro S_sub
            refine inP_baseCone_of_slice S Q i u₀ v₀ w₀ hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀
              (corner (fiveBoxShiftQ s_idx).q_sh (fiveBoxShiftQ s_idx).steps S_sub) ?_
            have hsh := fun m => fiveBoxShiftQ_qCorners s_idx S_sub m
            have hc0 := fiveBox_qCorners S_sub
            set x0 := corner fiveBox.q_sh fiveBox.steps S_sub 0
            set cu0 := corner fiveBox.q_sh fiveBox.steps S_sub 1
            set cv0 := corner fiveBox.q_sh fiveBox.steps S_sub 2
            set cw0 := corner fiveBox.q_sh fiveBox.steps S_sub 3
            set x := corner (fiveBoxShiftQ s_idx).q_sh (fiveBoxShiftQ s_idx).steps S_sub 0
            set cu := corner (fiveBoxShiftQ s_idx).q_sh (fiveBoxShiftQ s_idx).steps S_sub 1
            set cv := corner (fiveBoxShiftQ s_idx).q_sh (fiveBoxShiftQ s_idx).steps S_sub 2
            set cw := corner (fiveBoxShiftQ s_idx).q_sh (fiveBoxShiftQ s_idx).steps S_sub 3
            have hx_eq : x = x0 := by
              have h := hsh 0
              have hu0 : unitVec s_idx 0 = 0 := by rcases hs_in with hs | hs | hs <;> simp [hs, unitVec]
              omega
            have hcu_eq : cu = cu0 + unitVec s_idx 1 := hsh 1
            have hcv_eq : cv = cv0 + unitVec s_idx 2 := hsh 2
            have hcw_eq : cw = cw0 + unitVec s_idx 3 := hsh 3
            have hu_sum : unitVec s_idx 1 + unitVec s_idx 2 + unitVec s_idx 3 = 1 := by
              rcases hs_in with hs | hs | hs <;> simp [hs, unitVec]
            have hu1_nn : 0 ≤ unitVec s_idx 1 := by dsimp [unitVec]; split_ifs <;> omega
            have hu2_nn : 0 ≤ unitVec s_idx 2 := by dsimp [unitVec]; split_ifs <;> omega
            have hu3_nn : 0 ≤ unitVec s_idx 3 := by dsimp [unitVec]; split_ifs <;> omega
            rcases (by omega : x0 ≤ 1 ∨ x0 = 2 ∨ x0 = 3) with hx01 | hx2 | hx3
            · exact baseCone_full_layer_slice S Q hb i u₀ v₀ w₀ hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀
                (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hb1]; omega)
            · rw [hx_eq, hx2]
              by_cases hcu01 : cu0 = 1
              · exact baseCone_height_two_of_diff S Q hb i u₀ v₀ w₀ hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀
                  (by omega) (by omega) (by omega) (by rw [hb1]; omega) i u₀
                  (by simp [hu₀i.symm, hv₀i.symm, hw₀i.symm, hb1]; omega) (by simp; omega) (hdiff_ir Q u₀ hu₀i)
              · have hcv01 : cv0 = 1 := by omega
                exact baseCone_height_two_of_diff S Q hb i u₀ v₀ w₀ hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀
                  (by omega) (by omega) (by omega) (by rw [hb1]; omega) i v₀
                  (by simp [hu₀i.symm, hv₀i.symm, hw₀i.symm, hb1]; omega) (by simp [hu₀v₀.symm]; omega) (hdiff_ir Q v₀ hv₀i)
            · rw [hx_eq, hx3]
              have hcu01 : cu0 = 1 := by omega
              have hcv01 : cv0 = 1 := by omega
              refine outside_transfer_slice S P Q hb1 hij hih hik hjh hjk hhk hDP1 hβh hβk hβi2
                hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀ (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩) ?_
              obtain ⟨pt, hptL, hptx, hptu, hptv, hptw⟩ :=
                outside_R1_lift_transfer S S' Q hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀
                  (oppRay F (S.topCone i) (topSlot S i u₀ hu₀i)) hS'x hS'y hS'aLw hS'b2 hEQ1 hs_in
                  (t := 3) (by omega) (by rw [hα_all1 u₀ hu₀i, hα_all1 v₀ hv₀i, hα_all1 w₀ hw₀i]; omega)
              exact ⟨pt, hptL, by simpa using hptx,
                le_trans hptu (by exact_mod_cast (by omega : 1 + unitVec s_idx 1 ≤ cu)),
                le_trans hptv (by exact_mod_cast (by omega : 1 + unitVec s_idx 2 ≤ cv)),
                le_trans hptw (by exact_mod_cast (by omega : unitVec s_idx 3 ≤ cw))⟩
          · refine cost_baseChartPerm S (fiveBoxShiftQ s_idx) i u₀ v₀ w₀ hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀ ?_ ?_ ?_ ?_
            · have hu0 : unitVec s_idx 0 = 0 := by rcases hs_in with hs | hs | hs <;> simp [hs, unitVec]
              change fiveBox.cost 0 + unitVec s_idx 0 ≤ _; simp [fiveBox, hu0]; omega
            · change fiveBox.cost 1 + unitVec s_idx 1 ≤ _
              have := hpos (S.yRay u₀)
              by_cases hsu : s = u₀
              · have hv : s_idx = 1 := ite_eq_left hsu
                rw [hv, ← hsu]; simp [unitVec, fiveBox]; omega
              · by_cases hsv : s = v₀
                · have hv : s_idx = 2 := by dsimp only [s_idx]; rw [ite_eq_right hsu, ite_eq_left hsv]
                  rw [hv]; simp [unitVec, fiveBox]; omega
                · have hv : s_idx = 3 := by dsimp only [s_idx]; rw [ite_eq_right hsu, ite_eq_right hsv]
                  rw [hv]; simp [unitVec, fiveBox]; omega
            · change fiveBox.cost 2 + unitVec s_idx 2 ≤ _
              have := hpos (S.yRay v₀)
              by_cases hsu : s = u₀
              · have hv : s_idx = 1 := ite_eq_left hsu
                rw [hv]; simp [unitVec, fiveBox]; omega
              · by_cases hsv : s = v₀
                · have hv : s_idx = 2 := by dsimp only [s_idx]; rw [ite_eq_right hsu, ite_eq_left hsv]
                  rw [hv, ← hsv]; simp [unitVec, fiveBox]; omega
                · have hv : s_idx = 3 := by dsimp only [s_idx]; rw [ite_eq_right hsu, ite_eq_right hsv]
                  rw [hv]; simp [unitVec, fiveBox]; omega
            · change fiveBox.cost 3 + unitVec s_idx 3 ≤ _
              have := hpos (S.yRay w₀)
              by_cases hsu : s = u₀
              · have hv : s_idx = 1 := ite_eq_left hsu
                rw [hv]; simp [unitVec, fiveBox]; omega
              · by_cases hsv : s = v₀
                · have hv : s_idx = 2 := by dsimp only [s_idx]; rw [ite_eq_right hsu, ite_eq_left hsv]
                  rw [hv]; simp [unitVec, fiveBox]; omega
                · have hv : s_idx = 3 := by dsimp only [s_idx]; rw [ite_eq_right hsu, ite_eq_right hsv]
                  have hsw : s = w₀ := by
                    rcases fin4_exhaust_four hu₀i hv₀i hw₀i hu₀v₀ hu₀w₀ hv₀w₀ s with hs' | hs' | hs' | hs'
                    · exact (hsi hs').elim
                    · exact (hsu hs').elim
                    · exact (hsv hs').elim
                    · exact hs'
                  rw [hv, ← hsw]; simp [unitVec, fiveBox]; omega

/-- **Master Theorem for Section 7 (`b = 1` with an active triple):**
    Given `a_P = 1`, `b = 1`, and `HasActiveTriple P Q S`, prove
    `Split P Q z ∨ HasConeBox P Q z (S.baseCone l)` for every `l`. -/
theorem marked_tet_section7_box {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hb1 : S.b = 1) (haP1 : S.a P = 1)
    (h3 : HasActiveTriple P Q S) (l : Fin 4) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  have hb : 1 ≤ S.b := by omega
  rcases simplex_facet_width_ge_three hz hNarrow1 hNarrow2 S hb P (Or.inl rfl) with hsp | hreachP3
  · exact Or.inl hsp
  rcases simplex_facet_width_ge_three hz hNarrow1 hNarrow2 S hb Q (Or.inr rfl) with hsp | hreachQ3
  · exact Or.inl hsp
  rcases marked_tet_depth_ge_five hz hpos S hb with hsp | hHx5
  · exact Or.inl hsp
  rcases active_triple_unpack hz hpos S hb1 h3 with hsp |
    ⟨i, j, h, k, hij, hih, hik, hjh, hjk, hhk, hact, hβh, hβk, hβi, hHi3⟩
  · exact Or.inl hsp
  by_cases hDP1 : S.axisLen P j = 1
  · -- **Section 7.2:** unit base `P` stops at `1`.
    rcases triple_beta_ge_two_of_unit_stop hNarrow1 S hb1 haP1 hij hih hik hjh hjk hhk
        hDP1 hβh hβk hβi with hsp | hβi2
    · exact Or.inl hsp
    · by_cases hli : l = i
      · subst l
        exact marked_tet_section7_2_outside_box hz hpos hNarrow2 S hb1 haP1 hij hih hik hjh hjk hhk
          hDP1 hβh hβk hβi2 hHx5
      · exact Or.inr (marked_tet_section7_2_member_box hpos S hb1 hij hih hik hjh hjk hhk
          hDP1 hβh hβk hβi2 hHx5 hHi3 hli)
  · -- `2 ≤ D_P`, hence `D_Q = 1`.
    have hDP2 : 2 ≤ S.axisLen P j := by have := S.axisLen_pos P j; omega
    have hDQ1 : S.axisLen Q j = 1 := hact.resolve_left hDP1
    by_cases haQ1 : S.a Q = 1
    · -- `a_Q = 1` and `D_Q = 1`: swap `(P, Q)` to apply Section 7.2!
      have hz' : InP (Q.add P) z := inP_add_comm hz
      have hpos' : ∀ r, 1 ≤ D (Q.add P) r z := fun r => by rw [D_add_comm]; exact hpos r
      have hNarrow1' : (TetNarrowSumTwo Q ∨ TetNarrowSumTwo P) → Split Q P z :=
        fun h => (hNarrow1 h.symm).flip
      have hNarrow2' : (NarrowSimplexMid Q ∨ NarrowSimplexMid P) → Split Q P z :=
        fun h => (hNarrow2 h.symm).flip
      have hHx5' : 5 ≤ D (Q.add P) S.xRay z := by rw [D_add_comm]; exact hHx5
      have hHi3' : 3 ≤ D (Q.add P) (S.yRay i) z := by rw [D_add_comm]; exact hHi3
      rcases triple_beta_ge_two_of_unit_stop hNarrow1' S hb1 haQ1 hij hih hik hjh hjk hhk
          hDQ1 hβh hβk hβi with hsp | hβi2
      · exact Or.inl hsp.flip
      · by_cases hli : l = i
        · subst l
          rcases marked_tet_section7_2_outside_box hz' hpos' hNarrow2' S hb1 haQ1 hij hih hik hjh hjk hhk
              hDQ1 hβh hβk hβi2 hHx5' with hsp | hbox
          · exact Or.inl hsp.flip
          · exact Or.inr hbox.symm
        · exact Or.inr (marked_tet_section7_2_member_box hpos' S hb1 hij hih hik hjh hjk hhk
            hDQ1 hβh hβk hβi2 hHx5' hHi3' hli).symm
    · -- **Section 7.1:** `a_P = 1, 2 ≤ D_P, D_Q = 1, 2 ≤ a_Q`.
      have haQ2 : 2 ≤ S.a Q := by have := S.a_pos Q j; omega
      exact marked_tet_section7_1_box hpos hNarrow2 S hb1 hij hih hik hjh hjk hhk
        haP1 hDP2 hDQ1 haQ2 hβh hβk hβi hreachP3 hreachQ3 hHx5 l

/-! ### 7. Master Theorem for Marked Tetrahedra (Sections 6 & 7 Combined) -/

/-- **Master Theorem for Marked Tetrahedra (Sections 6 & 7 of `Oda_4D_Simplified.tex`):**
    At any marked tetrahedron `S` (`S.a P = 1 ∨ S.a Q = 1`) of a smooth 4D polytope pair `(P, Q)`
    with strictly positive target `z ∈ (P + Q) ∩ ℤ^4`, for every base vertex `S.baseCone l` (`l : Fin 4`),
    either `z` splits (`Split P Q z`) or a unimodular 4D box template fits at `S.baseCone l`
    (`HasConeBox P Q z (S.baseCone l)`). -/
theorem marked_tetrahedron_box_or_split {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z)
    (hNarrow2 : (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z)
    (S : SimplexFacet F) (hmark : S.a P = 1 ∨ S.a Q = 1) (l : Fin 4) :
    Split P Q z ∨ HasConeBox P Q z (S.baseCone l) := by
  rcases marked_tet_slope_pos hz S hmark with hsp | hb
  · exact Or.inl hsp
  · have hwlog : ∀ (A B : SmoothPolytopeD F),
        InP (A.add B) z → (∀ r, 1 ≤ D (A.add B) r z) →
        ((TetNarrowSumTwo A ∨ TetNarrowSumTwo B) → Split A B z) →
        ((NarrowSimplexMid A ∨ NarrowSimplexMid B) → Split A B z) →
        S.a A = 1 → Split A B z ∨ HasConeBox A B z (S.baseCone l) := by
      intro A B hz' hpos' hN1' hN2' haA1
      by_cases h6 : 2 ≤ S.b ∨ ¬ HasActiveTriple A B S
      · exact marked_tet_section6_box hz' hpos' hN1' hN2' S hb haA1 h6 l
      · push Not at h6
        have hb1 : S.b = 1 := by omega
        exact marked_tet_section7_box hz' hpos' hN1' hN2' S hb1 haA1 h6.2 l
    rcases hmark with haP1 | haQ1
    · exact hwlog P Q hz hpos hNarrow1 hNarrow2 haP1
    · rcases hwlog Q P (inP_add_comm hz)
          (fun r => by rw [D_add_comm]; exact hpos r)
          (fun h => (hNarrow1 h.symm).flip)
          (fun h => (hNarrow2 h.symm).flip) haQ1 with hsp | hbox
      · exact Or.inl hsp.flip
      · exact Or.inr hbox.symm

end Oda4D
