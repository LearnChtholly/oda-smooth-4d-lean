/-
  Oda4D/SingleMarkPos.lean
  Formalization of Section 9 (`rule`) and Section 10 (`positive`) of `Oda_4D_Simplified.tex`:
  - Section 0: Local box predicate `HasBoxAt`, `SumTwoNarrow`, and smooth-cone/vertex helpers.
  - Section 1: Marked triangle configuration `TriConfig` (with trivial `TriConfig.swap` for
    Section 11 reuse), ordinary vs. shared labels, `shared_unit_triangle`, positivity of
    coefficients toward ordinary labels, and `transfer_test` wrappers.
  - Section 2: Lemma `smallmax` (`smallmax_prism`, `smallmax_split_of_Ht_le_2`).
  - Section 3: Section 9.1 — Lemma `transfer` (`shared_label_transfer`) via `several_height_criteria`.
  - Section 4: Sections 9.2–9.3 — Primary facets, collapse geometry, and Lemma `collapse-cap`
    (`collapse_capacity`) + Eq. (16) diagonal.
  - Section 5: Section 9.4 — Lemma `matchlem` (`match_receivers`) & Corollary `plaincor`
    (`plain_basis_ordinary_check`).
  - Section 6: Section 10.3 — Unified Proposition `extras-prop` (`double_contraction_box`)
    for both `c > 0` and `c = 0` (all ordinary) and all `D_L ≥ 1`.
  - Section 7: Sections 10.1–10.2 — Lemma `dirred` (`direction_reduction`), `shiftedTri` /
    `plainTri` boxes, and `single_mark_positive_box_or_split`.
-/
import Oda4D.Defs
import Oda4D.Combinatorics
import Oda4D.Geometry
import Oda4D.Criteria
import Oda4D.BoxTemplates
import Oda4D.LinkFan4D
import Oda4D.Slices

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  mem_convexHull_range_iff_exists_weights)

/-! ### 0. Local Box Predicate, Narrow Condition, and Core Fan/Vertex Helpers -/

/-- A local unimodular 4D box placement exists at maximal cone `σ` for `(P, Q, z)`. -/
def HasBoxAt {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) (σ : F.ConeIdx) : Prop :=
  ∃ (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4),
    (∀ S : Finset (Fin 4), InP P (chartPt P σ (fun j => T.pCorner S (π.symm j)))) ∧
    (∀ S : Finset (Fin 4), InP Q (chartPt Q σ (fun j => T.qCorner S (π.symm j)))) ∧
    (∀ k : Fin 4, T.cost k ≤ D (P.add Q) (F.coneRays σ (π k)) z)

lemma HasBoxAt.symm {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (h : HasBoxAt Q P z σ) : HasBoxAt P Q z σ := by
  obtain ⟨B, π, hQ, hP, hcost⟩ := h
  refine ⟨B.swap, π, hP, hQ, fun k => ?_⟩
  have hc : D (Q.add P) (F.coneRays σ (π k)) z = D (P.add Q) (F.coneRays σ (π k)) z := by
    simp only [D, SmoothPolytopeD.add]; ring
  simpa [hc] using hcost k

/-- Proposition 4.1(1) (`narrow`(1)): at least three distinct primitive facet slacks on `L`
    have constant sum `2`. (Definitionally equal to `NarrowSumTwo`.) -/
abbrev SumTwoNarrow {F : SmoothFanD 4} (L : SmoothPolytopeD F) : Prop :=
  ∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D L r x = 2

lemma sumTwoNarrow_of_three {F : SmoothFanD 4} {L : SmoothPolytopeD F}
    {r₁ r₂ r₃ : F.RayIdx} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hsum : ∀ x : Fin 4 → ℤ, D L r₁ x + D L r₂ x + D L r₃ x = 2) :
    SumTwoNarrow L := by
  refine ⟨{r₁, r₂, r₃}, ?_, fun x => ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · rw [Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    linarith [hsum x]

lemma D_add_comm_tri {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (z : Fin d → ℤ) : D (Q.add P) r z = D (P.add Q) r z := by
  simp only [D, SmoothPolytopeD.add]; ring

lemma D_add_pt_tri {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (p q : Fin d → ℤ) : D (P.add Q) r (p + q) = D P r p + D Q r q := by
  simp only [D, SmoothPolytopeD.add, intPairing_add_right]; ring

/-- If `¬ TwoPlanes4D L r`, then facet slack `r` reaches at least `2` at some vertex of `L`. -/
lemma reaches_two_of_not_twoPlanes {F : SmoothFanD 4} {L : SmoothPolytopeD F} {r : F.RayIdx}
    (hno : ¬ TwoPlanes4D L r) : ∃ σ : F.ConeIdx, 2 ≤ D L r (L.vertex σ) := by
  by_contra hall
  push Not at hall
  refine hno ⟨1, by omega, fun σ => ?_⟩
  have h0 := InP.vert L σ r
  have h1 := hall σ
  omega

/-- Two cones with the same vertex on `L` share the exact same set of incident rays. -/
lemma same_coneRays_of_vertex_eq {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    {σ₁ σ₂ : F.ConeIdx} (hv : L.vertex σ₁ = L.vertex σ₂) (r : F.RayIdx) :
    (∃ j : Fin d, F.coneRays σ₁ j = r) ↔ (∃ j : Fin d, F.coneRays σ₂ j = r) := by
  constructor
  · rintro ⟨j, rfl⟩
    exact exists_coneRay_of_D_eq_zero (L := L) (by rw [← hv, D_tight])
  · rintro ⟨j, rfl⟩
    exact exists_coneRay_of_D_eq_zero (L := L) (by rw [hv, D_tight])

/-- A vertex `L.vertex σ` is an extreme point of `L.toSet`: if it equals a strict convex
    combination `a • x + b • y` with `x, y ∈ L.toSet`, then `x = L.vertex σ` and `y = L.vertex σ`. -/
lemma eq_vertex_of_strict_convex_comb {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    {σ : F.ConeIdx} {x y : Fin d → ℝ} {a b : ℝ}
    (hx : x ∈ L.toSet) (hy : y ∈ L.toSet) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (heq : a • x + b • y = toReal (L.vertex σ)) :
    x = toReal (L.vertex σ) ∧ y = toReal (L.vertex σ) := by
  have hslack : ∀ j : Fin d, DR L (F.coneRays σ j) x = 0 ∧ DR L (F.coneRays σ j) y = 0 := by
    intro j
    have h0 : DR L (F.coneRays σ j) (a • x + b • y) = 0 := by rw [heq, DR_tight]
    rw [DR_convex_comb L _ hab] at h0
    have hxj : 0 ≤ DR L (F.coneRays σ j) x := mem_toSet_iff_DR.mp hx _
    have hyj : 0 ≤ DR L (F.coneRays σ j) y := mem_toSet_iff_DR.mp hy _
    constructor <;> nlinarith
  have hxeq : x = toReal (L.vertex σ) := by
    rw [← chartPtR_coords L σ x, ← chartPtR_coords L σ (toReal (L.vertex σ))]
    congr 1; ext j; rw [(hslack j).1, DR_tight]
  have hyeq : y = toReal (L.vertex σ) := by
    rw [← chartPtR_coords L σ y, ← chartPtR_coords L σ (toReal (L.vertex σ))]
    congr 1; ext j; rw [(hslack j).2, DR_tight]
  exact ⟨hxeq, hyeq⟩

/-- Returning edge step from `F.adj σ j` along `oppIdx F σ j` is `-F.edgeStep σ j`. -/
lemma edgeStep_adj_oppIdx {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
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
      · have hne : k ≠ oppIdx F σ j := by
          intro h; subst h; exact oppRay_ne_coneRays F σ j l hkl.symm
        simp [hne, hkl, D_tight]
    rw [← hfun]; exact hc.symm
  have h1 : L.vertex σ = L.vertex (F.adj σ j) + L.edgeLength σ j • F.edgeStep (F.adj σ j) (oppIdx F σ j) := by
    simpa [chartPt] using hback
  have h2 : L.vertex (F.adj σ j) = L.vertex σ + L.edgeLength σ j • F.edgeStep σ j :=
    L.vertex_adj_eq σ j
  have hlen : 1 ≤ L.edgeLength σ j := L.edgeLength_pos σ j
  ext k
  have hk1 := congrFun h1 k; have hk2 := congrFun h2 k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hk1 hk2 ⊢
  nlinarith

/-- Given `j : Fin 3`, pick the other two distinct labels `i, k : Fin 3`. -/
lemma fin3_other_two (j : Fin 3) :
    ∃ i k : Fin 3, i ≠ j ∧ k ≠ j ∧ i ≠ k ∧ ∀ r : Fin 3, r = j ∨ r = i ∨ r = k := by
  fin_cases j
  · exact ⟨1, 2, by decide, by decide, by decide, fun r => by fin_cases r <;> decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun r => by fin_cases r <;> decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun r => by fin_cases r <;> decide⟩

/-- Given two distinct labels `j ≠ i` in `Fin 3`, find the unique third label `k`. -/
lemma fin3_third {j i : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ j ∧ k ≠ i ∧ ∀ r : Fin 3, r = j ∨ r = i ∨ r = k := by
  fin_cases j <;> fin_cases i
  all_goals try exact absurd rfl hij
  · exact ⟨2, by decide, by decide, fun r => by fin_cases r <;> decide⟩
  · exact ⟨1, by decide, by decide, fun r => by fin_cases r <;> decide⟩
  · exact ⟨2, by decide, by decide, fun r => by fin_cases r <;> decide⟩
  · exact ⟨0, by decide, by decide, fun r => by fin_cases r <;> decide⟩
  · exact ⟨1, by decide, by decide, fun r => by fin_cases r <;> decide⟩
  · exact ⟨0, by decide, by decide, fun r => by fin_cases r <;> decide⟩

lemma fin3_sum_three {M : Type*} [AddCommMonoid M] {j i k : Fin 3}
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) (f : Fin 3 → M) :
    ∑ r : Fin 3, f r = f j + f i + f k := by
  have hall : ({j, i, k} : Finset (Fin 3)) = Finset.univ := by
    ext r; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    fin_cases j <;> fin_cases i <;> fin_cases k <;> fin_cases r <;>
      first | exact absurd rfl hij | exact absurd rfl hkj | exact absurd rfl hik | decide
  rw [← hall, Finset.sum_insert (by simp [hij.symm, hkj.symm]),
    Finset.sum_insert (by simp [hik]), Finset.sum_singleton, add_assoc]

/-! ### 1. Marked Triangle Configuration (`TriConfig`) and Shared/Ordinary Labels -/

/-- A triangular 2-face configuration on a 4D smooth complete fan `F`, with containing facet
    slacks `xRay, tRay`, side mass rays `yRay : Fin 3 → F.RayIdx`, common-fan slopes `b, c`
    satisfying `∑_i yRay_i = b • xRay + c • tRay`, and base vertex cones `baseCone j`.
    Designed so `TriConfig.swap` swaps `(xRay, b)` and `(tRay, c)` cleanly for Section 11. -/
structure TriConfig (F : SmoothFanD 4) where
  xRay : F.RayIdx
  tRay : F.RayIdx
  yRay : Fin 3 → F.RayIdx
  b : ℤ
  c : ℤ
  ray_sum : ∑ i : Fin 3, F.ray (yRay i) = b • F.ray xRay + c • F.ray tRay
  baseCone : Fin 3 → F.ConeIdx
  xIdx : Fin 3 → Fin 4
  tIdx : Fin 3 → Fin 4
  yIdx : ∀ j i : Fin 3, i ≠ j → Fin 4
  coneRays_xIdx : ∀ j : Fin 3, F.coneRays (baseCone j) (xIdx j) = xRay
  coneRays_tIdx : ∀ j : Fin 3, F.coneRays (baseCone j) (tIdx j) = tRay
  coneRays_yIdx : ∀ (j i : Fin 3) (h : i ≠ j), F.coneRays (baseCone j) (yIdx j i h) = yRay i
  yRay_not_mem : ∀ (j : Fin 3) (l : Fin 4), F.coneRays (baseCone j) l ≠ yRay j
  xRay_ne_tRay : xRay ≠ tRay

namespace TriConfig

variable {F : SmoothFanD 4}

/-- Exchange the two containing directions `(x, b) ↔ (t, c)`. -/
def swap (T : TriConfig F) : TriConfig F where
  xRay := T.tRay
  tRay := T.xRay
  yRay := T.yRay
  b := T.c
  c := T.b
  ray_sum := by rw [add_comm]; exact T.ray_sum
  baseCone := T.baseCone
  xIdx := T.tIdx
  tIdx := T.xIdx
  yIdx := T.yIdx
  coneRays_xIdx := T.coneRays_tIdx
  coneRays_tIdx := T.coneRays_xIdx
  coneRays_yIdx := T.coneRays_yIdx
  yRay_not_mem := T.yRay_not_mem
  xRay_ne_tRay := T.xRay_ne_tRay.symm

@[simp] lemma swap_swap (T : TriConfig F) : T.swap.swap = T := by
  cases T; rfl

lemma yRay_ne_xRay (T : TriConfig F) (j : Fin 3) : T.yRay j ≠ T.xRay := fun h =>
  T.yRay_not_mem j (T.xIdx j) (by rw [T.coneRays_xIdx j, h])

lemma yRay_ne_tRay (T : TriConfig F) (j : Fin 3) : T.yRay j ≠ T.tRay := fun h =>
  T.yRay_not_mem j (T.tIdx j) (by rw [T.coneRays_tIdx j, h])

lemma yRay_injective (T : TriConfig F) : Function.Injective T.yRay := by
  intro i j hij
  by_contra hne
  exact T.yRay_not_mem j (T.yIdx j i hne) (by rw [T.coneRays_yIdx j i hne, hij])

lemma xIdx_ne_tIdx (T : TriConfig F) (j : Fin 3) : T.xIdx j ≠ T.tIdx j := fun h =>
  T.xRay_ne_tRay (by rw [← T.coneRays_xIdx j, ← T.coneRays_tIdx j, h])

lemma xIdx_ne_yIdx (T : TriConfig F) {j i : Fin 3} (hij : i ≠ j) :
    T.xIdx j ≠ T.yIdx j i hij := fun h =>
  (T.yRay_ne_xRay i).symm (by rw [← T.coneRays_xIdx j, ← T.coneRays_yIdx j i hij, h])

lemma tIdx_ne_yIdx (T : TriConfig F) {j i : Fin 3} (hij : i ≠ j) :
    T.tIdx j ≠ T.yIdx j i hij := fun h =>
  (T.yRay_ne_tRay i).symm (by rw [← T.coneRays_tIdx j, ← T.coneRays_yIdx j i hij, h])

lemma yIdx_ne_yIdx (T : TriConfig F) {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    T.yIdx j i hij ≠ T.yIdx j k hkj := fun h =>
  hik (T.yRay_injective (by rw [← T.coneRays_yIdx j i hij, ← T.coneRays_yIdx j k hkj, h]))

/-- Canonical coordinate permutation `Fin 4 ≃ Fin 4` at `T.baseCone j` mapping
    `(0, 1, 2, 3) ↦ (xIdx j, tIdx j, yIdx j i, yIdx j k)`. -/
def chartPerm (T : TriConfig F) (j i k : Fin 3)
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) : Fin 4 ≃ Fin 4 :=
  equivOfFour (T.xIdx j) (T.tIdx j) (T.yIdx j i hij) (T.yIdx j k hkj)
    (T.xIdx_ne_tIdx j) (T.xIdx_ne_yIdx hij) (T.xIdx_ne_yIdx hkj)
    (T.tIdx_ne_yIdx hij) (T.tIdx_ne_yIdx hkj) (T.yIdx_ne_yIdx hij hkj hik)

lemma coneRays_chartPerm (T : TriConfig F) (j i k : Fin 3)
    (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    let π := T.chartPerm j i k hij hkj hik
    F.coneRays (T.baseCone j) (π 0) = T.xRay ∧
    F.coneRays (T.baseCone j) (π 1) = T.tRay ∧
    F.coneRays (T.baseCone j) (π 2) = T.yRay i ∧
    F.coneRays (T.baseCone j) (π 3) = T.yRay k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [chartPerm] using T.coneRays_xIdx j
  · simpa [chartPerm] using T.coneRays_tIdx j
  · simpa [chartPerm] using T.coneRays_yIdx j i hij
  · simpa [chartPerm] using T.coneRays_yIdx j k hkj

/-- Base triangle edge length `a_L` on a polytope `L`. -/
def a (T : TriConfig F) (L : SmoothPolytopeD F) : ℤ :=
  (∑ i : Fin 3, L.h (T.yRay i)) - T.b * L.h T.xRay - T.c * L.h T.tRay

@[simp] lemma a_swap (T : TriConfig F) (L : SmoothPolytopeD F) :
    T.swap.a L = T.a L := by
  simp only [a, swap]; ring

lemma a_add (T : TriConfig F) (P Q : SmoothPolytopeD F) :
    T.a (P.add Q) = T.a P + T.a Q := by
  simp only [a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring

/-- Integer mass identity: `∑ i, y_i(p) = a_L + b * x(p) + c * t(p)`. -/
lemma mass_sum (T : TriConfig F) (L : SmoothPolytopeD F) (p : Fin 4 → ℤ) :
    ∑ i : Fin 3, D L (T.yRay i) p = T.a L + T.b * D L T.xRay p + T.c * D L T.tRay p := by
  unfold D a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin 3, intPairing (F.ray (T.yRay i)) p
      = T.b * intPairing (F.ray T.xRay) p + T.c * intPairing (F.ray T.tRay) p := by
    unfold intPairing
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin 4, ∑ i : Fin 3, F.ray (T.yRay i) k * p k
        = (T.b * F.ray T.xRay k + T.c * F.ray T.tRay k) * p k := by
      intro k
      rw [← Finset.sum_mul]
      have hk := congrFun T.ray_sum k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [hk]
    rw [Finset.sum_congr rfl fun k _ => hsum k, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hpair]; ring

/-- Real mass identity: `∑ i, y_i(x) = a_L + b * x + c * t`. -/
lemma mass_sum_real (T : TriConfig F) (L : SmoothPolytopeD F) (x : Fin 4 → ℝ) :
    ∑ i : Fin 3, DR L (T.yRay i) x
      = (T.a L : ℝ) + (T.b : ℝ) * DR L T.xRay x + (T.c : ℝ) * DR L T.tRay x := by
  unfold DR a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin 3, pairing (toReal (F.ray (T.yRay i))) x
      = (T.b : ℝ) * pairing (toReal (F.ray T.xRay)) x
        + (T.c : ℝ) * pairing (toReal (F.ray T.tRay)) x := by
    rw [← pairing_sum_left, ← toReal_sum, T.ray_sum, toReal_add, toReal_smul, toReal_smul,
      pairing_add_left, pairing_smul_left, pairing_smul_left]
  rw [hpair]; push_cast; ring

lemma a_pos (T : TriConfig F) (L : SmoothPolytopeD F) : 1 ≤ T.a L := by
  have hlt := L.vertex_strict (T.baseCone 0) (T.yRay 0) (T.yRay_not_mem 0)
  have hsum := T.mass_sum L (L.vertex (T.baseCone 0))
  have hx0 : D L T.xRay (L.vertex (T.baseCone 0)) = 0 := by rw [← T.coneRays_xIdx 0, D_tight]
  have ht0 : D L T.tRay (L.vertex (T.baseCone 0)) = 0 := by rw [← T.coneRays_tIdx 0, D_tight]
  have hy1 : D L (T.yRay 1) (L.vertex (T.baseCone 0)) = 0 := by
    rw [← T.coneRays_yIdx 0 1 (by decide), D_tight]
  have hy2 : D L (T.yRay 2) (L.vertex (T.baseCone 0)) = 0 := by
    rw [← T.coneRays_yIdx 0 2 (by decide), D_tight]
  rw [Fin.sum_univ_three, hx0, ht0, hy1, hy2] at hsum
  unfold D at hsum; omega

/-- Two real points with the same `x, t` and `y_r` (`r ≠ j`) slacks coincide. -/
lemma eq_of_DR_tri_eq (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) {p q : Fin 4 → ℝ}
    (hx : DR L T.xRay p = DR L T.xRay q) (ht : DR L T.tRay p = DR L T.tRay q)
    (hy : ∀ r : Fin 3, r ≠ j → DR L (T.yRay r) p = DR L (T.yRay r) q) : p = q := by
  obtain ⟨i, k, hij, hkj, hik, _⟩ := fin3_other_two j
  let π := T.chartPerm j i k hij hkj hik
  have hπ := T.coneRays_chartPerm j i k hij hkj hik
  dsimp only at hπ
  rw [← chartPtR_coords L (T.baseCone j) p, ← chartPtR_coords L (T.baseCone j) q]
  congr 1; ext idx
  obtain ⟨m, rfl⟩ := π.surjective idx
  fin_cases m
  · simpa [π, hπ.1] using hx
  · simpa [π, hπ.2.1] using ht
  · simpa [π, hπ.2.2.1] using hy i hij
  · simpa [π, hπ.2.2.2] using hy k hkj

/-- Two integer points with the same `x, t` and `y_r` (`r ≠ j`) slacks coincide. -/
lemma eq_of_D_tri_eq (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) {p q : Fin 4 → ℤ}
    (hx : D L T.xRay p = D L T.xRay q) (ht : D L T.tRay p = D L T.tRay q)
    (hy : ∀ r : Fin 3, r ≠ j → D L (T.yRay r) p = D L (T.yRay r) q) : p = q := by
  apply toReal_injective
  refine T.eq_of_DR_tri_eq L j (by simp [DR_toReal, hx]) (by simp [DR_toReal, ht])
    (fun r hr => by simp [DR_toReal, hy r hr])

/-- Convert a real point in `L.toSet` with integer slacks `(c 0, c 1, c 2, c 3)` on
    `(xRay, tRay, yRay i, yRay k)` into `InP L` at `T.baseCone l`. -/
lemma inP_baseCone_of_slice (T : TriConfig F) (L : SmoothPolytopeD F)
    (l i k : Fin 3) (hil : i ≠ l) (hkl : k ≠ l) (hik : i ≠ k)
    (c : Fin 4 → ℤ)
    (hex : ∃ pt ∈ L.toSet,
      DR L T.xRay pt = (c 0 : ℝ) ∧ DR L T.tRay pt = (c 1 : ℝ) ∧
      DR L (T.yRay i) pt = (c 2 : ℝ) ∧ DR L (T.yRay k) pt = (c 3 : ℝ)) :
    let π := T.chartPerm l i k hil hkl hik
    InP L (chartPt L (T.baseCone l) (fun j => c (π.symm j))) := by
  intro π
  obtain ⟨pt, hptL, hptx, hptt, hpti, hptk⟩ := hex
  have hπ := T.coneRays_chartPerm l i k hil hkl hik
  dsimp only at hπ
  have hcoords : ∀ j : Fin 4, DR L (F.coneRays (T.baseCone l) j) pt = (c (π.symm j) : ℝ) := by
    intro j
    obtain ⟨m, rfl⟩ := π.surjective j
    simp only [Equiv.symm_apply_apply]
    fin_cases m
    · simpa [π, hπ.1] using hptx
    · simpa [π, hπ.2.1] using hptt
    · simpa [π, hπ.2.2.1] using hpti
    · simpa [π, hπ.2.2.2] using hptk
  exact (inP_of_mem_toSet_int_slacks hptL (fun j => c (π.symm j)) hcoords).2

/-! #### Pure polygons, primary facets, and ordinary vs. shared labels -/

/-- Integer point on the pure polygon `D_j` at coordinates `(x, t)` (with `y_r = 0` for `r ≠ j`). -/
def purePt (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) : Fin 4 → ℤ :=
  twoFacePt L (T.baseCone j) (T.xIdx j) (T.tIdx j) x t

/-- Real point on the pure polygon `D_j` at coordinates `(x, t)`. -/
def purePtR (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℝ) : Fin 4 → ℝ :=
  twoFacePtR L (T.baseCone j) (T.xIdx j) (T.tIdx j) x t

lemma toReal_purePt (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) :
    toReal (T.purePt L j x t) = T.purePtR L j (x : ℝ) (t : ℝ) :=
  toReal_twoFacePt L (T.baseCone j) (T.xIdx j) (T.tIdx j) x t

lemma purePt_swap (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) :
    T.swap.purePt L j t x = T.purePt L j x t := by
  unfold purePt twoFacePt swap
  congr 1; ext l
  have hne := T.xIdx_ne_tIdx j
  by_cases hx : l = T.xIdx j
  · subst hx; simp [hne]
  · by_cases ht : l = T.tIdx j
    · subst ht; simp [hx]
    · simp [hx, ht]

lemma purePtR_swap (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℝ) :
    T.swap.purePtR L j t x = T.purePtR L j x t := by
  unfold purePtR twoFacePtR swap
  congr 1; ext l
  have hne := T.xIdx_ne_tIdx j
  by_cases hx : l = T.xIdx j
  · subst hx; simp [hne]
  · by_cases ht : l = T.tIdx j
    · subst ht; simp [hx]
    · simp [hx, ht]

@[simp] lemma DR_xRay_purePtR (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℝ) :
    DR L T.xRay (T.purePtR L j x t) = x := by
  unfold purePtR twoFacePtR
  rw [← T.coneRays_xIdx j, DR_chartPtR_coneRay]; simp

@[simp] lemma DR_tRay_purePtR (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℝ) :
    DR L T.tRay (T.purePtR L j x t) = t := by
  unfold purePtR twoFacePtR
  rw [← T.coneRays_tIdx j, DR_chartPtR_coneRay]; simp [(T.xIdx_ne_tIdx j).symm]

lemma DR_yRay_purePtR_ne (T : TriConfig F) (L : SmoothPolytopeD F) {j r : Fin 3} (hrj : r ≠ j)
    (x t : ℝ) : DR L (T.yRay r) (T.purePtR L j x t) = 0 := by
  unfold purePtR twoFacePtR
  rw [← T.coneRays_yIdx j r hrj, DR_chartPtR_coneRay]
  simp [(T.xIdx_ne_yIdx hrj).symm, (T.tIdx_ne_yIdx hrj).symm]

lemma DR_yRay_purePtR_self (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℝ) :
    DR L (T.yRay j) (T.purePtR L j x t) = (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t := by
  have hsum := T.mass_sum_real L (T.purePtR L j x t)
  rw [T.DR_xRay_purePtR, T.DR_tRay_purePtR, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
  have hrest : ∑ r ∈ Finset.univ.erase j, DR L (T.yRay r) (T.purePtR L j x t) = 0 :=
    Finset.sum_eq_zero fun r hr => T.DR_yRay_purePtR_ne L (Finset.mem_erase.mp hr).1 x t
  linarith

@[simp] lemma D_xRay_purePt (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) :
    D L T.xRay (T.purePt L j x t) = x := by
  have h := T.DR_xRay_purePtR L j (x : ℝ) (t : ℝ)
  rw [← T.toReal_purePt, DR_toReal] at h; exact_mod_cast h

@[simp] lemma D_tRay_purePt (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) :
    D L T.tRay (T.purePt L j x t) = t := by
  have h := T.DR_tRay_purePtR L j (x : ℝ) (t : ℝ)
  rw [← T.toReal_purePt, DR_toReal] at h; exact_mod_cast h

lemma D_yRay_purePt_ne (T : TriConfig F) (L : SmoothPolytopeD F) {j r : Fin 3} (hrj : r ≠ j)
    (x t : ℤ) : D L (T.yRay r) (T.purePt L j x t) = 0 := by
  have h := T.DR_yRay_purePtR_ne L hrj (x : ℝ) (t : ℝ)
  rw [← T.toReal_purePt, DR_toReal] at h; exact_mod_cast h

lemma D_yRay_purePt_self (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) :
    D L (T.yRay j) (T.purePt L j x t) = T.a L + T.b * x + T.c * t := by
  have h := T.DR_yRay_purePtR_self L j (x : ℝ) (t : ℝ)
  rw [← T.toReal_purePt, DR_toReal] at h
  have hcast : ((D L (T.yRay j) (T.purePt L j x t) : ℤ) : ℝ)
      = ((T.a L + T.b * x + T.c * t : ℤ) : ℝ) := by simpa using h
  exact_mod_cast hcast

/-- Lattice length of the pure `x`-axis of label `j` on `L`. -/
def xLen (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : ℤ :=
  L.edgeLength (T.baseCone j) (T.xIdx j)

/-- Lattice length of the pure `t`-axis of label `j` on `L`. -/
def tLen (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : ℤ :=
  L.edgeLength (T.baseCone j) (T.tIdx j)

lemma xLen_pos (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : 1 ≤ T.xLen L j :=
  L.edgeLength_pos (T.baseCone j) (T.xIdx j)

lemma tLen_pos (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : 1 ≤ T.tLen L j :=
  L.edgeLength_pos (T.baseCone j) (T.tIdx j)

@[simp] lemma xLen_swap (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) :
    T.swap.xLen L j = T.tLen L j := rfl

@[simp] lemma tLen_swap (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) :
    T.swap.tLen L j = T.xLen L j := rfl

lemma purePtR_mem_xAxis (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) {x : ℝ}
    (hx0 : 0 ≤ x) (hxle : x ≤ (T.xLen L j : ℝ)) : T.purePtR L j x 0 ∈ L.toSet := by
  have hmem := edge_point_mem L (T.baseCone j) (T.xIdx j) hx0 hxle
  convert hmem using 1
  unfold purePtR twoFacePtR chartPtR
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (T.xIdx j))]
  have hrest : ∑ l ∈ Finset.univ.erase (T.xIdx j),
      (if l = T.xIdx j then x else if l = T.tIdx j then (0 : ℝ) else 0) •
        toReal (F.edgeStep (T.baseCone j) l) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have hne := (Finset.mem_erase.mp hl).1
      simp [hne]
  rw [hrest, add_zero]; simp

lemma purePtR_mem_tAxis (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) {t : ℝ}
    (ht0 : 0 ≤ t) (htle : t ≤ (T.tLen L j : ℝ)) : T.purePtR L j 0 t ∈ L.toSet := by
  rw [← T.purePtR_swap L j 0 t]
  exact T.swap.purePtR_mem_xAxis L j ht0 htle

/-- Primary facet ray at the pure `x`-endpoint of label `j` (pure fan data). -/
def primRay (T : TriConfig F) (j : Fin 3) : F.RayIdx :=
  oppRay F (T.baseCone j) (T.xIdx j)

/-- Slope `p_j` of the primary facet at label `j` with respect to `t` (pure fan data). -/
def p (T : TriConfig F) (j : Fin 3) : ℤ :=
  -E F (T.primRay j) (F.edgeStep (T.baseCone j) (T.tIdx j))

/-- Receiver coefficient `β_r^j` of the primary facet at label `j` (pure fan data, `β_j^j = 0`). -/
def β (T : TriConfig F) (j r : Fin 3) : ℤ :=
  if h : r = j then 0 else -E F (T.primRay j) (F.edgeStep (T.baseCone j) (T.yIdx j r h))

@[simp] lemma β_self (T : TriConfig F) (j : Fin 3) : T.β j j = 0 := by simp [β]

/-- Exact affine expansion of the primary facet slack `primRay j` in real coordinates. -/
lemma DR_primRay_eq (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (x : Fin 4 → ℝ) :
    DR L (T.primRay j) x = (T.xLen L j : ℝ) - DR L T.xRay x + (T.p j : ℝ) * DR L T.tRay x +
      ∑ r : Fin 3, (T.β j r : ℝ) * DR L (T.yRay r) x := by
  obtain ⟨i, k, hij, hkj, hik, _⟩ := fin3_other_two j
  let π := T.chartPerm j i k hij hkj hik
  have hπ := T.coneRays_chartPerm j i k hij hkj hik
  unfold primRay xLen
  rw [DR_oppRay_eq L (T.baseCone j) (T.xIdx j) x, T.coneRays_xIdx j]
  have herase : Finset.univ.erase (T.xIdx j) = {T.tIdx j, T.yIdx j i hij, T.yIdx j k hkj} := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨m, rfl⟩ := π.surjective l
    fin_cases m
    · simp [π, chartPerm, T.xIdx_ne_tIdx j, T.xIdx_ne_yIdx hij, T.xIdx_ne_yIdx hkj]
    · simp [π, chartPerm, (T.xIdx_ne_tIdx j).symm]
    · simp [π, chartPerm, (T.xIdx_ne_yIdx hij).symm]
    · simp [π, chartPerm, (T.xIdx_ne_yIdx hkj).symm]
  rw [herase, Finset.sum_insert (by simp [T.tIdx_ne_yIdx hij, T.tIdx_ne_yIdx hkj]),
    Finset.sum_insert (by simp [T.yIdx_ne_yIdx hij hkj hik]), Finset.sum_singleton,
    T.coneRays_tIdx j, T.coneRays_yIdx j i hij, T.coneRays_yIdx j k hkj,
    fin3_sum_three hij hkj hik, T.β_self]
  simp only [β, hij, hkj, ↓reduceDIte, Int.cast_zero, zero_mul, zero_add]
  unfold p primRay
  push_cast; ring

/-- Integer version of `DR_primRay_eq`. -/
lemma D_primRay_eq (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (q : Fin 4 → ℤ) :
    D L (T.primRay j) q = T.xLen L j - D L T.xRay q + T.p j * D L T.tRay q +
      ∑ r : Fin 3, T.β j r * D L (T.yRay r) q := by
  have h := T.DR_primRay_eq L j (toReal q)
  simp only [DR_toReal] at h
  have hcast : ((D L (T.primRay j) q : ℤ) : ℝ)
      = ((T.xLen L j - D L T.xRay q + T.p j * D L T.tRay q +
          ∑ r : Fin 3, T.β j r * D L (T.yRay r) q : ℤ) : ℝ) := by
    simpa [Int.cast_sum] using h
  exact_mod_cast hcast

/-- Label `j` is ordinary on `(P, Q)` if `(1, 1) ∈ D_j` on both `P` and `Q`. -/
def IsOrdinary (T : TriConfig F) (P Q : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  InP P (T.purePt P j 1 1) ∧ InP Q (T.purePt Q j 1 1)

/-- Label `j` is shared on `(P, Q)` if `(1, 1) ∉ D_j` on at least one side. -/
def IsShared (T : TriConfig F) (P Q : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  ¬ T.IsOrdinary P Q j

lemma isOrdinary_symm (T : TriConfig F) {P Q : SmoothPolytopeD F} {j : Fin 3}
    (h : T.IsOrdinary P Q j) : T.IsOrdinary Q P j := ⟨h.2, h.1⟩

lemma isShared_symm (T : TriConfig F) {P Q : SmoothPolytopeD F} {j : Fin 3}
    (h : T.IsShared P Q j) : T.IsShared Q P j := fun ho => h ho.symm

lemma isOrdinary_swap (T : TriConfig F) (P Q : SmoothPolytopeD F) (j : Fin 3) :
    T.swap.IsOrdinary P Q j ↔ T.IsOrdinary P Q j := by
  simp only [IsOrdinary, purePt_swap]

lemma isShared_swap (T : TriConfig F) (P Q : SmoothPolytopeD F) (j : Fin 3) :
    T.swap.IsShared P Q j ↔ T.IsShared P Q j := by
  simp only [IsShared, isOrdinary_swap]

/-! #### Transfer test (`Lemma pay`) wrapper for `TriConfig` -/

/-- **Transfer test (`Lemma pay`) on a fixed `(x, t)` section of `T`:**
    Given nonnegative real masses `Y` summing to `A = a_L + b*x + c*t > 0`, if every supported
    label `j` (`Y j > 0`) has a point of `L.toSet` at `(x, t)` with `y_r ≤ Y r` for all `r ≠ j`,
    then `Y` itself occurs at `(x, t)` in `L.toSet`. -/
theorem exists_pt_of_transfer_test (T : TriConfig F) (L : SmoothPolytopeD F)
    (x t : ℝ) (Y : Fin 3 → ℝ)
    (hY0 : ∀ r : Fin 3, 0 ≤ Y r)
    (hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t)
    (hYnz : ∃ j : Fin 3, 0 < Y j)
    (htrans : ∀ j : Fin 3, 0 < Y j →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
        ∀ r : Fin 3, r ≠ j → DR L (T.yRay r) pt ≤ Y r) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
      ∀ r : Fin 3, DR L (T.yRay r) pt = Y r := by
  let Φ : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun pt r => DR L (T.yRay r) pt
  let sliceXT : Set (Fin 4 → ℝ) := {pt ∈ L.toSet | DR L T.xRay pt = x ∧ DR L T.tRay pt = t}
  let S : Set (Fin 3 → ℝ) := Φ '' sliceXT
  have hslice_comp : IsCompact sliceXT := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
    exact L.isCompact_toSet.isClosed.inter
      ((isClosed_eq (continuous_DR L T.xRay) continuous_const).inter
       (isClosed_eq (continuous_DR L T.tRay) continuous_const))
  have hΦ_cont : Continuous Φ := continuous_pi fun r => continuous_DR L (T.yRay r)
  have hS_closed : IsClosed S := (hslice_comp.image hΦ_cont).isClosed
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨p₁, ⟨hp₁L, hp₁x, hp₁t⟩, rfl⟩ _ ⟨p₂, ⟨hp₂L, hp₂x, hp₂t⟩, rfl⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, ⟨L.convex_toSet hp₁L hp₂L ha hb hab, ?_, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, hp₁x, hp₂x, ← add_mul, hab, one_mul]
    · rw [DR_convex_comb L _ hab, hp₁t, hp₂t, ← add_mul, hab, one_mul]
    · ext r; exact DR_convex_comb L (T.yRay r) hab p₁ p₂
  have hS_sim : ∀ u ∈ S, (∀ r, 0 ≤ u r) ∧
      ∑ r : Fin 3, u r = (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t := by
    rintro _ ⟨pt, ⟨hptL, hptx, hptt⟩, rfl⟩
    refine ⟨fun r => mem_toSet_iff_DR.mp hptL _, ?_⟩
    simpa [Φ, hptx, hptt] using T.mass_sum_real L pt
  have hY_mem : Y ∈ S := by
    refine transfer_test hS_conv hS_closed hS_sim Y hY0 hYsum hYnz fun j hj => ?_
    obtain ⟨pt, hptL, hptx, hptt, hpty⟩ := htrans j hj
    exact ⟨Φ pt, ⟨pt, ⟨hptL, hptx, hptt⟩, rfl⟩, hpty⟩
  rcases hY_mem with ⟨pt, ⟨hptL, hptx, hptt⟩, hpty⟩
  exact ⟨pt, hptL, hptx, hptt, fun r => congrFun hpty r⟩

/-- Integer-mass version of `exists_pt_of_transfer_test`. -/
lemma exists_int_of_transfer_test (T : TriConfig F) (L : SmoothPolytopeD F)
    (x t : ℤ) (Y : Fin 3 → ℤ)
    (hY0 : ∀ r : Fin 3, 0 ≤ Y r)
    (hYsum : ∑ r : Fin 3, Y r = T.a L + T.b * x + T.c * t)
    (htot : 0 < T.a L + T.b * x + T.c * t)
    (htrans : ∀ j : Fin 3, 0 < Y j →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = (x : ℝ) ∧ DR L T.tRay pt = (t : ℝ) ∧
        ∀ r : Fin 3, r ≠ j → DR L (T.yRay r) pt ≤ (Y r : ℝ)) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = (x : ℝ) ∧ DR L T.tRay pt = (t : ℝ) ∧
      ∀ r : Fin 3, DR L (T.yRay r) pt = (Y r : ℝ) := by
  have hnz : ∃ j : Fin 3, (0 : ℝ) < (Y j : ℝ) := by
    by_contra h; push Not at h
    have hle : ∑ r : Fin 3, (Y r : ℝ) ≤ 0 := Finset.sum_nonpos fun r _ => h r
    have hpos_r : (0 : ℝ) < ((T.a L + T.b * x + T.c * t : ℤ) : ℝ) := by exact_mod_cast htot
    have hsum_r : ∑ r : Fin 3, (Y r : ℝ) = ((T.a L + T.b * x + T.c * t : ℤ) : ℝ) := by
      rw [← Int.cast_sum, hYsum]
    linarith
  refine T.exists_pt_of_transfer_test L (x : ℝ) (t : ℝ) (fun r => (Y r : ℝ))
    (fun r => by exact_mod_cast hY0 r) ?_ hnz fun j hj =>
      htrans j (by exact_mod_cast hj)
  have hcast : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * x + T.c * t : ℤ) : ℝ) := by
    exact_mod_cast hYsum
  simpa [Int.cast_sum] using hcast

/-- Full mass section at `(x, t)` whenever all three pure points lie in `L.toSet`. -/
lemma full_section_of_pure_pts (T : TriConfig F) (L : SmoothPolytopeD F)
    (x t : ℝ) (htot : 0 < (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t)
    (hpure : ∀ j : Fin 3, T.purePtR L j x t ∈ L.toSet)
    (Y : Fin 3 → ℝ) (hY0 : ∀ r, 0 ≤ Y r)
    (hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
      ∀ r : Fin 3, DR L (T.yRay r) pt = Y r := by
  have hnz : ∃ j : Fin 3, 0 < Y j := by
    by_contra h; push Not at h
    have : ∑ r : Fin 3, Y r ≤ 0 := Finset.sum_nonpos fun r _ => h r
    linarith
  refine T.exists_pt_of_transfer_test L x t Y hY0 hYsum hnz fun j _ =>
    ⟨T.purePtR L j x t, hpure j, T.DR_xRay_purePtR L j x t, T.DR_tRay_purePtR L j x t,
      fun r hrj => by rw [T.DR_yRay_purePtR_ne L hrj]; exact hY0 r⟩

lemma full_section_00 (T : TriConfig F) (L : SmoothPolytopeD F)
    (Y : Fin 3 → ℝ) (hY0 : ∀ r, 0 ≤ Y r) (hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ)) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 0 ∧ DR L T.tRay pt = 0 ∧
      ∀ r : Fin 3, DR L (T.yRay r) pt = Y r := by
  have ha := T.a_pos L
  refine T.full_section_of_pure_pts L 0 0 (by
    have : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast ha
    linarith) (fun j => T.purePtR_mem_xAxis L j le_rfl (by
      have : (1 : ℝ) ≤ (T.xLen L j : ℝ) := by exact_mod_cast T.xLen_pos L j
      linarith)) Y hY0 (by simpa using hYsum)

lemma full_section_10 (T : TriConfig F) (L : SmoothPolytopeD F) (hb : 0 ≤ T.b)
    (Y : Fin 3 → ℝ) (hY0 : ∀ r, 0 ≤ Y r)
    (hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.b : ℝ)) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 1 ∧ DR L T.tRay pt = 0 ∧
      ∀ r : Fin 3, DR L (T.yRay r) pt = Y r := by
  have ha := T.a_pos L
  refine T.full_section_of_pure_pts L 1 0 (by
    have ha' : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
    linarith) (fun j => T.purePtR_mem_xAxis L j zero_le_one (by exact_mod_cast T.xLen_pos L j))
    Y hY0 (by simpa using hYsum)

lemma full_section_01 (T : TriConfig F) (L : SmoothPolytopeD F) (hc : 0 ≤ T.c)
    (Y : Fin 3 → ℝ) (hY0 : ∀ r, 0 ≤ Y r)
    (hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.c : ℝ)) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 0 ∧ DR L T.tRay pt = 1 ∧
      ∀ r : Fin 3, DR L (T.yRay r) pt = Y r := by
  have h := T.swap.full_section_10 L hc Y hY0 (by rw [T.a_swap L]; exact hYsum)
  rcases h with ⟨pt, hL, ht, hx, hy⟩
  exact ⟨pt, hL, hx, ht, hy⟩

/-! #### Shared-label unit triangle characterization (Eq. `(shared)`) -/

/-- If `(1, 1) ∉ D_j` on a witnessing side `L` (and `0 ≤ b, 0 ≤ c`), then:
    1. `D_j` on `L` is the unit triangle (`xLen L j = 1`, `tLen L j = 1`),
    2. `primRay j = oppRay F (baseCone j) (tIdx j)` and `p j = -1`,
    3. On EVERY polytope `M` on `F`, `tLen M j = xLen M j`,
    4. Every coefficient `β j r` is nonnegative (`0 ≤ β j r`). -/
theorem shared_unit_triangle (T : TriConfig F) (L : SmoothPolytopeD F)
    (hb : 0 ≤ T.b) (_hc : 0 ≤ T.c) (j : Fin 3)
    (hmiss : ¬ InP L (T.purePt L j 1 1)) :
    T.xLen L j = 1 ∧ T.tLen L j = 1 ∧
    T.primRay j = oppRay F (T.baseCone j) (T.tIdx j) ∧
    T.p j = -1 ∧
    (∀ M : SmoothPolytopeD F, T.tLen M j = T.xLen M j) ∧
    (∀ r : Fin 3, 0 ≤ T.β j r) := by
  obtain ⟨i, k, hij, hkj, hik, hall⟩ := fin3_other_two j
  let σ0 := T.baseCone j
  let jx := T.xIdx j
  let jt := T.tIdx j
  have hxt : jx ≠ jt := T.xIdx_ne_tIdx j
  let G0 : Set (Fin 4 → ℝ) :=
    {pt ∈ L.toSet | DR L (T.yRay i) pt = 0 ∧ DR L (T.yRay k) pt = 0}
  let proj : (Fin 4 → ℝ) → (Fin 2 → ℝ) :=
    fun pt a => if a = 0 then DR L T.xRay pt else DR L T.tRay pt
  let R : Set (Fin 2 → ℝ) := proj '' G0
  have hG0_comp : IsCompact G0 := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
    exact L.isCompact_toSet.isClosed.inter
      ((isClosed_eq (continuous_DR L (T.yRay i)) continuous_const).inter
       (isClosed_eq (continuous_DR L (T.yRay k)) continuous_const))
  have hproj_cont : Continuous proj := continuous_pi fun a => by
    dsimp only [proj]; split_ifs
    · exact continuous_DR L T.xRay
    · exact continuous_DR L T.tRay
  have hR_closed : IsClosed R := (hG0_comp.image hproj_cont).isClosed
  have hR_conv : Convex ℝ R := by
    rintro _ ⟨p₁, ⟨h1L, h1i, h1k⟩, rfl⟩ _ ⟨p₂, ⟨h2L, h2i, h2k⟩, rfl⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, ⟨L.convex_toSet h1L h2L ha hb hab, ?_, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, h1i, h2i]; ring
    · rw [DR_convex_comb L _ hab, h1k, h2k]; ring
    · ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, proj]; split_ifs
      · exact DR_convex_comb L T.xRay hab p₁ p₂
      · exact DR_convex_comb L T.tRay hab p₁ p₂
  have hpure_G0 : ∀ x t : ℝ, T.purePtR L j x t ∈ L.toSet → T.purePtR L j x t ∈ G0 :=
    fun x t hL => ⟨hL, T.DR_yRay_purePtR_ne L hij x t, T.DR_yRay_purePtR_ne L hkj x t⟩
  have hR_facets : ∀ a : Fin 2, (fun b => if b = a then (0 : ℝ) else 1) ∈ R := by
    intro a; fin_cases a
    · refine ⟨T.purePtR L j 0 1, hpure_G0 0 1 (T.purePtR_mem_tAxis L j zero_le_one
        (by exact_mod_cast T.tLen_pos L j)), ?_⟩
      ext b; fin_cases b <;> simp [proj]
    · refine ⟨T.purePtR L j 1 0, hpure_G0 1 0 (T.purePtR_mem_xAxis L j zero_le_one
        (by exact_mod_cast T.xLen_pos L j)), ?_⟩
      ext b; fin_cases b <;> simp [proj]
  have hR_miss : (fun _ : Fin 2 => (1 : ℝ)) ∉ R := by
    rintro ⟨pt, ⟨hptL, hpti, hptk⟩, hproj⟩
    have hx1 : DR L T.xRay pt = 1 := by simpa [proj] using congrFun hproj 0
    have ht1 : DR L T.tRay pt = 1 := by simpa [proj] using congrFun hproj 1
    have heq : pt = T.purePtR L j 1 1 := T.eq_of_DR_tri_eq L j
      (by rw [hx1, T.DR_xRay_purePtR]) (by rw [ht1, T.DR_tRay_purePtR]) fun r hr => by
        rcases hall r with rfl | rfl | rfl
        · exact absurd rfl hr
        · rw [hpti, T.DR_yRay_purePtR_ne L hij]
        · rw [hptk, T.DR_yRay_purePtR_ne L hkj]
    have h11 : toReal (T.purePt L j 1 1) = T.purePtR L j 1 1 := by
      simpa using T.toReal_purePt L j 1 1
    rw [heq, ← h11, ← inP_iff] at hptL
    exact hmiss hptL
  obtain ⟨a₀, hbd⟩ := smallcorner_int_bound (k := 2) le_rfl hR_conv hR_closed hR_facets hR_miss
  -- Show `x + t ≤ 1` on all of `G0` by expanding at `σ_a0 = F.adj σ0 m_a0`.
  let m_a0 : Fin 4 := if a₀ = 0 then jx else jt
  have hlen_a0 : L.edgeLength σ0 m_a0 = 1 := by
    let v : Fin 2 → ℤ := fun b => if b = a₀ then L.edgeLength σ0 m_a0 else 0
    have hv_mem : toReal v ∈ R := by
      fin_cases a₀
      · refine ⟨T.purePtR L j (T.xLen L j : ℝ) 0, hpure_G0 _ _
          (T.purePtR_mem_xAxis L j (by exact_mod_cast (by have := T.xLen_pos L j; omega : (0 : ℤ) ≤ _)) le_rfl), ?_⟩
        ext b; fin_cases b <;> simp [proj, v, toReal, m_a0, xLen, σ0, jx]
      · refine ⟨T.purePtR L j 0 (T.tLen L j : ℝ), hpure_G0 _ _
          (T.purePtR_mem_tAxis L j (by exact_mod_cast (by have := T.tLen_pos L j; omega : (0 : ℤ) ≤ _)) le_rfl), ?_⟩
        ext b; fin_cases b <;> simp [proj, v, toReal, m_a0, tLen, σ0, jt]
    have hv_nn : ∀ b : Fin 2, 0 ≤ v b := fun b => by
      dsimp only [v]; split_ifs
      · have := L.edgeLength_pos σ0 m_a0; omega
      · rfl
    have hle := hbd v hv_nn hv_mem
    have hva0 : v a₀ = L.edgeLength σ0 m_a0 := by simp [v]
    have hpos := L.edgeLength_pos σ0 m_a0
    omega
  let σ_a0 := F.adj σ0 m_a0
  have hv_a0_eq : toReal (L.vertex σ_a0)
      = toReal (L.vertex σ0) + (1 : ℝ) • toReal (F.edgeStep σ0 m_a0) := by
    dsimp only [σ_a0]; rw [L.vertex_adj_eq, hlen_a0, one_smul, one_smul, toReal_add]
  have hva0_x : DR L T.xRay (toReal (L.vertex σ_a0)) = if a₀ = 0 then 1 else 0 := by
    rw [hv_a0_eq, ← T.coneRays_xIdx j, DR_add_smul_int, DR_tight]
    dsimp only [E, σ0, m_a0]; split_ifs
    · have h1 := F.intPairing_coneRay_edgeStep (T.baseCone j) jx jx
      simp only [ite_true] at h1; change 0 - 1 * (intPairing _ _ : ℝ) = 1; rw [h1]; norm_num
    · have h1 := F.intPairing_coneRay_edgeStep (T.baseCone j) jx jt
      simp only [hxt, ite_false] at h1; change 0 - 1 * (intPairing _ _ : ℝ) = 0; rw [h1]; norm_num
  have hva0_t : DR L T.tRay (toReal (L.vertex σ_a0)) = if a₀ = 0 then 0 else 1 := by
    rw [hv_a0_eq, ← T.coneRays_tIdx j, DR_add_smul_int, DR_tight]
    dsimp only [E, σ0, m_a0]; split_ifs
    · have h1 := F.intPairing_coneRay_edgeStep (T.baseCone j) jt jx
      simp only [hxt.symm, ite_false] at h1; change 0 - 1 * (intPairing _ _ : ℝ) = 0; rw [h1]; norm_num
    · have h1 := F.intPairing_coneRay_edgeStep (T.baseCone j) jt jt
      simp only [ite_true] at h1; change 0 - 1 * (intPairing _ _ : ℝ) = 1; rw [h1]; norm_num
  have hva0_i : D L (T.yRay i) (L.vertex σ_a0) = 0 := by
    have hne : T.yIdx j i hij ≠ m_a0 := by
      dsimp only [m_a0]; split_ifs
      · exact (T.xIdx_ne_yIdx hij).symm
      · exact (T.tIdx_ne_yIdx hij).symm
    obtain ⟨m, hm⟩ := F.adj_shares σ0 m_a0 (T.yIdx j i hij) hne
    rw [T.coneRays_yIdx j i hij] at hm; rw [← hm, D_tight]
  have hva0_k : D L (T.yRay k) (L.vertex σ_a0) = 0 := by
    have hne : T.yIdx j k hkj ≠ m_a0 := by
      dsimp only [m_a0]; split_ifs
      · exact (T.xIdx_ne_yIdx hkj).symm
      · exact (T.tIdx_ne_yIdx hkj).symm
    obtain ⟨m, hm⟩ := F.adj_shares σ0 m_a0 (T.yIdx j k hkj) hne
    rw [T.coneRays_yIdx j k hkj] at hm; rw [← hm, D_tight]
  have hva0_sum : DR L T.xRay (toReal (L.vertex σ_a0)) + DR L T.tRay (toReal (L.vertex σ_a0)) = 1 := by
    rw [hva0_x, hva0_t]; split_ifs <;> norm_num
  have hG0_sum_le1 : ∀ pt ∈ G0, DR L T.xRay pt + DR L T.tRay pt ≤ 1 := by
    intro pt hptG0
    have hexp : DR L T.xRay pt + DR L T.tRay pt
        = 1 + ∑ m : Fin 4,
            ((-(E F T.xRay (F.edgeStep σ_a0 m)) : ℝ) +
             (-(E F T.tRay (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt := by
      rw [DR_expand_at_cone L σ_a0 T.xRay pt, DR_expand_at_cone L σ_a0 T.tRay pt]
      have h1 : (D L T.xRay (L.vertex σ_a0) : ℝ) + (D L T.tRay (L.vertex σ_a0) : ℝ) = 1 := by
        simpa [DR_toReal] using hva0_sum
      have h2 : ∑ m : Fin 4, (-(E F T.xRay (F.edgeStep σ_a0 m)) : ℝ) * DR L (F.coneRays σ_a0 m) pt +
          ∑ m : Fin 4, (-(E F T.tRay (F.edgeStep σ_a0 m)) : ℝ) * DR L (F.coneRays σ_a0 m) pt
          = ∑ m : Fin 4,
            ((-(E F T.xRay (F.edgeStep σ_a0 m)) : ℝ) +
             (-(E F T.tRay (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith
    rw [hexp]
    have hsum_np : ∑ m : Fin 4,
        ((-(E F T.xRay (F.edgeStep σ_a0 m)) : ℝ) +
         (-(E F T.tRay (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt ≤ 0 := by
      refine Finset.sum_nonpos fun m _ => ?_
      by_cases hfix : F.coneRays σ_a0 m = T.yRay i ∨ F.coneRays σ_a0 m = T.yRay k
      · rcases hfix with h | h
        · rw [h, hptG0.2.1, mul_zero]
        · rw [h, hptG0.2.2, mul_zero]
      · push Not at hfix
        let w_pt : Fin 4 → ℤ := L.vertex σ_a0 + F.edgeStep σ_a0 m
        have hw_L : toReal w_pt ∈ L.toSet := L.first_step_mem σ_a0 m
        have hw_zero : ∀ r : F.RayIdx, D L r (L.vertex σ_a0) = 0 →
            F.coneRays σ_a0 m ≠ r → D L r w_pt = 0 := by
          intro r hr0 hne
          obtain ⟨m', hm'⟩ := exists_coneRay_of_D_eq_zero hr0
          dsimp only [w_pt]; rw [D_add, hr0, zero_sub, ← hm']
          dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
          have hne' : m' ≠ m := fun e => hne (e ▸ hm')
          simp [hne']
        have hw_G0 : toReal w_pt ∈ G0 :=
          ⟨hw_L, by rw [DR_toReal, hw_zero _ hva0_i hfix.1, Int.cast_zero],
                 by rw [DR_toReal, hw_zero _ hva0_k hfix.2, Int.cast_zero]⟩
        let w : Fin 2 → ℤ := fun b => if b = 0 then D L T.xRay w_pt else D L T.tRay w_pt
        have hw_R : toReal w ∈ R := ⟨toReal w_pt, hw_G0, by ext b; fin_cases b <;> simp [proj, w, toReal]⟩
        have hw_nn : ∀ b : Fin 2, 0 ≤ w b := fun b => by
          dsimp only [w]; split_ifs
          · exact (inP_iff.mpr hw_L) T.xRay
          · exact (inP_iff.mpr hw_L) T.tRay
        have hw_bd := hbd w hw_nn hw_R
        have hw_other_le1 : ∀ b : Fin 2, b ≠ a₀ → w b ≤ 1 := by
          intro b hba
          have h0 : D L (if b = 0 then T.xRay else T.tRay) (L.vertex σ_a0) = 0 := by
            fin_cases a₀ <;> fin_cases b
            all_goals try exact absurd rfl hba
            · have : DR L T.tRay (toReal (L.vertex σ_a0)) = 0 := by simpa using hva0_t
              rw [DR_toReal] at this; exact_mod_cast this
            · have : DR L T.xRay (toReal (L.vertex σ_a0)) = 0 := by simpa using hva0_x
              rw [DR_toReal] at this; exact_mod_cast this
          obtain ⟨m', hm'⟩ := exists_coneRay_of_D_eq_zero h0
          have hval : D L (if b = 0 then T.xRay else T.tRay) w_pt = if m' = m then 1 else 0 := by
            dsimp only [w_pt]; rw [D_add, h0, zero_sub, ← hm']
            dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> norm_num
          have hwb : w b = D L (if b = 0 then T.xRay else T.tRay) w_pt := by
            dsimp only [w]; split_ifs <;> rfl
          rw [hwb, hval]; split_ifs <;> omega
        have hw_sum_le1 : w 0 + w 1 ≤ 1 := by
          rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with ha0 | ha0
          · rw [ha0] at hw_bd hw_other_le1
            have h1 := hw_other_le1 1 (by decide); have h0nn := hw_nn 0; have h1nn := hw_nn 1
            by_cases h1pos : 0 < w 1
            · have hcard : 1 ≤ (Finset.univ.filter fun b : Fin 2 => b ≠ 0 ∧ 0 < w b).card :=
                Finset.card_pos.mpr ⟨1, by simp [h1pos]⟩
              omega
            · omega
          · rw [ha0] at hw_bd hw_other_le1
            have h0 := hw_other_le1 0 (by decide); have h0nn := hw_nn 0; have h1nn := hw_nn 1
            by_cases h0pos : 0 < w 0
            · have hcard : 1 ≤ (Finset.univ.filter fun b : Fin 2 => b ≠ 1 ∧ 0 < w b).card :=
                Finset.card_pos.mpr ⟨0, by simp [h0pos]⟩
              omega
            · omega
        have hstep_le0 : (-(E F T.xRay (F.edgeStep σ_a0 m)) : ℝ) +
            (-(E F T.tRay (F.edgeStep σ_a0 m)) : ℝ) ≤ 0 := by
          have hw0 : w 0 = D L T.xRay (L.vertex σ_a0) - E F T.xRay (F.edgeStep σ_a0 m) := by
            simp [w, w_pt, D_add]
          have hw1 : w 1 = D L T.tRay (L.vertex σ_a0) - E F T.tRay (F.edgeStep σ_a0 m) := by
            simp [w, w_pt, D_add]
          have h1_int : D L T.xRay (L.vertex σ_a0) + D L T.tRay (L.vertex σ_a0) = 1 := by
            have h : ((D L T.xRay (L.vertex σ_a0) + D L T.tRay (L.vertex σ_a0) : ℤ) : ℝ) = 1 := by
              simpa [DR_toReal] using hva0_sum
            exact_mod_cast h
          have hint : -E F T.xRay (F.edgeStep σ_a0 m) + -E F T.tRay (F.edgeStep σ_a0 m) ≤ 0 := by omega
          have hr : (((-E F T.xRay (F.edgeStep σ_a0 m) + -E F T.tRay (F.edgeStep σ_a0 m) : ℤ)) : ℝ) ≤ 0 := by
            exact_mod_cast hint
          simpa using hr
        exact mul_nonpos_of_nonpos_of_nonneg hstep_le0 (mem_toSet_iff_DR.mp hptG0.1 _)
    linarith
  -- Deduce `xLen L j = 1` and `tLen L j = 1`.
  have hxLen1 : T.xLen L j = 1 := by
    have hmem := hpure_G0 _ _ (T.purePtR_mem_xAxis L j
      (by exact_mod_cast (by have := T.xLen_pos L j; omega : (0 : ℤ) ≤ _)) le_rfl)
    have hle := hG0_sum_le1 _ hmem
    rw [T.DR_xRay_purePtR, T.DR_tRay_purePtR, add_zero] at hle
    have : T.xLen L j ≤ 1 := by exact_mod_cast hle
    have := T.xLen_pos L j; omega
  have htLen1 : T.tLen L j = 1 := by
    have hmem := hpure_G0 _ _ (T.purePtR_mem_tAxis L j
      (by exact_mod_cast (by have := T.tLen_pos L j; omega : (0 : ℤ) ≤ _)) le_rfl)
    have hle := hG0_sum_le1 _ hmem
    rw [T.DR_xRay_purePtR, T.DR_tRay_purePtR, zero_add] at hle
    have : T.tLen L j ≤ 1 := by exact_mod_cast hle
    have := T.tLen_pos L j; omega
  -- Deduce `p j = -1`.
  have hp_ge : -1 ≤ T.p j := by
    have h01 : T.purePtR L j 0 1 ∈ L.toSet :=
      T.purePtR_mem_tAxis L j zero_le_one (by rw [htLen1]; norm_num)
    have hnn := mem_toSet_iff_DR.mp h01 (T.primRay j)
    rw [T.DR_primRay_eq, hxLen1, T.DR_xRay_purePtR, T.DR_tRay_purePtR] at hnn
    have hsum0 : ∑ r : Fin 3, (T.β j r : ℝ) * DR L (T.yRay r) (T.purePtR L j 0 1) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [T.DR_yRay_purePtR_ne L hrj, mul_zero]
    rw [hsum0, add_zero] at hnn
    have : (-1 : ℝ) ≤ (T.p j : ℝ) := by push_cast at hnn; linarith
    exact_mod_cast this
  have hp_le : T.p j ≤ -1 := by
    let σ_x := F.adj σ0 jx
    obtain ⟨mt, hmt⟩ := F.adj_shares σ0 jx jt hxt.symm
    rw [T.coneRays_tIdx j] at hmt
    let pt := toReal (L.vertex σ_x + F.edgeStep σ_x mt)
    have hptL : pt ∈ L.toSet := L.first_step_mem σ_x mt
    have hslack : ∀ m : Fin 4, DR L (F.coneRays σ_x m) pt = if m = mt then 1 else 0 := by
      intro m; dsimp only [pt]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_x mt)), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hpt_t : DR L T.tRay pt = 1 := by rw [← hmt, hslack mt]; simp
    have hpt_y : ∀ r : Fin 3, r ≠ j → DR L (T.yRay r) pt = 0 := by
      intro r hrj
      obtain ⟨mr, hmr⟩ := F.adj_shares σ0 jx (T.yIdx j r hrj) (T.xIdx_ne_yIdx hrj).symm
      rw [T.coneRays_yIdx j r hrj] at hmr
      rw [← hmr, hslack mr]
      have hne : mr ≠ mt := fun e => T.yRay_ne_tRay r (hmr.symm.trans (e ▸ hmt))
      simp [hne]
    have hpt_W : DR L (T.primRay j) pt = 0 := by
      change DR L (F.coneRays σ_x (oppIdx F σ0 jx)) pt = 0
      rw [hslack]
      have hne : oppIdx F σ0 jx ≠ mt := fun e =>
        oppRay_ne_coneRays F σ0 jx jt (by rw [T.coneRays_tIdx j, ← hmt, ← e]; rfl)
      simp [hne]
    have hpt_G0 : pt ∈ G0 := ⟨hptL, hpt_y i hij, hpt_y k hkj⟩
    have hW_eq := T.DR_primRay_eq L j pt
    rw [hpt_W, hxLen1, hpt_t] at hW_eq
    have hsum0 : ∑ r : Fin 3, (T.β j r : ℝ) * DR L (T.yRay r) pt = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [hpt_y r hrj, mul_zero]
    rw [hsum0, add_zero] at hW_eq
    have hle1 := hG0_sum_le1 pt hpt_G0
    rw [hpt_t] at hle1
    have : (T.p j : ℝ) ≤ -1 := by push_cast at hW_eq; linarith
    exact_mod_cast this
  have hp_eq : T.p j = -1 := le_antisymm hp_le hp_ge
  -- Deduce `primRay j = oppRay F (baseCone j) (tIdx j)` and `∀ M, tLen M j = xLen M j`.
  have hprim_eq : T.primRay j = oppRay F σ0 jt := by
    have hpos_v0 : 0 < D L (T.primRay j) (L.vertex σ0) := by
      rw [T.D_primRay_eq, hxLen1]
      have hx0 : D L T.xRay (L.vertex σ0) = 0 := by rw [← T.coneRays_xIdx j, D_tight]
      have ht0 : D L T.tRay (L.vertex σ0) = 0 := by rw [← T.coneRays_tIdx j, D_tight]
      have hsum0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (L.vertex σ0) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [← T.coneRays_yIdx j r hrj, D_tight, mul_zero]
      rw [hx0, ht0, hsum0]; omega
    have hzero_vt : D L (T.primRay j) (L.vertex (F.adj σ0 jt)) = 0 := by
      have hvt_eq : L.vertex (F.adj σ0 jt) = T.purePt L j 0 1 := by
        rw [L.vertex_adj_eq σ0 jt]; change L.vertex σ0 + T.tLen L j • F.edgeStep σ0 jt = _
        rw [htLen1, one_smul]
        unfold purePt twoFacePt chartPt; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jt)]
        have hrest : ∑ l ∈ Finset.univ.erase jt,
            (if l = jx then (0 : ℤ) else if l = jt then 1 else 0) • F.edgeStep σ0 l = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hne := (Finset.mem_erase.mp hl).1; split_ifs <;> simp
        rw [hrest, add_zero]; simp [jx, jt, hxt.symm, σ0]
      rw [hvt_eq, T.D_primRay_eq, hxLen1, hp_eq, T.D_xRay_purePt, T.D_tRay_purePt]
      have hsum0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L j 0 1) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [T.D_yRay_purePt_ne L hrj, mul_zero]
      rw [hsum0]; omega
    exact eq_oppRay_of_tight_adj hpos_v0 hzero_vt
  have htLen_all : ∀ M : SmoothPolytopeD F, T.tLen M j = T.xLen M j := fun M => by
    unfold tLen xLen
    rw [← D_oppRay_eq_edgeLength M σ0 jt, ← hprim_eq]
    exact D_oppRay_eq_edgeLength M σ0 jx
  -- Deduce `0 ≤ β j r` for all `r : Fin 3` (using `0 ≤ b`, no extra `no_marked_tet` needed!).
  have hβ_nn : ∀ r : Fin 3, 0 ≤ T.β j r := by
    intro r
    by_cases hrj : r = j
    · subst hrj; simp
    · by_contra hneg; push Not at hneg
      have hvr := InP.vert L (T.baseCone r) (T.primRay j)
      rw [T.D_primRay_eq, hxLen1, hp_eq] at hvr
      have hx0 : D L T.xRay (L.vertex (T.baseCone r)) = 0 := by rw [← T.coneRays_xIdx r, D_tight]
      have ht0 : D L T.tRay (L.vertex (T.baseCone r)) = 0 := by rw [← T.coneRays_tIdx r, D_tight]
      have hy_r : D L (T.yRay r) (L.vertex (T.baseCone r)) = T.a L := by
        have hm := T.mass_sum L (L.vertex (T.baseCone r))
        rw [hx0, ht0, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hm
        have hrest : ∑ u ∈ Finset.univ.erase r, D L (T.yRay u) (L.vertex (T.baseCone r)) = 0 :=
          Finset.sum_eq_zero fun u hu => by
            rw [← T.coneRays_yIdx r u (Finset.mem_erase.mp hu).1, D_tight]
        linarith
      have hsum_r : ∑ u : Fin 3, T.β j u * D L (T.yRay u) (L.vertex (T.baseCone r)) = T.β j r * T.a L := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hy_r]
        have hrest : ∑ u ∈ Finset.univ.erase r, T.β j u * D L (T.yRay u) (L.vertex (T.baseCone r)) = 0 :=
          Finset.sum_eq_zero fun u hu => by
            rw [← T.coneRays_yIdx r u (Finset.mem_erase.mp hu).1, D_tight, mul_zero]
        linarith
      rw [hx0, ht0, hsum_r] at hvr
      have ha_pos := T.a_pos L
      have ha1 : T.a L = 1 := by nlinarith
      have hβm1 : T.β j r = -1 := by nlinarith
      -- Now `D L (primRay j) (baseCone r) = 0` AND `D L (yRay j) (baseCone r) = 0`,
      -- forcing `primRay j = yRay j`, which contradicts `b ≥ 0` at `(1, 0)`!
      let τ := F.adj σ0 (T.yIdx j r hrj)
      have hτ_eq : L.vertex τ = L.vertex (T.baseCone r) := by
        have hlen_y : L.edgeLength σ0 (T.yIdx j r hrj) = 1 := by
          have hnn := InP.vert L τ (T.yRay j)
          have hm := T.mass_sum L (L.vertex τ)
          have hτx : D L T.xRay (L.vertex τ) = 0 := by
            obtain ⟨m, hm'⟩ := F.adj_shares σ0 (T.yIdx j r hrj) jx (T.xIdx_ne_yIdx hrj)
            rw [T.coneRays_xIdx j] at hm'; rw [← hm', D_tight]
          have hτt : D L T.tRay (L.vertex τ) = 0 := by
            obtain ⟨m, hm'⟩ := F.adj_shares σ0 (T.yIdx j r hrj) jt (T.tIdx_ne_yIdx hrj)
            rw [T.coneRays_tIdx j] at hm'; rw [← hm', D_tight]
          have hτr : D L (T.yRay r) (L.vertex τ) = L.edgeLength σ0 (T.yIdx j r hrj) := by
            unfold SmoothPolytopeD.edgeLength D; rw [T.coneRays_yIdx j r hrj]
          have hτ_other : ∀ u : Fin 3, u ≠ j → u ≠ r → D L (T.yRay u) (L.vertex τ) = 0 := by
            intro u huj hur
            obtain ⟨m, hm'⟩ := F.adj_shares σ0 (T.yIdx j r hrj) (T.yIdx j u huj)
              (T.yIdx_ne_yIdx huj hrj hur)
            rw [T.coneRays_yIdx j u huj] at hm'; rw [← hm', D_tight]
          obtain ⟨u, huj, hur, hall'⟩ := fin3_third hrj
          rw [fin3_sum_three hrj huj hur.symm, hτx, hτt, hτr, hτ_other u huj hur, ha1] at hm
          have hpos_l := L.edgeLength_pos σ0 (T.yIdx j r hrj)
          omega
        refine T.eq_of_D_tri_eq L j ?_ ?_ ?_
        · obtain ⟨m, hm'⟩ := F.adj_shares σ0 (T.yIdx j r hrj) jx (T.xIdx_ne_yIdx hrj)
          rw [T.coneRays_xIdx j] at hm'
          have h1 : D L T.xRay (L.vertex τ) = 0 := by rw [← hm', D_tight]
          rw [h1, hx0]
        · obtain ⟨m, hm'⟩ := F.adj_shares σ0 (T.yIdx j r hrj) jt (T.tIdx_ne_yIdx hrj)
          rw [T.coneRays_tIdx j] at hm'
          have h1 : D L T.tRay (L.vertex τ) = 0 := by rw [← hm', D_tight]
          rw [h1, ht0]
        · intro u huj
          by_cases hur : u = r
          · subst hur
            have hτr : D L (T.yRay u) (L.vertex τ) = L.edgeLength σ0 (T.yIdx j u huj) := by
              unfold SmoothPolytopeD.edgeLength D; rw [T.coneRays_yIdx j u huj]
            rw [hτr, hlen_y, hy_r, ha1]
          · obtain ⟨m, hm'⟩ := F.adj_shares σ0 (T.yIdx j r hrj) (T.yIdx j u huj)
              (T.yIdx_ne_yIdx huj hrj hur)
            rw [T.coneRays_yIdx j u huj] at hm'
            have h1 : D L (T.yRay u) (L.vertex τ) = 0 := by rw [← hm', D_tight]
            have h2 : D L (T.yRay u) (L.vertex (T.baseCone r)) = 0 := by
              rw [← T.coneRays_yIdx r u hur, D_tight]
            rw [h1, h2]
      have hW_eq_yj : T.primRay j = T.yRay j := by
        have hW_pos : 0 < D L (T.primRay j) (L.vertex σ0) := by
          unfold primRay; rw [D_oppRay_eq_edgeLength]; exact L.edgeLength_pos σ0 jx
        have hW_zero : D L (T.primRay j) (L.vertex τ) = 0 := by
          rw [hτ_eq, T.D_primRay_eq, hxLen1, hp_eq, hx0, ht0, hsum_r, ha1, hβm1]; ring
        have hyj_pos : 0 < D L (T.yRay j) (L.vertex σ0) := by
          have := T.D_yRay_purePt_self L j 0 0
          have h0 : T.purePt L j 0 0 = L.vertex σ0 := by simp [purePt, twoFacePt, chartPt, σ0]
          rw [h0, ha1] at this; omega
        have hyj_zero : D L (T.yRay j) (L.vertex τ) = 0 := by
          rw [hτ_eq, ← T.coneRays_yIdx r j (Ne.symm hrj), D_tight]
        exact (eq_oppRay_of_tight_adj hW_pos hW_zero).trans
          (eq_oppRay_of_tight_adj hyj_pos hyj_zero).symm
      have heval1 : D L (T.primRay j) (T.purePt L j 1 0) = 0 := by
        rw [T.D_primRay_eq, hxLen1, hp_eq, T.D_xRay_purePt, T.D_tRay_purePt]
        have hsum0 : ∑ u : Fin 3, T.β j u * D L (T.yRay u) (T.purePt L j 1 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            by_cases huj : u = j
            · subst huj; simp
            · rw [T.D_yRay_purePt_ne L huj, mul_zero]
        rw [hsum0]; ring
      have heval2 : D L (T.yRay j) (T.purePt L j 1 0) = 1 + T.b := by
        rw [T.D_yRay_purePt_self, ha1]; ring
      rw [hW_eq_yj] at heval1
      omega
  exact ⟨hxLen1, htLen1, hprim_eq, hp_eq, htLen_all, hβ_nn⟩

/-- Bundle of consequences at a shared label `j` across `(P, Q)`. -/
lemma shared_props (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 0 ≤ T.b) (hc : 0 ≤ T.c) {j : Fin 3} (hsh : T.IsShared P Q j) :
    (T.xLen P j = 1 ∨ T.xLen Q j = 1) ∧
    T.primRay j = oppRay F (T.baseCone j) (T.tIdx j) ∧
    T.p j = -1 ∧
    (∀ M : SmoothPolytopeD F, T.tLen M j = T.xLen M j) ∧
    (∀ r : Fin 3, 0 ≤ T.β j r) := by
  have hor : ¬ InP P (T.purePt P j 1 1) ∨ ¬ InP Q (T.purePt Q j 1 1) := by
    by_contra h; push Not at h; exact hsh h
  rcases hor with hP | hQ
  · obtain ⟨hx, _, hpr, hp, hall, hβ⟩ := T.shared_unit_triangle P hb hc j hP
    exact ⟨Or.inl hx, hpr, hp, hall, hβ⟩
  · obtain ⟨hx, _, hpr, hp, hall, hβ⟩ := T.shared_unit_triangle Q hb hc j hQ
    exact ⟨Or.inr hx, hpr, hp, hall, hβ⟩

/-- At a shared label `j`, if `k ≠ j` has zero coefficient `β j k = 0`, then `k` is also
    shared with the same opposite facet `primRay k = primRay j` and lengths `xLen M k = xLen M j`. -/
lemma shared_zero_coeff_is_shared (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 0 ≤ T.b) (hc : 0 ≤ T.c) {j k : Fin 3}
    (hsh : T.IsShared P Q j) (hkj : k ≠ j) (hβ0 : T.β j k = 0) :
    T.IsShared P Q k ∧ T.primRay k = T.primRay j ∧
    (∀ M : SmoothPolytopeD F, T.xLen M k = T.xLen M j) := by
  obtain ⟨h1, _, hp, _, _⟩ := T.shared_props hb hc hsh
  have hside : ∀ L : SmoothPolytopeD F, T.xLen L j = 1 →
      ¬ InP L (T.purePt L k 1 1) ∧ T.primRay k = T.primRay j := by
    intro L hL1
    have hnot : ¬ InP L (T.purePt L k 1 1) := by
      intro hin
      have hnn := hin (T.primRay j)
      rw [T.D_primRay_eq, hL1, hp, T.D_xRay_purePt, T.D_tRay_purePt] at hnn
      have hsum0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L k 1 1) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrk : r = k
          · subst hrk; rw [hβ0, zero_mul]
          · rw [T.D_yRay_purePt_ne L hrk, mul_zero]
      rw [hsum0] at hnn; omega
    have hW_pos : 0 < D L (T.primRay j) (L.vertex (T.baseCone k)) := by
      have h0 : T.purePt L k 0 0 = L.vertex (T.baseCone k) := by
        simp [purePt, twoFacePt, chartPt]
      rw [← h0, T.D_primRay_eq, hL1, hp, T.D_xRay_purePt, T.D_tRay_purePt]
      have hsum0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L k 0 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrk : r = k
          · subst hrk; rw [hβ0, zero_mul]
          · rw [T.D_yRay_purePt_ne L hrk, mul_zero]
      rw [hsum0]; omega
    have hxk1 : T.xLen L k = 1 := (T.shared_unit_triangle L hb hc k hnot).1
    have hW_zero : D L (T.primRay j) (L.vertex (F.adj (T.baseCone k) (T.xIdx k))) = 0 := by
      have hv_eq : L.vertex (F.adj (T.baseCone k) (T.xIdx k)) = T.purePt L k 1 0 := by
        rw [L.vertex_adj_eq]; change L.vertex (T.baseCone k) + T.xLen L k • F.edgeStep _ _ = _
        rw [hxk1, one_smul]; unfold purePt twoFacePt chartPt; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (T.xIdx k))]
        have hrest : ∑ l ∈ Finset.univ.erase (T.xIdx k),
            (if l = T.xIdx k then (1 : ℤ) else if l = T.tIdx k then 0 else 0) •
              F.edgeStep (T.baseCone k) l = 0 :=
          Finset.sum_eq_zero fun l hl => by
            have hne := (Finset.mem_erase.mp hl).1; simp [hne]
        rw [hrest, add_zero]; simp
      rw [hv_eq, T.D_primRay_eq, hL1, hp, T.D_xRay_purePt, T.D_tRay_purePt]
      have hsum0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L k 1 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrk : r = k
          · subst hrk; rw [hβ0, zero_mul]
          · rw [T.D_yRay_purePt_ne L hrk, mul_zero]
      rw [hsum0]; omega
    exact ⟨hnot, (eq_oppRay_of_tight_adj hW_pos hW_zero).symm⟩
  have hsh_pr : T.IsShared P Q k ∧ T.primRay k = T.primRay j := by
    rcases h1 with hP1 | hQ1
    · obtain ⟨hnot, hpr⟩ := hside P hP1
      exact ⟨fun ho => hnot ho.1, hpr⟩
    · obtain ⟨hnot, hpr⟩ := hside Q hQ1
      exact ⟨fun ho => hnot ho.2, hpr⟩
  refine ⟨hsh_pr.1, hsh_pr.2, fun M => ?_⟩
  have heval : D M (T.primRay k) (M.vertex (T.baseCone k)) = T.xLen M k :=
    D_oppRay_eq_edgeLength M (T.baseCone k) (T.xIdx k)
  rw [hsh_pr.2] at heval
  have h0k : T.purePt M k 0 0 = M.vertex (T.baseCone k) := by simp [purePt, twoFacePt, chartPt]
  rw [← h0k, T.D_primRay_eq, T.D_xRay_purePt, T.D_tRay_purePt] at heval
  have hsum0 : ∑ r : Fin 3, T.β j r * D M (T.yRay r) (T.purePt M k 0 0) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      by_cases hrk : r = k
      · subst hrk; rw [hβ0, zero_mul]
      · rw [T.D_yRay_purePt_ne M hrk, mul_zero]
  rw [hsum0] at heval; omega

/-- At any shared label `j`, the coefficient `β j l` toward an ordinary label `l` is `≥ 1`. -/
lemma shared_coeff_ordinary_pos (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 0 ≤ T.b) (hc : 0 ≤ T.c) {j l : Fin 3}
    (hsh : T.IsShared P Q j) (hord : T.IsOrdinary P Q l) : 1 ≤ T.β j l := by
  have hlj : l ≠ j := fun h => hsh (h ▸ hord)
  have hnn := (T.shared_props hb hc hsh).2.2.2.2 l
  by_contra hlt
  have h0 : T.β j l = 0 := by omega
  exact (T.shared_zero_coeff_is_shared hb hc hsh hlj h0).1 hord

/-- Releasing an ordinary label `l` from the pure `x`-endpoint or `t`-endpoint of a shared label `j`
    reaches `x + t ≤ B_L + d_l` with `y_l = (x + t)/(B_L + d_l) ≤ 1` and `y_k = 0`.
    In particular, 1 unit on `l` suffices through `x + t ≤ 2` (and through `x + t ≤ 3` if `B_L + d_l ≥ 3`). -/
lemma shared_transfer_of_sum_le (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 0 ≤ T.b) (hc : 0 ≤ T.c) (L : SmoothPolytopeD F)
    {j l : Fin 3} (hsh : T.IsShared P Q j) (hord : T.IsOrdinary P Q l)
    {x t : ℝ} (hx0 : 0 ≤ x) (ht0 : 0 ≤ t)
    (hsum : x + t ≤ (T.xLen L j : ℝ) + (T.β j l : ℝ)) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
      DR L (T.yRay l) pt ≤ 1 ∧ ∀ k : Fin 3, k ≠ j → k ≠ l → DR L (T.yRay k) pt = 0 := by
  have hlj : l ≠ j := fun h => hsh (h ▸ hord)
  obtain ⟨_, hpr_t, hp, htLen, _⟩ := T.shared_props hb hc hsh
  have hβl : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos hb hc hsh hord
  have hB : 1 ≤ T.xLen L j := T.xLen_pos L j
  set M : ℝ := (T.xLen L j : ℝ) + (T.β j l : ℝ)
  have hM_pos : 0 < M := by
    have h1 : (1 : ℝ) ≤ (T.xLen L j : ℝ) := by exact_mod_cast hB
    have h2 : (1 : ℝ) ≤ (T.β j l : ℝ) := by exact_mod_cast hβl
    dsimp only [M]; linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  -- Release `y_l` at `(B_L, 0)` (cone `σ_x = F.adj (baseCone j) (xIdx j)`).
  let σ_x := F.adj (T.baseCone j) (T.xIdx j)
  obtain ⟨m_lx, hm_lx⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j l hlj)
    (T.xIdx_ne_yIdx hlj).symm
  rw [T.coneRays_yIdx j l hlj] at hm_lx
  let pt_x : Fin 4 → ℝ := toReal (L.vertex σ_x + F.edgeStep σ_x m_lx)
  have hptx_L : pt_x ∈ L.toSet := L.first_step_mem σ_x m_lx
  have hptx_slack : ∀ m : Fin 4, DR L (F.coneRays σ_x m) pt_x = if m = m_lx then 1 else 0 := by
    intro m; dsimp only [pt_x]
    rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_x m_lx)), DR_add_smul_int, DR_tight]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
  have hptx_t : DR L T.tRay pt_x = 0 := by
    obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
    rw [T.coneRays_tIdx j] at hm; rw [← hm, hptx_slack m]
    have hne : m ≠ m_lx := fun e => (T.yRay_ne_tRay l).symm (hm.symm.trans (e ▸ hm_lx))
    simp [hne]
  have hptx_l : DR L (T.yRay l) pt_x = 1 := by rw [← hm_lx, hptx_slack m_lx]; simp
  have hptx_k : ∀ k : Fin 3, k ≠ j → k ≠ l → DR L (T.yRay k) pt_x = 0 := by
    intro k hkj hkl
    obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j k hkj)
      (T.xIdx_ne_yIdx hkj).symm
    rw [T.coneRays_yIdx j k hkj] at hm; rw [← hm, hptx_slack m]
    have hne : m ≠ m_lx := fun e => hkl (T.yRay_injective (hm.symm.trans (e ▸ hm_lx)))
    simp [hne]
  have hptx_W : DR L (T.primRay j) pt_x = 0 := by
    change DR L (F.coneRays σ_x (oppIdx F (T.baseCone j) (T.xIdx j))) pt_x = 0
    rw [hptx_slack]
    have hne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ m_lx := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j l hlj)
        (by rw [T.coneRays_yIdx j l hlj, ← hm_lx, ← e]; rfl)
    simp [hne]
  have hptx_x : DR L T.xRay pt_x = M := by
    have hW := T.DR_primRay_eq L j pt_x
    rw [hptx_W, hp, hptx_t] at hW
    have hsum_y : ∑ r : Fin 3, (T.β j r : ℝ) * DR L (T.yRay r) pt_x = (T.β j l : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hptx_l, mul_one]
      have hrest : ∑ r ∈ Finset.univ.erase l, (T.β j r : ℝ) * DR L (T.yRay r) pt_x = 0 :=
        Finset.sum_eq_zero fun r hr => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [hptx_k r hrj (Finset.mem_erase.mp hr).1, mul_zero]
      linarith
    rw [hsum_y] at hW; dsimp only [M]; push_cast at hW; linarith
  -- Release `y_l` at `(0, B_L)` (cone `σ_t = F.adj (baseCone j) (tIdx j)`).
  let σ_t := F.adj (T.baseCone j) (T.tIdx j)
  obtain ⟨m_lt, hm_lt⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j l hlj)
    (T.tIdx_ne_yIdx hlj).symm
  rw [T.coneRays_yIdx j l hlj] at hm_lt
  let pt_t : Fin 4 → ℝ := toReal (L.vertex σ_t + F.edgeStep σ_t m_lt)
  have hptt_L : pt_t ∈ L.toSet := L.first_step_mem σ_t m_lt
  have hptt_slack : ∀ m : Fin 4, DR L (F.coneRays σ_t m) pt_t = if m = m_lt then 1 else 0 := by
    intro m; dsimp only [pt_t]
    rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_t m_lt)), DR_add_smul_int, DR_tight]
    dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
  have hptt_x : DR L T.xRay pt_t = 0 := by
    obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
    rw [T.coneRays_xIdx j] at hm; rw [← hm, hptt_slack m]
    have hne : m ≠ m_lt := fun e => (T.yRay_ne_xRay l).symm (hm.symm.trans (e ▸ hm_lt))
    simp [hne]
  have hptt_l : DR L (T.yRay l) pt_t = 1 := by rw [← hm_lt, hptt_slack m_lt]; simp
  have hptt_k : ∀ k : Fin 3, k ≠ j → k ≠ l → DR L (T.yRay k) pt_t = 0 := by
    intro k hkj hkl
    obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j k hkj)
      (T.tIdx_ne_yIdx hkj).symm
    rw [T.coneRays_yIdx j k hkj] at hm; rw [← hm, hptt_slack m]
    have hne : m ≠ m_lt := fun e => hkl (T.yRay_injective (hm.symm.trans (e ▸ hm_lt)))
    simp [hne]
  have hptt_W : DR L (T.primRay j) pt_t = 0 := by
    rw [hpr_t]
    change DR L (F.coneRays σ_t (oppIdx F (T.baseCone j) (T.tIdx j))) pt_t = 0
    rw [hptt_slack]
    have hne : oppIdx F (T.baseCone j) (T.tIdx j) ≠ m_lt := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.tIdx j) (T.yIdx j l hlj)
        (by rw [T.coneRays_yIdx j l hlj, ← hm_lt, ← e]; rfl)
    simp [hne]
  have hptt_t : DR L T.tRay pt_t = M := by
    have hW := T.DR_primRay_eq L j pt_t
    rw [hptt_W, hp, hptt_x] at hW
    have hsum_y : ∑ r : Fin 3, (T.β j r : ℝ) * DR L (T.yRay r) pt_t = (T.β j l : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hptt_l, mul_one]
      have hrest : ∑ r ∈ Finset.univ.erase l, (T.β j r : ℝ) * DR L (T.yRay r) pt_t = 0 :=
        Finset.sum_eq_zero fun r hr => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [hptt_k r hrj (Finset.mem_erase.mp hr).1, mul_zero]
      linarith
    rw [hsum_y] at hW; dsimp only [M]; push_cast at hW; linarith
  -- Convex combination of `baseCone j` (`(0,0,0)`), `pt_x` (`(M,0,1)`), `pt_t` (`(0,M,1)`).
  let w : Fin 3 → ℝ := ![(M - x - t) / M, x / M, t / M]
  let pts : Fin 3 → Fin 4 → ℝ := ![toReal (L.vertex (T.baseCone j)), pt_x, pt_t]
  have hw0 : ∀ idx ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w idx := fun idx _ => by
    fin_cases idx
    · exact div_nonneg (by linarith) (le_of_lt hM_pos)
    · exact div_nonneg hx0 (le_of_lt hM_pos)
    · exact div_nonneg ht0 (le_of_lt hM_pos)
  have hw1 : ∑ idx : Fin 3, w idx = 1 := by
    rw [Fin.sum_univ_three]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hM_ne]; ring
  have hpts_L : ∀ idx ∈ (Finset.univ : Finset (Fin 3)), pts idx ∈ L.toSet := fun idx _ => by
    fin_cases idx
    · exact L.vertex_mem (T.baseCone j)
    · exact hptx_L
    · exact hptt_L
  let pt : Fin 4 → ℝ := ∑ idx : Fin 3, w idx • pts idx
  refine ⟨pt, L.convex_toSet.sum_mem hw0 hw1 hpts_L, ?_, ?_, ?_, ?_⟩
  · dsimp only [pt]; rw [DR_sum_convex Finset.univ L T.xRay w hw1, Fin.sum_univ_three]
    simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 : DR L T.xRay (toReal (L.vertex (T.baseCone j))) = 0 := by rw [← T.coneRays_xIdx j, DR_tight]
    rw [h0, hptx_x, hptt_x]; field_simp [hM_ne]; ring
  · dsimp only [pt]; rw [DR_sum_convex Finset.univ L T.tRay w hw1, Fin.sum_univ_three]
    simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 : DR L T.tRay (toReal (L.vertex (T.baseCone j))) = 0 := by rw [← T.coneRays_tIdx j, DR_tight]
    rw [h0, hptx_t, hptt_t]; field_simp [hM_ne]; ring
  · dsimp only [pt]; rw [DR_sum_convex Finset.univ L (T.yRay l) w hw1, Fin.sum_univ_three]
    simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 : DR L (T.yRay l) (toReal (L.vertex (T.baseCone j))) = 0 := by
      rw [← T.coneRays_yIdx j l hlj, DR_tight]
    rw [h0, hptx_l, hptt_l]
    have hdiv : (x + t) / M ≤ 1 := (div_le_one hM_pos).mpr hsum
    have heq : (M - x - t) / M * 0 + x / M * 1 + t / M * 1 = (x + t) / M := by ring
    linarith
  · intro k hkj hkl
    dsimp only [pt]; rw [DR_sum_convex Finset.univ L (T.yRay k) w hw1, Fin.sum_univ_three]
    simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 : DR L (T.yRay k) (toReal (L.vertex (T.baseCone j))) = 0 := by
      rw [← T.coneRays_yIdx j k hkj, DR_tight]
    rw [h0, hptx_k k hkj hkl, hptt_k k hkj hkl]; ring

/-- **Section 9.1 Part 1 (through `x + t ≤ 2`):** at a shared label `j`, 1 unit on an ordinary
    label `l` suffices for any `(x, t) ≥ 0` with `x + t ≤ 2`. -/
lemma shared_transfer_le_two (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 0 ≤ T.b) (hc : 0 ≤ T.c) (L : SmoothPolytopeD F)
    {j l : Fin 3} (hsh : T.IsShared P Q j) (hord : T.IsOrdinary P Q l)
    {x t : ℝ} (hx0 : 0 ≤ x) (ht0 : 0 ≤ t) (hsum : x + t ≤ 2) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
      DR L (T.yRay l) pt ≤ 1 ∧ ∀ k : Fin 3, k ≠ j → k ≠ l → DR L (T.yRay k) pt = 0 := by
  have h1 : (1 : ℝ) ≤ (T.xLen L j : ℝ) := by exact_mod_cast T.xLen_pos L j
  have h2 : (1 : ℝ) ≤ (T.β j l : ℝ) := by exact_mod_cast T.shared_coeff_ordinary_pos hb hc hsh hord
  exact T.shared_transfer_of_sum_le hb hc L hsh hord hx0 ht0 (by linarith)

/-- Section `(1, 1)` membership whenever either all labels are ordinary OR some ordinary label
    has mass `≥ 1`. -/
lemma section_11_mem (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 0 ≤ T.b) (hc : 0 ≤ T.c) {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q)
    (Y : Fin 3 → ℝ) (hY0 : ∀ r, 0 ≤ Y r)
    (hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.b : ℝ) + (T.c : ℝ))
    (hcond : (∀ r : Fin 3, T.IsOrdinary P Q r) ∨ (∃ o : Fin 3, T.IsOrdinary P Q o ∧ 1 ≤ Y o)) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 1 ∧ DR L T.tRay pt = 1 ∧
      ∀ r : Fin 3, DR L (T.yRay r) pt = Y r := by
  have htot_pos : (0 : ℝ) < (T.a L : ℝ) + (T.b : ℝ) * 1 + (T.c : ℝ) * 1 := by
    have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
    have hb' : (0 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
    have hc' : (0 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
    linarith
  have hord_mem : ∀ r : Fin 3, T.IsOrdinary P Q r → T.purePtR L r 1 1 ∈ L.toSet := fun r hr => by
    have hin : InP L (T.purePt L r 1 1) := by rcases hL with rfl | rfl; exact hr.1; exact hr.2
    rw [inP_iff, T.toReal_purePt] at hin; simpa using hin
  rcases hcond with hall | ⟨o, ho, hYo⟩
  · exact T.full_section_of_pure_pts L 1 1 htot_pos (fun r => hord_mem r (hall r)) Y hY0 (by simpa using hYsum)
  · refine T.exists_pt_of_transfer_test L 1 1 Y hY0 (by simpa using hYsum) ⟨o, by linarith⟩ fun j _ => ?_
    by_cases hj : T.IsOrdinary P Q j
    · exact ⟨T.purePtR L j 1 1, hord_mem j hj, T.DR_xRay_purePtR L j 1 1,
        T.DR_tRay_purePtR L j 1 1, fun r hrj => by rw [T.DR_yRay_purePtR_ne L hrj]; exact hY0 r⟩
    · obtain ⟨pt, hptL, hptx, hptt, hpto, hptk⟩ :=
        T.shared_transfer_le_two hb hc L hj ho zero_le_one zero_le_one (by norm_num)
      refine ⟨pt, hptL, hptx, hptt, fun r hrj => ?_⟩
      by_cases hro : r = o
      · subst hro; linarith
      · rw [hptk r hrj hro]; exact hY0 r

/-! ### 2. Lemma `smallmax` (Small-Maximum Prism, Section 9) -/

/-- `max_{t = 0} x = 1` on `L`: every vertex of `L` on `t = 0` has `x ≤ 1`. -/
def MaxXAtT0EqOne (T : TriConfig F) (L : SmoothPolytopeD F) : Prop :=
  ∀ σ : F.ConeIdx, D L T.tRay (L.vertex σ) = 0 → D L T.xRay (L.vertex σ) ≤ 1

/-- `max_{t = 0} x ≥ 2` on `L`: some vertex of `L` on `t = 0` has `x ≥ 2`. -/
def MaxXAtT0GeTwo (T : TriConfig F) (L : SmoothPolytopeD F) : Prop :=
  ∃ σ : F.ConeIdx, D L T.tRay (L.vertex σ) = 0 ∧ 2 ≤ D L T.xRay (L.vertex σ)

lemma maxXAtT0_dichotomy (T : TriConfig F) (L : SmoothPolytopeD F) :
    T.MaxXAtT0EqOne L ∨ T.MaxXAtT0GeTwo L := by
  by_cases h : T.MaxXAtT0EqOne L
  · exact Or.inl h
  · right
    unfold MaxXAtT0EqOne at h; push Not at h
    obtain ⟨σ, ht0, hx⟩ := h
    exact ⟨σ, ht0, by omega⟩

/-- Whenever a shared label `j` and an ordinary label `l` exist, `max_{t = 0} x ≥ 2` on every `L`
    (releasing `y_l` at the pure `x`-endpoint of `j` reaches `x = B_L + d_l * len ≥ 2`). -/
lemma maxXAtT0GeTwo_of_shared (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 0 ≤ T.b) (hc : 0 ≤ T.c) (L : SmoothPolytopeD F)
    {j l : Fin 3} (hsh : T.IsShared P Q j) (hord : T.IsOrdinary P Q l) :
    T.MaxXAtT0GeTwo L := by
  have hlj : l ≠ j := fun h => hsh (h ▸ hord)
  obtain ⟨_, _, hp, _, _⟩ := T.shared_props hb hc hsh
  have hβl : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos hb hc hsh hord
  let σ_x := F.adj (T.baseCone j) (T.xIdx j)
  obtain ⟨m_l, hm_l⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j l hlj)
    (T.xIdx_ne_yIdx hlj).symm
  rw [T.coneRays_yIdx j l hlj] at hm_l
  obtain ⟨m_t, hm_t⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j)
    (T.xIdx_ne_tIdx j).symm
  rw [T.coneRays_tIdx j] at hm_t
  let τ := F.adj σ_x m_l
  have hmt_ne : m_t ≠ m_l := fun e => (T.yRay_ne_tRay l).symm (hm_t.symm.trans (e ▸ hm_l))
  have hτ_t : D L T.tRay (L.vertex τ) = 0 := by
    obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_t hmt_ne
    rw [hm_t] at hm; rw [← hm, D_tight]
  have hτ_W : D L (T.primRay j) (L.vertex τ) = 0 := by
    have hmW_ne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ m_l := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j l hlj)
        (by rw [T.coneRays_yIdx j l hlj, ← hm_l, ← e]; rfl)
    obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l (oppIdx F (T.baseCone j) (T.xIdx j)) hmW_ne
    change F.coneRays τ m = T.primRay j at hm
    rw [← hm, D_tight]
  have hτ_l : D L (T.yRay l) (L.vertex τ) = L.edgeLength σ_x m_l := by
    unfold SmoothPolytopeD.edgeLength D; rw [hm_l]
  have hτ_k : ∀ k : Fin 3, k ≠ j → k ≠ l → D L (T.yRay k) (L.vertex τ) = 0 := by
    intro k hkj hkl
    obtain ⟨m_k, hm_k⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j k hkj)
      (T.xIdx_ne_yIdx hkj).symm
    rw [T.coneRays_yIdx j k hkj] at hm_k
    have hne : m_k ≠ m_l := fun e => hkl (T.yRay_injective (hm_k.symm.trans (e ▸ hm_l)))
    obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_k hne
    rw [hm_k] at hm; rw [← hm, D_tight]
  have hW_eq := T.D_primRay_eq L j (L.vertex τ)
  rw [hτ_W, hp, hτ_t] at hW_eq
  have hsum_y : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (L.vertex τ) = T.β j l * L.edgeLength σ_x m_l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hτ_l]
    have hrest : ∑ r ∈ Finset.univ.erase l, T.β j r * D L (T.yRay r) (L.vertex τ) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [hτ_k r hrj (Finset.mem_erase.mp hr).1, mul_zero]
    linarith
  rw [hsum_y] at hW_eq
  have hlen1 := L.edgeLength_pos σ_x m_l
  have hB1 := T.xLen_pos L j
  refine ⟨τ, hτ_t, ?_⟩
  nlinarith

/-- **Lemma `smallmax` (Small-maximum prism, Section 9):**
    If `b ≥ 1`, `c ≥ 0`, `max_{t = 0} x = 1` on some side `L₀`, and `¬ TwoPlanes4D L₀ xRay`,
    then all three primary facets coincide as a common far facet `x ≤ D_M + p₀ * t` (`p₀ ≥ 1`)
    with `β j r = 0` for all `j, r`, full mass triangles occur for all `0 ≤ t ≤ 1` and
    `0 ≤ x ≤ D_M + p₀ * t` on every polytope `M`, and every pure polygon contains `(1, 1)` and `(2, 1)`. -/
theorem smallmax_prism (T : TriConfig F) (L₀ : SmoothPolytopeD F)
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c)
    (hmax1 : T.MaxXAtT0EqOne L₀) (hno2 : ¬ TwoPlanes4D L₀ T.xRay) :
    (∀ j r : Fin 3, T.β j r = 0) ∧
    (∀ j : Fin 3, T.primRay j = T.primRay 0) ∧
    (∀ j : Fin 3, T.p j = T.p 0) ∧
    1 ≤ T.p 0 ∧
    (∀ M : SmoothPolytopeD F, ∀ j : Fin 3, T.xLen M j = T.xLen M 0) ∧
    (∀ M : SmoothPolytopeD F, ∀ p : Fin 4 → ℤ,
      D M (T.primRay 0) p = T.xLen M 0 - D M T.xRay p + T.p 0 * D M T.tRay p) ∧
    (∀ M : SmoothPolytopeD F, ∀ j : Fin 3, ∀ x t : ℝ,
      0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ (T.xLen M 0 : ℝ) + (T.p 0 : ℝ) * t →
      T.purePtR M j x t ∈ M.toSet) ∧
    (∀ M : SmoothPolytopeD F, ∀ x t : ℝ, ∀ Y : Fin 3 → ℝ,
      0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ (T.xLen M 0 : ℝ) + (T.p 0 : ℝ) * t →
      (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = (T.a M : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t →
      ∃ pt ∈ M.toSet, DR M T.xRay pt = x ∧ DR M T.tRay pt = t ∧ ∀ r, DR M (T.yRay r) pt = Y r) ∧
    (∀ M : SmoothPolytopeD F, ∀ j : Fin 3,
      InP M (T.purePt M j 1 1) ∧ InP M (T.purePt M j 2 1)) := by
  -- Step 1: On `L₀`, every pure `x`-edge has length `1`.
  have hxLen1 : ∀ j : Fin 3, T.xLen L₀ j = 1 := by
    intro j
    let σ_x := F.adj (T.baseCone j) (T.xIdx j)
    have hσ_t : D L₀ T.tRay (L₀.vertex σ_x) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
      rw [T.coneRays_tIdx j] at hm; rw [← hm, D_tight]
    have hσ_x : D L₀ T.xRay (L₀.vertex σ_x) = T.xLen L₀ j := by
      unfold xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx j]
    have hle := hmax1 σ_x hσ_t
    rw [hσ_x] at hle
    have hpos := T.xLen_pos L₀ j
    omega
  -- Step 2: `T.β j r = 0` for all `j, r : Fin 3`.
  have hβ0 : ∀ j r : Fin 3, T.β j r = 0 := by
    intro j r
    by_cases hrj : r = j
    · subst hrj; simp
    · -- Lower bound `0 ≤ β j r` by testing `L₀.vertex (F.adj (baseCone r) (xIdx r))`.
      have hge0 : 0 ≤ T.β j r := by
        let σ_r := F.adj (T.baseCone r) (T.xIdx r)
        have hnn := InP.vert L₀ σ_r (T.primRay j)
        rw [T.D_primRay_eq, hxLen1 j] at hnn
        have hrx : D L₀ T.xRay (L₀.vertex σ_r) = 1 := by
          have : D L₀ T.xRay (L₀.vertex σ_r) = T.xLen L₀ r := by
            unfold xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx r]
          rw [this, hxLen1 r]
        have hrt : D L₀ T.tRay (L₀.vertex σ_r) = 0 := by
          obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.tIdx r) (T.xIdx_ne_tIdx r).symm
          rw [T.coneRays_tIdx r] at hm; rw [← hm, D_tight]
        have hru : ∀ u : Fin 3, u ≠ r → D L₀ (T.yRay u) (L₀.vertex σ_r) = 0 := by
          intro u hur
          obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.yIdx r u hur)
            (T.xIdx_ne_yIdx hur).symm
          rw [T.coneRays_yIdx r u hur] at hm; rw [← hm, D_tight]
        have hrr : D L₀ (T.yRay r) (L₀.vertex σ_r) = T.a L₀ + T.b := by
          have hm := T.mass_sum L₀ (L₀.vertex σ_r)
          rw [hrx, hrt, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hm
          have hrest : ∑ u ∈ Finset.univ.erase r, D L₀ (T.yRay u) (L₀.vertex σ_r) = 0 :=
            Finset.sum_eq_zero fun u hu => hru u (Finset.mem_erase.mp hu).1
          linarith
        have hsum_y : ∑ u : Fin 3, T.β j u * D L₀ (T.yRay u) (L₀.vertex σ_r) = T.β j r * (T.a L₀ + T.b) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hrr]
          have hrest : ∑ u ∈ Finset.univ.erase r, T.β j u * D L₀ (T.yRay u) (L₀.vertex σ_r) = 0 :=
            Finset.sum_eq_zero fun u hu => by rw [hru u (Finset.mem_erase.mp hu).1, mul_zero]
          linarith
        rw [hrx, hrt, hsum_y] at hnn
        have hab : 1 ≤ T.a L₀ + T.b := by have := T.a_pos L₀; omega
        nlinarith
      -- Upper bound `β j r ≤ 0` by releasing `yRay r` at `F.adj (baseCone j) (xIdx j)`.
      have hle0 : T.β j r ≤ 0 := by
        let σ_x := F.adj (T.baseCone j) (T.xIdx j)
        obtain ⟨m_r, hm_r⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j r hrj)
          (T.xIdx_ne_yIdx hrj).symm
        rw [T.coneRays_yIdx j r hrj] at hm_r
        obtain ⟨m_t, hm_t⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j)
          (T.xIdx_ne_tIdx j).symm
        rw [T.coneRays_tIdx j] at hm_t
        let τ := F.adj σ_x m_r
        have hτ_t : D L₀ T.tRay (L₀.vertex τ) = 0 := by
          have hne : m_t ≠ m_r := fun e => (T.yRay_ne_tRay r).symm (hm_t.symm.trans (e ▸ hm_r))
          obtain ⟨m, hm⟩ := F.adj_shares σ_x m_r m_t hne
          rw [hm_t] at hm; rw [← hm, D_tight]
        have hτ_W : D L₀ (T.primRay j) (L₀.vertex τ) = 0 := by
          have hne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ m_r := fun e =>
            oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j r hrj)
              (by rw [T.coneRays_yIdx j r hrj, ← hm_r, ← e]; rfl)
          obtain ⟨m, hm⟩ := F.adj_shares σ_x m_r (oppIdx F (T.baseCone j) (T.xIdx j)) hne
          change F.coneRays τ m = T.primRay j at hm
          rw [← hm, D_tight]
        have hτ_r : D L₀ (T.yRay r) (L₀.vertex τ) = L₀.edgeLength σ_x m_r := by
          unfold SmoothPolytopeD.edgeLength D; rw [hm_r]
        have hτ_u : ∀ u : Fin 3, u ≠ j → u ≠ r → D L₀ (T.yRay u) (L₀.vertex τ) = 0 := by
          intro u huj hur
          obtain ⟨m_u, hm_u⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j u huj)
            (T.xIdx_ne_yIdx huj).symm
          rw [T.coneRays_yIdx j u huj] at hm_u
          have hne : m_u ≠ m_r := fun e => hur (T.yRay_injective (hm_u.symm.trans (e ▸ hm_r)))
          obtain ⟨m, hm⟩ := F.adj_shares σ_x m_r m_u hne
          rw [hm_u] at hm; rw [← hm, D_tight]
        have hW := T.D_primRay_eq L₀ j (L₀.vertex τ)
        rw [hτ_W, hxLen1 j, hτ_t] at hW
        have hsum_y : ∑ u : Fin 3, T.β j u * D L₀ (T.yRay u) (L₀.vertex τ) = T.β j r * L₀.edgeLength σ_x m_r := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hτ_r]
          have hrest : ∑ u ∈ Finset.univ.erase r, T.β j u * D L₀ (T.yRay u) (L₀.vertex τ) = 0 :=
            Finset.sum_eq_zero fun u hu => by
              by_cases huj : u = j
              · subst huj; simp
              · rw [hτ_u u huj (Finset.mem_erase.mp hu).1, mul_zero]
          linarith
        rw [hsum_y] at hW
        have hle := hmax1 τ hτ_t
        have hlen := L₀.edgeLength_pos σ_x m_r
        nlinarith
      omega
  -- Step 3: All three primary rays coincide with `T.primRay 0`.
  have hprim : ∀ j : Fin 3, T.primRay j = T.primRay 0 := by
    intro j
    have hpos : 0 < D L₀ (T.primRay 0) (L₀.vertex (T.baseCone j)) := by
      rw [T.D_primRay_eq, hxLen1 0]
      have hx0 : D L₀ T.xRay (L₀.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_xIdx j, D_tight]
      have ht0 : D L₀ T.tRay (L₀.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_tIdx j, D_tight]
      simp [hx0, ht0, hβ0]
    have hzero : D L₀ (T.primRay 0) (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j))) = 0 := by
      rw [T.D_primRay_eq, hxLen1 0]
      have hxj : D L₀ T.xRay (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j))) = 1 := by
        have : D L₀ T.xRay (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j))) = T.xLen L₀ j := by
          unfold xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx j]
        rw [this, hxLen1 j]
      have htj : D L₀ T.tRay (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j))) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
        rw [T.coneRays_tIdx j] at hm; rw [← hm, D_tight]
      simp [hxj, htj, hβ0]
    exact (eq_oppRay_of_tight_adj hpos hzero).symm
  -- Step 4: On every `M`, `D M (primRay 0) p = xLen M 0 - x + p 0 * t`, and `xLen M j = xLen M 0`, `p j = p 0`.
  have hD0 : ∀ M : SmoothPolytopeD F, ∀ p : Fin 4 → ℤ,
      D M (T.primRay 0) p = T.xLen M 0 - D M T.xRay p + T.p 0 * D M T.tRay p := by
    intro M p; rw [T.D_primRay_eq]; simp [hβ0]
  have hxLen_all : ∀ M : SmoothPolytopeD F, ∀ j : Fin 3, T.xLen M j = T.xLen M 0 := by
    intro M j
    have h1 : D M (T.primRay j) (M.vertex (T.baseCone j)) = T.xLen M j :=
      D_oppRay_eq_edgeLength M (T.baseCone j) (T.xIdx j)
    rw [hprim j, hD0] at h1
    have hx0 : D M T.xRay (M.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_xIdx j, D_tight]
    have ht0 : D M T.tRay (M.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_tIdx j, D_tight]
    rw [hx0, ht0] at h1; omega
  have hp_all : ∀ j : Fin 3, T.p j = T.p 0 := by
    intro j
    have h1 := T.D_primRay_eq L₀ j (T.purePt L₀ j 0 1)
    rw [hprim j, hD0, T.D_xRay_purePt, T.D_tRay_purePt, hxLen1 j, hxLen1 0] at h1
    simp [hβ0] at h1; omega
  -- Step 5: `1 ≤ T.p 0` from `¬ TwoPlanes4D L₀ T.xRay`.
  have hp_pos : 1 ≤ T.p 0 := by
    obtain ⟨σ, hσx⟩ := reaches_two_of_not_twoPlanes hno2
    have hnn := InP.vert L₀ σ (T.primRay 0)
    rw [hD0, hxLen1 0] at hnn
    have ht0 := InP.vert L₀ σ T.tRay
    nlinarith
  -- Step 6: Pure polygons reach `[0, xLen M 0 + p 0 * t]` for `0 ≤ t ≤ 1`.
  have hpure_strip : ∀ M : SmoothPolytopeD F, ∀ j : Fin 3, ∀ x t : ℝ,
      0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ (T.xLen M 0 : ℝ) + (T.p 0 : ℝ) * t →
      T.purePtR M j x t ∈ M.toSet := by
    intro M j x t ht0 ht1 hx0 hxle
    set D_M := T.xLen M 0
    have hDM_eq : T.xLen M j = D_M := hxLen_all M j
    have hDM_pos : 1 ≤ D_M := T.xLen_pos M 0
    -- Four corners of the pure trapezoid on `D_j(M)`:
    -- `(0, 0)`, `(D_M, 0)`, `(0, 1)`, `(D_M + p 0, 1)`.
    have h00 : T.purePtR M j 0 0 ∈ M.toSet :=
      T.purePtR_mem_xAxis M j le_rfl (by exact_mod_cast (by omega : (0 : ℤ) ≤ T.xLen M j))
    have hD0_mem : T.purePtR M j (D_M : ℝ) 0 ∈ M.toSet :=
      T.purePtR_mem_xAxis M j (by exact_mod_cast (by omega : (0 : ℤ) ≤ D_M)) (by rw [hDM_eq])
    have h01 : T.purePtR M j 0 1 ∈ M.toSet :=
      T.purePtR_mem_tAxis M j zero_le_one (by exact_mod_cast T.tLen_pos M j)
    have hD1_mem : T.purePtR M j ((D_M : ℝ) + (T.p 0 : ℝ)) 1 ∈ M.toSet := by
      let σ_x := F.adj (T.baseCone j) (T.xIdx j)
      obtain ⟨m_t, hm_t⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
      rw [T.coneRays_tIdx j] at hm_t
      let pt : Fin 4 → ℝ := toReal (M.vertex σ_x + F.edgeStep σ_x m_t)
      have hptM : pt ∈ M.toSet := M.first_step_mem σ_x m_t
      have hpt_slack : ∀ m : Fin 4, DR M (F.coneRays σ_x m) pt = if m = m_t then 1 else 0 := by
        intro m; dsimp only [pt]
        rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_x m_t)), DR_add_smul_int, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hpt_t : DR M T.tRay pt = 1 := by rw [← hm_t, hpt_slack m_t]; simp
      have hpt_y : ∀ r : Fin 3, r ≠ j → DR M (T.yRay r) pt = 0 := by
        intro r hrj
        obtain ⟨m_r, hm_r⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j r hrj)
          (T.xIdx_ne_yIdx hrj).symm
        rw [T.coneRays_yIdx j r hrj] at hm_r; rw [← hm_r, hpt_slack m_r]
        have hne : m_r ≠ m_t := fun e => T.yRay_ne_tRay r (hm_r.symm.trans (e ▸ hm_t))
        simp [hne]
      have hpt_W : DR M (T.primRay 0) pt = 0 := by
        rw [← hprim j]
        change DR M (F.coneRays σ_x (oppIdx F (T.baseCone j) (T.xIdx j))) pt = 0
        rw [hpt_slack]
        have hne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ m_t := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j)
            (by rw [T.coneRays_tIdx j, ← hm_t, ← e]; rfl)
        simp [hne]
      have hpt_x : DR M T.xRay pt = (D_M : ℝ) + (T.p 0 : ℝ) := by
        have h := T.DR_primRay_eq M 0 pt
        rw [hpt_W, hpt_t] at h
        have hsum0 : ∑ r : Fin 3, (T.β 0 r : ℝ) * DR M (T.yRay r) pt = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hβ0, Int.cast_zero, zero_mul]
        rw [hsum0] at h; dsimp only [D_M]; linarith
      have hpt_eq : pt = T.purePtR M j ((D_M : ℝ) + (T.p 0 : ℝ)) 1 := by
        refine T.eq_of_DR_tri_eq M j ?_ ?_ ?_
        · rw [hpt_x, T.DR_xRay_purePtR]
        · rw [hpt_t, T.DR_tRay_purePtR]
        · intro r hrj; rw [hpt_y r hrj, T.DR_yRay_purePtR_ne M hrj]
      rwa [← hpt_eq]
    -- Interpolate vertically at `x = 0` and at the right boundary `X_max = D_M + p_0 * t`.
    set X_max : ℝ := (D_M : ℝ) + (T.p 0 : ℝ) * t
    have hX_pos : 0 < X_max := by
      have h1 : (1 : ℝ) ≤ (D_M : ℝ) := by exact_mod_cast hDM_pos
      have h2 : (1 : ℝ) ≤ (T.p 0 : ℝ) := by exact_mod_cast hp_pos
      dsimp only [X_max]; nlinarith
    have hleft : T.purePtR M j 0 t ∈ M.toSet := by
      have hcomb := M.convex_toSet h00 h01 (sub_nonneg.mpr ht1) ht0 (by ring)
      have heq : (1 - t) • T.purePtR M j 0 0 + t • T.purePtR M j 0 1 = T.purePtR M j 0 t := by
        refine T.eq_of_DR_tri_eq M j ?_ ?_ ?_
        · rw [DR_convex_comb M _ (by ring), T.DR_xRay_purePtR, T.DR_xRay_purePtR, T.DR_xRay_purePtR]; ring
        · rw [DR_convex_comb M _ (by ring), T.DR_tRay_purePtR, T.DR_tRay_purePtR, T.DR_tRay_purePtR]; ring
        · intro r hrj; rw [DR_convex_comb M _ (by ring), T.DR_yRay_purePtR_ne M hrj,
            T.DR_yRay_purePtR_ne M hrj, T.DR_yRay_purePtR_ne M hrj]; ring
      rwa [← heq]
    have hright : T.purePtR M j X_max t ∈ M.toSet := by
      have hcomb := M.convex_toSet hD0_mem hD1_mem (sub_nonneg.mpr ht1) ht0 (by ring)
      have heq : (1 - t) • T.purePtR M j (D_M : ℝ) 0 + t • T.purePtR M j ((D_M : ℝ) + (T.p 0 : ℝ)) 1
          = T.purePtR M j X_max t := by
        refine T.eq_of_DR_tri_eq M j ?_ ?_ ?_
        · rw [DR_convex_comb M _ (by ring), T.DR_xRay_purePtR, T.DR_xRay_purePtR, T.DR_xRay_purePtR]
          dsimp only [X_max]; ring
        · rw [DR_convex_comb M _ (by ring), T.DR_tRay_purePtR, T.DR_tRay_purePtR, T.DR_tRay_purePtR]; ring
        · intro r hrj; rw [DR_convex_comb M _ (by ring), T.DR_yRay_purePtR_ne M hrj,
            T.DR_yRay_purePtR_ne M hrj, T.DR_yRay_purePtR_ne M hrj]; ring
      rwa [← heq]
    -- Interpolate horizontally along `[0, X_max]`.
    let lam : ℝ := x / X_max
    have hlam0 : 0 ≤ lam := div_nonneg hx0 (le_of_lt hX_pos)
    have hlam1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one hX_pos).mpr hxle
      linarith
    have hcomb := M.convex_toSet hleft hright hlam1 hlam0 (by ring)
    have heq : (1 - lam) • T.purePtR M j 0 t + lam • T.purePtR M j X_max t = T.purePtR M j x t := by
      refine T.eq_of_DR_tri_eq M j ?_ ?_ ?_
      · rw [DR_convex_comb M _ (by ring), T.DR_xRay_purePtR, T.DR_xRay_purePtR, T.DR_xRay_purePtR]
        dsimp only [lam]; field_simp [ne_of_gt hX_pos]; ring
      · rw [DR_convex_comb M _ (by ring), T.DR_tRay_purePtR, T.DR_tRay_purePtR, T.DR_tRay_purePtR]; ring
      · intro r hrj; rw [DR_convex_comb M _ (by ring), T.DR_yRay_purePtR_ne M hrj,
          T.DR_yRay_purePtR_ne M hrj, T.DR_yRay_purePtR_ne M hrj]; ring
    rwa [← heq]
  -- Step 7: Full mass triangles throughout the strip.
  have hfull_strip : ∀ M : SmoothPolytopeD F, ∀ x t : ℝ, ∀ Y : Fin 3 → ℝ,
      0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ (T.xLen M 0 : ℝ) + (T.p 0 : ℝ) * t →
      (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = (T.a M : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t →
      ∃ pt ∈ M.toSet, DR M T.xRay pt = x ∧ DR M T.tRay pt = t ∧ ∀ r, DR M (T.yRay r) pt = Y r := by
    intro M x t Y ht0 ht1 hx0 hxle hY0 hYsum
    have htot_pos : 0 < (T.a M : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t := by
      have ha : (1 : ℝ) ≤ (T.a M : ℝ) := by exact_mod_cast T.a_pos M
      have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
      have hc' : (0 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
      nlinarith
    exact T.full_section_of_pure_pts M x t htot_pos
      (fun j => hpure_strip M j x t ht0 ht1 hx0 hxle) Y hY0 hYsum
  -- Step 8: Every pure polygon contains `(1, 1)` and `(2, 1)` as lattice points.
  have hpure_12 : ∀ M : SmoothPolytopeD F, ∀ j : Fin 3,
      InP M (T.purePt M j 1 1) ∧ InP M (T.purePt M j 2 1) := by
    intro M j
    have hD1 : (1 : ℝ) ≤ (T.xLen M 0 : ℝ) := by exact_mod_cast T.xLen_pos M 0
    have hp1 : (1 : ℝ) ≤ (T.p 0 : ℝ) := by exact_mod_cast hp_pos
    constructor
    · rw [inP_iff, T.toReal_purePt]
      simpa using hpure_strip M j 1 1 zero_le_one le_rfl zero_le_one (by linarith)
    · rw [inP_iff, T.toReal_purePt]
      simpa using hpure_strip M j 2 1 zero_le_one le_rfl (by norm_num) (by linarith)
  exact ⟨hβ0, hprim, hp_all, hp_pos, hxLen_all, hD0, hpure_strip, hfull_strip, hpure_12⟩

/-- **Lemma `smallmax` (`H_t ≤ 2` split):** under `smallmax_prism` on `P` or `Q`, any lattice point
    `z ∈ P + Q` with `H_t ≤ 2` splits immediately (`t ∈ {0, 1}`, then `x`, then masses). -/
theorem smallmax_split_of_Ht_le_2 (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hz : InP (P.add Q) z)
    (hmax1 : (T.MaxXAtT0EqOne P ∧ ¬ TwoPlanes4D P T.xRay) ∨
             (T.MaxXAtT0EqOne Q ∧ ¬ TwoPlanes4D Q T.xRay))
    (hHt : D (P.add Q) T.tRay z ≤ 2) :
    Split P Q z := by
  have hpr := match hmax1 with
    | Or.inl ⟨hm, h2⟩ => T.smallmax_prism P hb hc hm h2
    | Or.inr ⟨hm, h2⟩ => T.smallmax_prism Q hb hc hm h2
  obtain ⟨_, _, _, hp_pos, _, hD0, _, hfull_strip, _⟩ := hpr
  set Hx := D (P.add Q) T.xRay z
  set Ht := D (P.add Q) T.tRay z
  let Hy : Fin 3 → ℤ := fun r => D (P.add Q) (T.yRay r) z
  have hHx0 : 0 ≤ Hx := hz T.xRay
  have hHt0 : 0 ≤ Ht := hz T.tRay
  have hHy0 : ∀ r : Fin 3, 0 ≤ Hy r := fun r => hz (T.yRay r)
  have hHy_sum : ∑ r : Fin 3, Hy r = (T.a P + T.a Q) + T.b * Hx + T.c * Ht := by
    have := T.mass_sum (P.add Q) z
    rw [T.a_add P Q] at this; exact this
  have hHx_bd : Hx ≤ T.xLen P 0 + T.xLen Q 0 + T.p 0 * Ht := by
    have hnn := hz (T.primRay 0)
    rw [hD0 (P.add Q) z] at hnn
    have hadd_x : T.xLen (P.add Q) 0 = T.xLen P 0 + T.xLen Q 0 := by
      simp only [xLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hadd_x] at hnn; dsimp only [Hx, Ht] at hnn ⊢; omega
  -- Step 1: Split `Ht = tP + tQ` with `tP, tQ ∈ {0, 1}`.
  let tP : ℤ := min Ht 1
  let tQ : ℤ := Ht - tP
  have htP0 : 0 ≤ tP := by omega
  have htP1 : tP ≤ 1 := by omega
  have htQ0 : 0 ≤ tQ := by omega
  have htQ1 : tQ ≤ 1 := by omega
  have ht_sum : tP + tQ = Ht := by dsimp only [tQ]; ring
  -- Step 2: Split `Hx = xP + xQ` with `0 ≤ xL ≤ xLen L 0 + p 0 * tL`.
  have hcapP : 0 ≤ T.xLen P 0 + T.p 0 * tP := by have := T.xLen_pos P 0; nlinarith
  have hcapQ : 0 ≤ T.xLen Q 0 + T.p 0 * tQ := by have := T.xLen_pos Q 0; nlinarith
  let xP : ℤ := min Hx (T.xLen P 0 + T.p 0 * tP)
  let xQ : ℤ := Hx - xP
  have hxP0 : 0 ≤ xP := le_min hHx0 hcapP
  have hxPle : xP ≤ T.xLen P 0 + T.p 0 * tP := min_le_right _ _
  have hxQ0 : 0 ≤ xQ := by dsimp only [xQ, xP]; omega
  have hxQle : xQ ≤ T.xLen Q 0 + T.p 0 * tQ := by
    have : T.p 0 * tP + T.p 0 * tQ = T.p 0 * Ht := by rw [← ht_sum]; ring
    dsimp only [xQ, xP]; omega
  have hx_sum : xP + xQ = Hx := by dsimp only [xQ]; ring
  -- Step 3: Distribute integer masses `Hy = yP + yQ` via `greedy_int_alloc`.
  have htotP0 : 0 ≤ T.a P + T.b * xP + T.c * tP := by have := T.a_pos P; nlinarith
  have htotQ0 : 0 ≤ T.a Q + T.b * xQ + T.c * tQ := by have := T.a_pos Q; nlinarith
  have htot_le : T.a P + T.b * xP + T.c * tP ≤ ∑ r : Fin 3, Hy r := by
    rw [hHy_sum, ← hx_sum, ← ht_sum]; linarith
  obtain ⟨yP, hyP_bd, hyP_sum⟩ :=
    greedy_int_alloc Finset.univ Hy (fun r _ => hHy0 r) (T.a P + T.b * xP + T.c * tP) htotP0 htot_le
  let yQ : Fin 3 → ℤ := fun r => Hy r - yP r
  have hyP0 : ∀ r : Fin 3, 0 ≤ yP r := fun r => (hyP_bd r (Finset.mem_univ r)).1
  have hyQ0 : ∀ r : Fin 3, 0 ≤ yQ r := fun r => by
    dsimp only [yQ]; linarith [(hyP_bd r (Finset.mem_univ r)).2]
  have hyQ_sum : ∑ r : Fin 3, yQ r = T.a Q + T.b * xQ + T.c * tQ := by
    dsimp only [yQ]; rw [Finset.sum_sub_distrib, hHy_sum, hyP_sum, ← hx_sum, ← ht_sum]; ring
  -- Step 4: Lift both real points to lattice points `p ∈ P`, `q ∈ Q` with `p + q = z`.
  have hlift : ∀ (M : SmoothPolytopeD F) (x t : ℤ) (y : Fin 3 → ℤ),
      0 ≤ t → t ≤ 1 → 0 ≤ x → x ≤ T.xLen M 0 + T.p 0 * t →
      (∀ r, 0 ≤ y r) → ∑ r : Fin 3, y r = T.a M + T.b * x + T.c * t →
      ∃ pt : Fin 4 → ℤ, InP M pt ∧ D M T.xRay pt = x ∧ D M T.tRay pt = t ∧
        ∀ r, D M (T.yRay r) pt = y r := by
    intro M x t y ht0' ht1' hx0' hxle' hy0' hysum'
    obtain ⟨ptR, hptM, hptx, hptt, hpty⟩ := hfull_strip M (x : ℝ) (t : ℝ) (fun r => (y r : ℝ))
      (by exact_mod_cast ht0') (by exact_mod_cast ht1')
      (by exact_mod_cast hx0') (by exact_mod_cast hxle')
      (fun r => by exact_mod_cast hy0' r) (by exact_mod_cast hysum')
    let coords : Fin 4 → ℤ := fun idx =>
      if idx = T.xIdx 0 then x else if idx = T.tIdx 0 then t
      else if idx = T.yIdx 0 1 (by decide) then y 1 else y 2
    have hcoords : ∀ idx : Fin 4, DR M (F.coneRays (T.baseCone 0) idx) ptR = (coords idx : ℝ) := by
      intro idx
      let π := T.chartPerm 0 1 2 (by decide) (by decide) (by decide)
      obtain ⟨k, rfl⟩ := π.surjective idx
      fin_cases k
      · change DR M (F.coneRays (T.baseCone 0) (T.xIdx 0)) ptR = (coords (T.xIdx 0) : ℝ)
        simp only [T.coneRays_xIdx, coords, ↓reduceIte]; exact hptx
      · change DR M (F.coneRays (T.baseCone 0) (T.tIdx 0)) ptR = (coords (T.tIdx 0) : ℝ)
        simp only [T.coneRays_tIdx, coords, (T.xIdx_ne_tIdx 0).symm, ↓reduceIte]; exact hptt
      · change DR M (F.coneRays (T.baseCone 0) (T.yIdx 0 1 (by decide))) ptR =
          (coords (T.yIdx 0 1 (by decide)) : ℝ)
        simp only [T.coneRays_yIdx 0 1 (by decide), coords,
          (T.xIdx_ne_yIdx (by decide : (1 : Fin 3) ≠ 0)).symm,
          (T.tIdx_ne_yIdx (by decide : (1 : Fin 3) ≠ 0)).symm, ↓reduceIte]; exact hpty 1
      · change DR M (F.coneRays (T.baseCone 0) (T.yIdx 0 2 (by decide))) ptR =
          (coords (T.yIdx 0 2 (by decide)) : ℝ)
        simp only [T.coneRays_yIdx 0 2 (by decide), coords,
          (T.xIdx_ne_yIdx (by decide : (2 : Fin 3) ≠ 0)).symm,
          (T.tIdx_ne_yIdx (by decide : (2 : Fin 3) ≠ 0)).symm,
          (T.yIdx_ne_yIdx (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0) (by decide)),
          ↓reduceIte]; exact hpty 2
    obtain ⟨heq, hin⟩ := inP_of_mem_toSet_int_slacks hptM coords hcoords
    refine ⟨chartPt M (T.baseCone 0) coords, hin, ?_, ?_, fun r => ?_⟩
    · have : (D M T.xRay (chartPt M (T.baseCone 0) coords) : ℝ) = (x : ℝ) := by
        rw [← DR_toReal, heq, hptx]
      exact_mod_cast this
    · have : (D M T.tRay (chartPt M (T.baseCone 0) coords) : ℝ) = (t : ℝ) := by
        rw [← DR_toReal, heq, hptt]
      exact_mod_cast this
    · have : (D M (T.yRay r) (chartPt M (T.baseCone 0) coords) : ℝ) = (y r : ℝ) := by
        rw [← DR_toReal, heq, hpty r]
      exact_mod_cast this
  obtain ⟨p, hpP, hpx, hpt, hpy⟩ := hlift P xP tP yP htP0 htP1 hxP0 hxPle hyP0 hyP_sum
  obtain ⟨q, hqQ, hqx, hqt, hqy⟩ := hlift Q xQ tQ yQ htQ0 htQ1 hxQ0 hxQle hyQ0 hyQ_sum
  refine ⟨p, q, hpP, hqQ, ?_⟩
  refine T.eq_of_D_tri_eq (P.add Q) 0 ?_ ?_ ?_
  · rw [D_add_pt_tri, hpx, hqx]; exact hx_sum
  · rw [D_add_pt_tri, hpt, hqt]; exact ht_sum
  · intro r _; rw [D_add_pt_tri, hpy r, hqy r]; dsimp only [yQ, Hy]; ring

/-- When both `p j ≥ 1` and `swap.p j ≥ 1` at a label `j`, Lemma `polysq` (`smooth_twoface_polysq`)
    gives the entire square `[1, 2]^2` inside the pure polygon `D_j` of every `L`. -/
lemma pure_polysq_of_pos_slopes (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3)
    (hpx : 1 ≤ T.p j) (hpt : 1 ≤ T.swap.p j) :
    ∀ x t : ℤ, 1 ≤ x → x ≤ 2 → 1 ≤ t → t ≤ 2 → InP L (T.purePt L j x t) := by
  have h := smooth_twoface_polysq L (T.baseCone j) (T.xIdx_ne_tIdx j) hpx hpt
  exact fun x t hx1 hx2 ht1 ht2 => h.2.2.2.2.2.1 x t hx1 hx2 ht1 ht2

/-! ### 3. Section 9.1 — Diagonals and Lemma `transfer` (`shared_label_transfer`) -/

/-- A facet ray `g` is a *diagonal specifying `s`* on `L` if its slack has the form
    `D L g p = 2 - x(p) - t(p) + γ * y_s(p)` with `γ ≥ 1`. -/
def IsDiagonal (T : TriConfig F) (L : SmoothPolytopeD F) (s : Fin 3) (g : F.RayIdx) (γ : ℤ) : Prop :=
  1 ≤ γ ∧ ∀ p : Fin 4 → ℤ,
    D L g p = 2 - D L T.xRay p - D L T.tRay p + γ * D L (T.yRay s) p

/-- There exists a diagonal specifying `s` on `L`. -/
def HasDiagonal (T : TriConfig F) (L : SmoothPolytopeD F) (s : Fin 3) : Prop :=
  ∃ g : F.RayIdx, ∃ γ : ℤ, T.IsDiagonal L s g γ

lemma isDiagonal_swap (T : TriConfig F) (L : SmoothPolytopeD F) (s : Fin 3) (g : F.RayIdx) (γ : ℤ) :
    T.swap.IsDiagonal L s g γ ↔ T.IsDiagonal L s g γ := by
  unfold IsDiagonal swap; simp only; constructor <;> rintro ⟨hγ, h⟩ <;> refine ⟨hγ, fun p => ?_⟩ <;>
    linarith [h p]

lemma hasDiagonal_swap (T : TriConfig F) (L : SmoothPolytopeD F) (s : Fin 3) :
    T.swap.HasDiagonal L s ↔ T.HasDiagonal L s := by
  unfold HasDiagonal; simp only [isDiagonal_swap]

lemma isDiagonal_DR (T : TriConfig F) {L : SmoothPolytopeD F} {s : Fin 3} {g : F.RayIdx} {γ : ℤ}
    (hd : T.IsDiagonal L s g γ) (pt : Fin 4 → ℝ) :
    DR L g pt = 2 - DR L T.xRay pt - DR L T.tRay pt + (γ : ℝ) * DR L (T.yRay s) pt := by
  -- Both sides are affine functions agreeing at `baseCone s` and all 4 edge steps.
  obtain ⟨j, k, hjs, hks, hjk, _⟩ := fin3_other_two s
  have h0 : DR L g (toReal (L.vertex (T.baseCone j))) = 2 := by
    rw [DR_toReal, hd.2]
    have hx : D L T.xRay (L.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_xIdx j, D_tight]
    have ht : D L T.tRay (L.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_tIdx j, D_tight]
    have hs : D L (T.yRay s) (L.vertex (T.baseCone j)) = 0 := by
      rw [← T.coneRays_yIdx j s hjs.symm, D_tight]
    rw [hx, ht, hs]; norm_num
  have hE : ∀ idx : Fin 4,
      -E F g (F.edgeStep (T.baseCone j) idx) =
        if idx = T.xIdx j then -1 else if idx = T.tIdx j then -1
        else if idx = T.yIdx j s hjs.symm then γ else 0 := by
    intro idx
    have hp := hd.2 (L.vertex (T.baseCone j) + F.edgeStep (T.baseCone j) idx)
    have h0' := hd.2 (L.vertex (T.baseCone j))
    simp only [D_add] at hp
    have hEx : -E F T.xRay (F.edgeStep (T.baseCone j) idx) = if idx = T.xIdx j then 1 else 0 := by
      rw [← T.coneRays_xIdx j]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      by_cases h : idx = T.xIdx j <;> simp [h, eq_comm]
    have hEt : -E F T.tRay (F.edgeStep (T.baseCone j) idx) = if idx = T.tIdx j then 1 else 0 := by
      rw [← T.coneRays_tIdx j]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      by_cases h : idx = T.tIdx j <;> simp [h, eq_comm]
    have hEs : -E F (T.yRay s) (F.edgeStep (T.baseCone j) idx) =
        if idx = T.yIdx j s hjs.symm then 1 else 0 := by
      rw [← T.coneRays_yIdx j s hjs.symm]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      by_cases h : idx = T.yIdx j s hjs.symm <;> simp [h, eq_comm]
    have hx_ne_t := T.xIdx_ne_tIdx j
    have hx_ne_s := T.xIdx_ne_yIdx hjs.symm
    have ht_ne_s := T.tIdx_ne_yIdx hjs.symm
    have hdiff : -E F g (F.edgeStep (T.baseCone j) idx) =
        -(-E F T.xRay (F.edgeStep (T.baseCone j) idx)) -
        (-E F T.tRay (F.edgeStep (T.baseCone j) idx)) +
        γ * (-E F (T.yRay s) (F.edgeStep (T.baseCone j) idx)) := by
      rw [h0'] at hp; ring_nf at hp ⊢; linarith
    rw [hdiff, hEx, hEt, hEs]
    by_cases h1 : idx = T.xIdx j
    · subst h1; simp [hx_ne_t, hx_ne_s]
    · by_cases h2 : idx = T.tIdx j
      · subst h2; simp [hx_ne_t.symm, ht_ne_s]
      · by_cases h3 : idx = T.yIdx j s hjs.symm
        · subst h3; simp [hx_ne_s.symm, ht_ne_s.symm]
        · simp [h1, h2, h3]
  rw [DR_expand_at_cone L (T.baseCone j) g pt]
  have hD0 : (D L g (L.vertex (T.baseCone j)) : ℝ) = 2 := by rw [← DR_toReal, h0]
  rw [hD0]
  let π := T.chartPerm j s k hjs.symm hjk.symm hks.symm
  rw [← Equiv.sum_comp π, Fin.sum_univ_four]
  have hπ0 : π 0 = T.xIdx j := rfl
  have hπ1 : π 1 = T.tIdx j := rfl
  have hπ2 : π 2 = T.yIdx j s hjs.symm := rfl
  have hπ3 : π 3 = T.yIdx j k hjk.symm := rfl
  rw [hπ0, hπ1, hπ2, hπ3, T.coneRays_xIdx, T.coneRays_tIdx,
    T.coneRays_yIdx j s hjs.symm, T.coneRays_yIdx j k hjk.symm]
  have hE0 : -(E F g (F.edgeStep (T.baseCone j) (T.xIdx j)) : ℝ) = -1 := by
    have := hE (T.xIdx j); simp only [↓reduceIte] at this; exact_mod_cast this
  have hE1 : -(E F g (F.edgeStep (T.baseCone j) (T.tIdx j)) : ℝ) = -1 := by
    have := hE (T.tIdx j); simp only [(T.xIdx_ne_tIdx j).symm, ↓reduceIte] at this; exact_mod_cast this
  have hE2 : -(E F g (F.edgeStep (T.baseCone j) (T.yIdx j s hjs.symm)) : ℝ) = (γ : ℝ) := by
    have := hE (T.yIdx j s hjs.symm)
    simp only [(T.xIdx_ne_yIdx hjs.symm).symm, (T.tIdx_ne_yIdx hjs.symm).symm, ↓reduceIte] at this
    exact_mod_cast this
  have hE3 : -(E F g (F.edgeStep (T.baseCone j) (T.yIdx j k hjk.symm)) : ℝ) = 0 := by
    have := hE (T.yIdx j k hjk.symm)
    simp only [(T.xIdx_ne_yIdx hjk.symm).symm, (T.tIdx_ne_yIdx hjk.symm).symm,
      T.yIdx_ne_yIdx hjk.symm hjs.symm hks, ↓reduceIte] at this
    exact_mod_cast this
  rw [hE0, hE1, hE2, hE3]; ring

/-- **Section 9.1 Claim:** at a shared label `j` with `xLen L j = 1` and `β j l = 1` (`l` ordinary,
    `k` third label, `b, c ≥ 1`, `¬ SumTwoNarrow L`):
    1. Either `max_{y_k = 0} (x + t) ≥ 3` OR a diagonal specifies `k` on `L`.
    2. Always `max_L (x + t) ≥ 3`. -/
lemma shared_reach_three (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (L : SmoothPolytopeD F) (hN : ¬ SumTwoNarrow L)
    {j l k : Fin 3} (hsh : T.IsShared P Q j) (hord : T.IsOrdinary P Q l)
    (hkj : k ≠ j) (hkl : k ≠ l) (hB1 : T.xLen L j = 1) (hβl1 : T.β j l = 1) :
    ((∃ pt ∈ L.toSet, DR L (T.yRay k) pt = 0 ∧ 3 ≤ DR L T.xRay pt + DR L T.tRay pt) ∨
      T.HasDiagonal L k) ∧
    (∃ pt ∈ L.toSet, 3 ≤ DR L T.xRay pt + DR L T.tRay pt) := by
  have hlj : l ≠ j := fun h => hsh (h ▸ hord)
  obtain ⟨_, hpr_t, hp, htLen, hβ_nn⟩ := T.shared_props (by omega) (by omega) hsh
  have htLen1 : T.tLen L j = 1 := by rw [htLen L, hB1]
  have hdk_nn : 0 ≤ T.β j k := hβ_nn k
  have hW_eq : ∀ p : Fin 4 → ℤ,
      D L (T.primRay j) p = 1 - D L T.xRay p - D L T.tRay p +
        D L (T.yRay l) p + T.β j k * D L (T.yRay k) p := by
    intro p; rw [T.D_primRay_eq, hB1, hp, fin3_sum_three hlj hkj hkl.symm]
    simp [hβl1]; ring
  have hW_eqR : ∀ pt : Fin 4 → ℝ,
      DR L (T.primRay j) pt = 1 - DR L T.xRay pt - DR L T.tRay pt +
        DR L (T.yRay l) pt + (T.β j k : ℝ) * DR L (T.yRay k) pt := by
    intro pt; rw [T.DR_primRay_eq, hB1, hp, fin3_sum_three hlj hkj hkl.symm]
    simp [hβl1]; ring
  by_cases hreach_k : ∃ pt ∈ L.toSet, DR L (T.yRay k) pt = 0 ∧ 3 ≤ DR L T.xRay pt + DR L T.tRay pt
  · rcases hreach_k with ⟨pt, hptL, hptk, hpt3⟩
    exact ⟨Or.inl ⟨pt, hptL, hptk, hpt3⟩, ⟨pt, hptL, hpt3⟩⟩
  · -- Suppose every lattice point `p ∈ L` with `y_k(p) = 0` has `x + t ≤ 2`.
    have hmax_le2 : ∀ p : Fin 4 → ℤ, InP L p → D L (T.yRay k) p = 0 →
        D L T.xRay p + D L T.tRay p ≤ 2 := by
      intro p hpL hpk0
      by_contra hgt
      apply hreach_k
      refine ⟨toReal p, inP_iff.mp hpL, by rw [DR_toReal, hpk0, Int.cast_zero], ?_⟩
      rw [DR_toReal, DR_toReal]
      exact_mod_cast (by omega : (3 : ℤ) ≤ D L T.xRay p + D L T.tRay p)
    -- Cone `σ_x = F.adj (baseCone j) (xIdx j)` at `(1, 0, 0, 0)`.
    let σ_x := F.adj (T.baseCone j) (T.xIdx j)
    let m_W : Fin 4 := oppIdx F (T.baseCone j) (T.xIdx j)
    have hm_W : F.coneRays σ_x m_W = T.primRay j := rfl
    obtain ⟨m_t, hm_t⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
    rw [T.coneRays_tIdx j] at hm_t
    obtain ⟨m_l, hm_l⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j l hlj)
      (T.xIdx_ne_yIdx hlj).symm
    rw [T.coneRays_yIdx j l hlj] at hm_l
    obtain ⟨m_k, hm_k⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j k hkj)
      (T.xIdx_ne_yIdx hkj).symm
    rw [T.coneRays_yIdx j k hkj] at hm_k
    have hml_W : m_l ≠ m_W := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j l hlj)
        (by rw [T.coneRays_yIdx j l hlj, ← hm_l, e]; rfl)
    have hml_t : m_l ≠ m_t := fun e => T.yRay_ne_tRay l (hm_l.symm.trans (e ▸ hm_t))
    have hml_k : m_l ≠ m_k := fun e => hkl.symm (T.yRay_injective (hm_l.symm.trans (e ▸ hm_k)))
    have hmW_t : m_W ≠ m_t := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j)
        (by rw [T.coneRays_tIdx j, ← hm_t, ← e]; rfl)
    have hmW_k : m_W ≠ m_k := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j k hkj)
        (by rw [T.coneRays_yIdx j k hkj, ← hm_k, ← e]; rfl)
    have hmt_k : m_t ≠ m_k := fun e => (T.yRay_ne_tRay k).symm (hm_t.symm.trans (e ▸ hm_k))
    let τ := F.adj σ_x m_l
    have hτ_W : D L (T.primRay j) (L.vertex τ) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_W hml_W.symm; rw [hm_W] at hm; rw [← hm, D_tight]
    have hτ_t : D L T.tRay (L.vertex τ) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_t hml_t.symm; rw [hm_t] at hm; rw [← hm, D_tight]
    have hτ_k : D L (T.yRay k) (L.vertex τ) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_k hml_k.symm; rw [hm_k] at hm; rw [← hm, D_tight]
    have hτ_l : D L (T.yRay l) (L.vertex τ) = L.edgeLength σ_x m_l := by
      unfold SmoothPolytopeD.edgeLength D; rw [hm_l]
    have hlen_l : L.edgeLength σ_x m_l = 1 := by
      have hW := hW_eq (L.vertex τ)
      rw [hτ_W, hτ_t, hτ_k, hτ_l] at hW
      have hbd := hmax_le2 (L.vertex τ) (InP.vert L τ) hτ_k
      have hpos := L.edgeLength_pos σ_x m_l
      omega
    -- Opposite facet `g := oppRay F σ_x m_l`.
    let g : F.RayIdx := oppRay F σ_x m_l
    let c_t : ℤ := -E F g (F.edgeStep σ_x m_t)
    let q : ℤ := -E F g (F.edgeStep σ_x m_W)
    let h : ℤ := -E F g (F.edgeStep σ_x m_k)
    have hg_eq : ∀ p : Fin 4 → ℤ,
        D L g p = 1 - D L (T.yRay l) p + c_t * D L T.tRay p +
          q * D L (T.primRay j) p + h * D L (T.yRay k) p := by
      intro p
      dsimp only [g]
      rw [D_oppRay_eq L σ_x m_l p, hlen_l, hm_l]
      have herase : Finset.univ.erase m_l = {m_t, m_W, m_k} := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hne
          let π := equivOfFour m_l m_t m_W m_k hml_t hml_W hml_k hmW_t.symm hmt_k hmW_k
          obtain ⟨idx, rfl⟩ := π.surjective m
          fin_cases idx
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact hml_t.symm
          · exact hml_W.symm
          · exact hml_k.symm
      rw [herase, Finset.sum_insert (by simp [hmW_t.symm, hmt_k]),
        Finset.sum_insert (by simp [hmW_k]), Finset.sum_singleton, hm_t, hm_W, hm_k]
      dsimp only [c_t, q, h, g]; ring
    -- Step A: Prove `c_t = 0`.
    have hct_ge : 0 ≤ c_t := by
      -- Release `y_l` from `σ_t = F.adj (baseCone j) (tIdx j)` to `τ_t`: `t = 2, y_l = 1, W = 0, y_k = 0`.
      let σ_t := F.adj (T.baseCone j) (T.tIdx j)
      obtain ⟨m_lt, hm_lt⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j l hlj)
        (T.tIdx_ne_yIdx hlj).symm
      rw [T.coneRays_yIdx j l hlj] at hm_lt
      let τ_t := F.adj σ_t m_lt
      have hτt_x : D L T.xRay (L.vertex τ_t) = 0 := by
        obtain ⟨m1, hm1⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
        rw [T.coneRays_xIdx j] at hm1
        have hne : m1 ≠ m_lt := fun e => (T.yRay_ne_xRay l).symm (hm1.symm.trans (e ▸ hm_lt))
        obtain ⟨m2, hm2⟩ := F.adj_shares σ_t m_lt m1 hne
        rw [hm1] at hm2; rw [← hm2, D_tight]
      have hτt_k : D L (T.yRay k) (L.vertex τ_t) = 0 := by
        obtain ⟨m1, hm1⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j k hkj)
          (T.tIdx_ne_yIdx hkj).symm
        rw [T.coneRays_yIdx j k hkj] at hm1
        have hne : m1 ≠ m_lt := fun e => hkl (T.yRay_injective (hm1.symm.trans (e ▸ hm_lt)))
        obtain ⟨m2, hm2⟩ := F.adj_shares σ_t m_lt m1 hne
        rw [hm1] at hm2; rw [← hm2, D_tight]
      have hτt_W : D L (T.primRay j) (L.vertex τ_t) = 0 := by
        rw [hpr_t]
        have hne : oppIdx F (T.baseCone j) (T.tIdx j) ≠ m_lt := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.tIdx j) (T.yIdx j l hlj)
            (by rw [T.coneRays_yIdx j l hlj, ← hm_lt, ← e]; rfl)
        obtain ⟨m2, hm2⟩ := F.adj_shares σ_t m_lt (oppIdx F (T.baseCone j) (T.tIdx j)) hne
        change F.coneRays τ_t m2 = oppRay F (T.baseCone j) (T.tIdx j) at hm2
        rw [← hm2, D_tight]
      have hτt_l : D L (T.yRay l) (L.vertex τ_t) = L.edgeLength σ_t m_lt := by
        unfold SmoothPolytopeD.edgeLength D; rw [hm_lt]
      have hW := hW_eq (L.vertex τ_t)
      rw [hτt_W, hτt_x, hτt_k, hτt_l] at hW
      have hbd := hmax_le2 (L.vertex τ_t) (InP.vert L τ_t) hτt_k
      have hpos := L.edgeLength_pos σ_t m_lt
      have hlen_lt : L.edgeLength σ_t m_lt = 1 := by omega
      have hτt_t : D L T.tRay (L.vertex τ_t) = 2 := by omega
      have hnn := InP.vert L τ_t g
      rw [hg_eq, hτt_l, hlen_lt, hτt_t, hτt_W, hτt_k] at hnn
      omega
    have hct_le : c_t ≤ 0 := by
      -- Release `tRay` at `τ`: `t = 1, W = 0, y_k = 0, g = 0`.
      obtain ⟨m_t', hm_t'⟩ := F.adj_shares σ_x m_l m_t hml_t.symm
      rw [hm_t] at hm_t'
      let p_t : Fin 4 → ℤ := L.vertex τ + F.edgeStep τ m_t'
      have hp_t_L : InP L p_t := inP_iff.mpr (L.first_step_mem τ m_t')
      have hpt_sl : ∀ m : Fin 4, D L (F.coneRays τ m) p_t = if m = m_t' then 1 else 0 := by
        intro m; dsimp only [p_t]
        rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
        split_ifs <;> simp
      have hpt_t : D L T.tRay p_t = 1 := by rw [← hm_t', hpt_sl m_t']; simp
      have hpt_W : D L (T.primRay j) p_t = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_W hml_W.symm; rw [hm_W] at hm
        rw [← hm, hpt_sl m]
        have hne : m ≠ m_t' := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j)
            (by rw [T.coneRays_tIdx j, ← hm_t', ← e, hm]; rfl)
        simp [hne]
      have hpt_k : D L (T.yRay k) p_t = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_k hml_k.symm; rw [hm_k] at hm
        rw [← hm, hpt_sl m]
        have hne : m ≠ m_t' := fun e => T.yRay_ne_tRay k (hm.symm.trans (e ▸ hm_t'))
        simp [hne]
      have hpt_g : D L g p_t = 0 := by
        change D L (F.coneRays τ (oppIdx F σ_x m_l)) p_t = 0
        rw [hpt_sl]
        have hne : oppIdx F σ_x m_l ≠ m_t' := fun e =>
          oppRay_ne_coneRays F σ_x m_l m_t (by rw [hm_t, ← hm_t', ← e]; rfl)
        simp [hne]
      have hW := hW_eq p_t; rw [hpt_W, hpt_t, hpt_k] at hW
      have hg := hg_eq p_t; rw [hpt_g, hpt_t, hpt_W, hpt_k] at hg
      have hbd := hmax_le2 p_t hp_t_L hpt_k; rw [hpt_t] at hbd
      omega
    have hct : c_t = 0 := le_antisymm hct_le hct_ge
    -- Step B: Prove `q = 1`.
    have hq_ge : 1 ≤ q := by
      have hmem : T.purePtR L l 1 0 ∈ L.toSet :=
        T.purePtR_mem_xAxis L l zero_le_one (by exact_mod_cast T.xLen_pos L l)
      have hpin : InP L (T.purePt L l 1 0) := inP_iff.mpr (by simpa [T.toReal_purePt] using hmem)
      have hnn := hpin g
      rw [hg_eq, hct, T.D_tRay_purePt, T.D_yRay_purePt_self, T.D_yRay_purePt_ne L hkl,
        hW_eq, T.D_xRay_purePt, T.D_tRay_purePt, T.D_yRay_purePt_self, T.D_yRay_purePt_ne L hkl] at hnn
      have hab : 2 ≤ T.a L + T.b := by have := T.a_pos L; omega
      nlinarith
    have hq_le : q ≤ 1 := by
      -- Release `primRay j` at `τ`: `t = 0, y_k = 0, g = 0, W = 1` ⇒ `x = 1 + q ≤ 2`.
      obtain ⟨m_W', hm_W'⟩ := F.adj_shares σ_x m_l m_W hml_W.symm
      rw [hm_W] at hm_W'
      let p_W : Fin 4 → ℤ := L.vertex τ + F.edgeStep τ m_W'
      have hpW_L : InP L p_W := inP_iff.mpr (L.first_step_mem τ m_W')
      have hpW_sl : ∀ m : Fin 4, D L (F.coneRays τ m) p_W = if m = m_W' then 1 else 0 := by
        intro m; dsimp only [p_W]
        rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
        split_ifs <;> simp
      have hpW_W : D L (T.primRay j) p_W = 1 := by rw [← hm_W', hpW_sl m_W']; simp
      have hpW_t : D L T.tRay p_W = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_t hml_t.symm; rw [hm_t] at hm
        rw [← hm, hpW_sl m]
        have hne : m ≠ m_W' := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j)
            (by rw [T.coneRays_tIdx j, ← hm, e, hm_W']; rfl)
        simp [hne]
      have hpW_k : D L (T.yRay k) p_W = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares σ_x m_l m_k hml_k.symm; rw [hm_k] at hm
        rw [← hm, hpW_sl m]
        have hne : m ≠ m_W' := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j k hkj)
            (by rw [T.coneRays_yIdx j k hkj, ← hm, e, hm_W']; rfl)
        simp [hne]
      have hpW_g : D L g p_W = 0 := by
        change D L (F.coneRays τ (oppIdx F σ_x m_l)) p_W = 0
        rw [hpW_sl]
        have hne : oppIdx F σ_x m_l ≠ m_W' := fun e =>
          oppRay_ne_coneRays F σ_x m_l m_W (by rw [hm_W, ← hm_W', ← e]; rfl)
        simp [hne]
      have hW := hW_eq p_W; rw [hpW_W, hpW_t, hpW_k] at hW
      have hg := hg_eq p_W; rw [hpW_g, hct, hpW_t, hpW_W, hpW_k] at hg
      have hbd := hmax_le2 p_W hpW_L hpW_k; rw [hpW_t] at hbd
      omega
    have hq1 : q = 1 := le_antisymm hq_le hq_ge
    -- Step C: Substitute `W` into `g`: `g = 2 - x - t + γ y_k` with `γ = β j k + h`.
    set γ : ℤ := T.β j k + h
    have hg_diag : ∀ p : Fin 4 → ℤ,
        D L g p = 2 - D L T.xRay p - D L T.tRay p + γ * D L (T.yRay k) p := by
      intro p; rw [hg_eq p, hct, hq1, hW_eq p]; dsimp only [γ]; ring
    -- Step D: Show `0 ≤ γ`.
    have hγ_nn : 0 ≤ γ := by
      by_cases hdk_pos : 1 ≤ T.β j k
      · -- Release `y_k` at `σ_x`: `t = 0, y_l = 0, y_k = 1, W = 0` ⇒ `x = 1 + β j k`.
        let p_k : Fin 4 → ℤ := L.vertex σ_x + F.edgeStep σ_x m_k
        have hpk_L : InP L p_k := inP_iff.mpr (L.first_step_mem σ_x m_k)
        have hpk_sl : ∀ m : Fin 4, D L (F.coneRays σ_x m) p_k = if m = m_k then 1 else 0 := by
          intro m; dsimp only [p_k]
          rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
          split_ifs <;> simp
        have hpk_k : D L (T.yRay k) p_k = 1 := by rw [← hm_k, hpk_sl m_k]; simp
        have hpk_t : D L T.tRay p_k = 0 := by rw [← hm_t, hpk_sl m_t]; simp [hmt_k]
        have hpk_l : D L (T.yRay l) p_k = 0 := by rw [← hm_l, hpk_sl m_l]; simp [hml_k]
        have hpk_W : D L (T.primRay j) p_k = 0 := by rw [← hm_W, hpk_sl m_W]; simp [hmW_k]
        have hW := hW_eq p_k; rw [hpk_W, hpk_t, hpk_l, hpk_k] at hW
        have hnn := hpk_L g; rw [hg_diag p_k, hpk_t, hpk_k] at hnn
        omega
      · -- `β j k = 0`: `k` is shared with the same `W`; release `y_l` at `F.adj (baseCone k) (xIdx k)`.
        have hdk0 : T.β j k = 0 := by omega
        obtain ⟨_, hpr_k, hxLen_k⟩ := T.shared_zero_coeff_is_shared (by omega) (by omega) hsh hkj hdk0
        let σ_kx := F.adj (T.baseCone k) (T.xIdx k)
        obtain ⟨m_kl, hm_kl⟩ := F.adj_shares (T.baseCone k) (T.xIdx k) (T.yIdx k l hkl.symm)
          (T.xIdx_ne_yIdx hkl.symm).symm
        rw [T.coneRays_yIdx k l hkl.symm] at hm_kl
        let p_kl : Fin 4 → ℤ := L.vertex σ_kx + F.edgeStep σ_kx m_kl
        have hpkl_L : InP L p_kl := inP_iff.mpr (L.first_step_mem σ_kx m_kl)
        have hpkl_sl : ∀ m : Fin 4, D L (F.coneRays σ_kx m) p_kl = if m = m_kl then 1 else 0 := by
          intro m; dsimp only [p_kl]
          rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
          split_ifs <;> simp
        have hpkl_l : D L (T.yRay l) p_kl = 1 := by rw [← hm_kl, hpkl_sl m_kl]; simp
        have hpkl_t : D L T.tRay p_kl = 0 := by
          obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone k) (T.xIdx k) (T.tIdx k) (T.xIdx_ne_tIdx k).symm
          rw [T.coneRays_tIdx k] at hm; rw [← hm, hpkl_sl m]
          have hne : m ≠ m_kl := fun e => (T.yRay_ne_tRay l).symm (hm.symm.trans (e ▸ hm_kl))
          simp [hne]
        have hpkl_j : D L (T.yRay j) p_kl = 0 := by
          obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone k) (T.xIdx k) (T.yIdx k j hkj.symm)
            (T.xIdx_ne_yIdx hkj.symm).symm
          rw [T.coneRays_yIdx k j hkj.symm] at hm; rw [← hm, hpkl_sl m]
          have hne : m ≠ m_kl := fun e => hlj.symm (T.yRay_injective (hm.symm.trans (e ▸ hm_kl)))
          simp [hne]
        have hpkl_W : D L (T.primRay j) p_kl = 0 := by
          rw [← hpr_k]
          change D L (F.coneRays σ_kx (oppIdx F (T.baseCone k) (T.xIdx k))) p_kl = 0
          rw [hpkl_sl]
          have hne : oppIdx F (T.baseCone k) (T.xIdx k) ≠ m_kl := fun e =>
            oppRay_ne_coneRays F (T.baseCone k) (T.xIdx k) (T.yIdx k l hkl.symm)
              (by rw [T.coneRays_yIdx k l hkl.symm, ← hm_kl, ← e]; rfl)
          simp [hne]
        have hW := hW_eq p_kl; rw [hpkl_W, hpkl_t, hpkl_l, hdk0] at hW
        have hpkl_x : D L T.xRay p_kl = 2 := by omega
        have hpkl_k : D L (T.yRay k) p_kl = T.a L + 2 * T.b - 1 := by
          have hm := T.mass_sum L p_kl
          rw [fin3_sum_three hlj hkj hkl.symm, hpkl_j, hpkl_l, hpkl_x, hpkl_t] at hm
          omega
        have hnn := hpkl_L g; rw [hg_diag p_kl, hpkl_x, hpkl_t, hpkl_k] at hnn
        have hpos_k : 2 ≤ T.a L + 2 * T.b - 1 := by have := T.a_pos L; omega
        nlinarith
    -- Step E: `γ ≠ 0` by `¬ SumTwoNarrow L`.
    have hγ_pos : 1 ≤ γ := by
      by_contra hlt
      have hγ0 : γ = 0 := by omega
      apply hN
      have hg_ne_x : g ≠ T.xRay := fun e => by
        have h1 := hg_diag (L.vertex (T.baseCone j))
        rw [e, ← T.coneRays_xIdx j, D_tight, ← T.coneRays_tIdx j, D_tight, hγ0] at h1
        omega
      have hg_ne_t : g ≠ T.tRay := fun e => by
        have h1 := hg_diag (L.vertex (T.baseCone j))
        rw [e, ← T.coneRays_xIdx j, D_tight, ← T.coneRays_tIdx j, D_tight, hγ0] at h1
        omega
      exact sumTwoNarrow_of_three hg_ne_x hg_ne_t T.xRay_ne_tRay fun p => by
        have h1 := hg_diag p; rw [hγ0] at h1; omega
    have hdiag : T.HasDiagonal L k := ⟨g, γ, hγ_pos, hg_diag⟩
    -- Step F: Releasing `y_k` at `τ` stays on `g = 0` and reaches `x + t = 2 + γ ≥ 3`.
    obtain ⟨m_k', hm_k'⟩ := F.adj_shares σ_x m_l m_k hml_k.symm
    rw [hm_k] at hm_k'
    let p_yk : Fin 4 → ℤ := L.vertex τ + F.edgeStep τ m_k'
    have hpyk_L : toReal p_yk ∈ L.toSet := L.first_step_mem τ m_k'
    have hpyk_sl : ∀ m : Fin 4, D L (F.coneRays τ m) p_yk = if m = m_k' then 1 else 0 := by
      intro m; dsimp only [p_yk]
      rw [D_add, D_tight]; dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]
      split_ifs <;> simp
    have hpyk_k : D L (T.yRay k) p_yk = 1 := by rw [← hm_k', hpyk_sl m_k']; simp
    have hpyk_g : D L g p_yk = 0 := by
      change D L (F.coneRays τ (oppIdx F σ_x m_l)) p_yk = 0
      rw [hpyk_sl]
      have hne : oppIdx F σ_x m_l ≠ m_k' := fun e =>
        oppRay_ne_coneRays F σ_x m_l m_k (by rw [hm_k, ← hm_k', ← e]; rfl)
      simp [hne]
    have hpyk_sum : 3 ≤ D L T.xRay p_yk + D L T.tRay p_yk := by
      have hg := hg_diag p_yk; rw [hpyk_g, hpyk_k] at hg; omega
    refine ⟨Or.inr hdiag, ⟨toReal p_yk, hpyk_L, ?_⟩⟩
    rw [DR_toReal, DR_toReal]
    exact_mod_cast hpyk_sum

/-- **Section 9.1 — Lemma `transfer` (`shared_label_transfer`):**
    Suppose `b, c ≥ 1`, `l` is ordinary, `j` is shared with third label `k`, and `¬ SumTwoNarrow L`.
    Then at `(x, t) = (2, 1)` on `L`:
    1. If `¬ HasDiagonal L k`, then `3` units on `l` (and `0` on `k`) suffice.
    2. Always, `3` units on `l` and `1` unit on `k` suffice.
    3. If `1 ≤ β j k`, then `2` units on `l` and `1` unit on `k` suffice. -/
theorem shared_label_transfer (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (L : SmoothPolytopeD F) (hN : ¬ SumTwoNarrow L)
    {j l k : Fin 3} (hsh : T.IsShared P Q j) (hord : T.IsOrdinary P Q l)
    (hkj : k ≠ j) (hkl : k ≠ l) :
    (¬ T.HasDiagonal L k →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
        DR L (T.yRay l) pt ≤ 3 ∧ DR L (T.yRay k) pt = 0) ∧
    (∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
      DR L (T.yRay l) pt ≤ 3 ∧ DR L (T.yRay k) pt ≤ 1) ∧
    (1 ≤ T.β j k →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
        DR L (T.yRay l) pt ≤ 2 ∧ DR L (T.yRay k) pt ≤ 1) := by
  have hlj : l ≠ j := fun h => hsh (h ▸ hord)
  obtain ⟨_, _, hp, htLen, hβ_nn⟩ := T.shared_props (by omega) (by omega) hsh
  have hβl : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh hord
  have hB1 : 1 ≤ T.xLen L j := T.xLen_pos L j
  by_cases hsum3 : 3 ≤ T.xLen L j + T.β j l
  · -- Easy case: `B_L + d_l ≥ 3` ⇒ 1 unit on `l` and 0 on `k` already reaches `(2, 1)`.
    obtain ⟨pt, hptL, hptx, hptt, hptl, hptk⟩ := T.shared_transfer_of_sum_le (by omega) (by omega)
      L hsh hord (x := 2) (t := 1) (by norm_num) zero_le_one (by
        have h : ((3 : ℤ) : ℝ) ≤ ((T.xLen L j + T.β j l : ℤ) : ℝ) := by exact_mod_cast hsum3
        push_cast at h; linarith)
    have hptk0 : DR L (T.yRay k) pt = 0 := hptk k hkj hkl
    exact ⟨fun _ => ⟨pt, hptL, hptx, hptt, by linarith, hptk0⟩,
           ⟨pt, hptL, hptx, hptt, by linarith, by linarith⟩,
           fun _ => ⟨pt, hptL, hptx, hptt, by linarith, by linarith⟩⟩
  · -- Critical case: `B_L = 1` and `d_l = 1`. Invoke `several_height_criteria`!
    have hxLen1 : T.xLen L j = 1 := by omega
    have hβl1 : T.β j l = 1 := by omega
    have htLen1 : T.tLen L j = 1 := by rw [htLen L, hxLen1]
    obtain ⟨hreach_k_or_diag, hreach_all⟩ :=
      T.shared_reach_three hb hc L hN hsh hord hkj hkl hxLen1 hβl1
    -- Build the `Fin 2 ⊕ Fin 2 ≃ Fin 4` splitting at `T.baseCone j`:
    -- `inl 0 ↦ xIdx j`, `inl 1 ↦ tIdx j`, `inr 0 ↦ yIdx j l`, `inr 1 ↦ yIdx j k`.
    let π := T.chartPerm j l k hlj hkj hkl.symm
    let e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
      { toFun := fun s => match s with
          | Sum.inl 0 => 0
          | Sum.inl 1 => 1
          | Sum.inr 0 => 2
          | Sum.inr 1 => 3
        invFun := fun i => match i with
          | 0 => Sum.inl 0
          | 1 => Sum.inl 1
          | 2 => Sum.inr 0
          | 3 => Sum.inr 1
        left_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    let split : Fin 2 ⊕ Fin 2 ≃ Fin 4 := e22.trans π
    have hsp_x : F.coneRays (T.baseCone j) (split (Sum.inl 0)) = T.xRay := T.coneRays_xIdx j
    have hsp_t : F.coneRays (T.baseCone j) (split (Sum.inl 1)) = T.tRay := T.coneRays_tIdx j
    have hsp_l : F.coneRays (T.baseCone j) (split (Sum.inr 0)) = T.yRay l := T.coneRays_yIdx j l hlj
    have hsp_k : F.coneRays (T.baseCone j) (split (Sum.inr 1)) = T.yRay k := T.coneRays_yIdx j k hkj
    let β_vec : Fin 2 → ℤ := ![1, T.β j k]
    have hβ_vec : ∀ r : Fin 2, 0 ≤ β_vec r := fun r => by
      fin_cases r
      · simp [β_vec]
      · simpa [β_vec] using hβ_nn k
    have hW_multi : ∀ pt : Fin 4 → ℝ,
        DR L (T.primRay j) pt = (1 : ℤ)
          - (∑ i : Fin 2, DR L (F.coneRays (T.baseCone j) (split (Sum.inl i))) pt)
          + ∑ r : Fin 2, (β_vec r : ℝ) * DR L (F.coneRays (T.baseCone j) (split (Sum.inr r))) pt := by
      intro pt
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hsp_x, hsp_t, hsp_l, hsp_k]
      simp only [β_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul]
      rw [T.DR_primRay_eq, hxLen1, hp, fin3_sum_three hlj hkj hkl.symm]
      simp [hβl1]; ring
    have hedge_multi : ∀ i : Fin 2, L.edgeLength (T.baseCone j) (split (Sum.inl i)) = 1 := by
      intro i; fin_cases i
      · exact hxLen1
      · exact htLen1
    let z_vec : Fin 2 → ℝ := ![2, 1]
    have hz1 : ∀ i : Fin 2, 1 ≤ z_vec i := fun i => by fin_cases i <;> norm_num [z_vec]
    have hz_sum : ∑ i : Fin 2, z_vec i = ((1 : ℤ) : ℝ) + 2 := by
      rw [Fin.sum_univ_two]; norm_num [z_vec]
    -- Helper invoking `several_height_criteria` for any integral capacity pair `(C_l, C_k)` with `C_l ≥ 1`, budget `≥ 3`.
    have hrun' : ∀ (C_l C_k : ℤ), 1 ≤ C_l → (C_k = 0 ∨ 1 ≤ C_k) →
        3 ≤ C_l + T.β j k * C_k →
        (∃ pt ∈ L.toSet, (C_k = 0 → DR L (T.yRay k) pt = 0) ∧
          3 ≤ DR L T.xRay pt + DR L T.tRay pt) →
        ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
          DR L (T.yRay l) pt ≤ (C_l : ℝ) ∧ DR L (T.yRay k) pt ≤ (C_k : ℝ) := by
      intro C_l C_k hCl hCk hB3 hmax
      let Y_vec : Fin 2 → ℝ := ![(C_l : ℝ), (C_k : ℝ)]
      have hY_cond : ∀ r : Fin 2, Y_vec r = 0 ∨ 1 ≤ Y_vec r := fun r => by
        fin_cases r
        · exact Or.inr (by simp [Y_vec]; exact_mod_cast hCl)
        · rcases hCk with rfl | h
          · exact Or.inl (by simp [Y_vec])
          · exact Or.inr (by simp [Y_vec]; exact_mod_cast h)
      have hB_eq : ∑ r : Fin 2, (β_vec r : ℝ) * Y_vec r = ((C_l + T.β j k * C_k : ℤ) : ℝ) := by
        rw [Fin.sum_univ_two]; simp [β_vec, Y_vec]
      have hB_ge3 : (3 : ℝ) ≤ ∑ r : Fin 2, (β_vec r : ℝ) * Y_vec r := by
        rw [hB_eq]; exact_mod_cast hB3
      have hmaxF : ∃ pt ∈ {pt ∈ L.toSet | ∀ r : Fin 2, Y_vec r = 0 →
            DR L (F.coneRays (T.baseCone j) (split (Sum.inr r))) pt = 0},
          ((1 : ℤ) : ℝ) + 2 ≤ ∑ i : Fin 2, DR L (F.coneRays (T.baseCone j) (split (Sum.inl i))) pt := by
        obtain ⟨pt0, hpt0L, hpt0k, hpt0_3⟩ := hmax
        refine ⟨pt0, ⟨hpt0L, fun r hr0 => ?_⟩, ?_⟩
        · fin_cases r
          · exfalso
            have h0 : (C_l : ℝ) = 0 := by simpa [Y_vec] using hr0
            have h1 : (1 : ℝ) ≤ (C_l : ℝ) := by exact_mod_cast hCl
            linarith
          · change DR L (F.coneRays (T.baseCone j) (split (Sum.inr 1))) pt0 = 0
            rw [hsp_k]
            exact hpt0k (by exact_mod_cast (by simpa [Y_vec] using hr0 : (C_k : ℝ) = 0))
        · rw [Fin.sum_univ_two, hsp_x, hsp_t]; push_cast; linarith
      have hcrit := (several_height_criteria L (T.baseCone j) split (T.primRay j) 1 β_vec
        le_rfl hβ_vec hW_multi hedge_multi z_vec hz1 hz_sum Y_vec hY_cond
        ⟨C_l + T.β j k * C_k, hB_eq.symm⟩).mpr
      obtain ⟨pt, hptL, hptx, hpty⟩ := hcrit ⟨by linarith, hmaxF, fun hB2 => by linarith⟩
      refine ⟨pt, hptL, ?_, ?_, ?_, ?_⟩
      · simpa [hsp_x, z_vec] using hptx 0
      · simpa [hsp_t, z_vec] using hptx 1
      · simpa [hsp_l, Y_vec] using hpty 0
      · simpa [hsp_k, Y_vec] using hpty 1
    refine ⟨fun hnod => ?_, ?_, fun hdk1 => ?_⟩
    · rcases hreach_k_or_diag with ⟨pt0, hpt0L, hpt0k, hpt0_3⟩ | hdiag
      · obtain ⟨pt, hptL, hptx, hptt, hptl, hptk⟩ :=
          hrun' 3 0 (by omega) (Or.inl rfl) (by omega) ⟨pt0, hpt0L, fun _ => hpt0k, hpt0_3⟩
        have hptk0 : DR L (T.yRay k) pt = 0 :=
          le_antisymm (by simpa using hptk) (mem_toSet_iff_DR.mp hptL (T.yRay k))
        exact ⟨pt, hptL, hptx, hptt, by simpa using hptl, hptk0⟩
      · exact False.elim (hnod hdiag)
    · obtain ⟨pt0, hpt0L, hpt0_3⟩ := hreach_all
      obtain ⟨pt, hptL, hptx, hptt, hptl, hptk⟩ :=
        hrun' 3 1 (by omega) (Or.inr le_rfl) (by have := hβ_nn k; omega)
          ⟨pt0, hpt0L, fun h => by omega, hpt0_3⟩
      exact ⟨pt, hptL, hptx, hptt, by simpa using hptl, by simpa using hptk⟩
    · obtain ⟨pt0, hpt0L, hpt0_3⟩ := hreach_all
      obtain ⟨pt, hptL, hptx, hptt, hptl, hptk⟩ :=
        hrun' 2 1 (by omega) (Or.inr le_rfl) (by omega)
          ⟨pt0, hpt0L, fun h => by omega, hpt0_3⟩
      exact ⟨pt, hptL, hptx, hptt, by simpa using hptl, by simpa using hptk⟩

/-! ### 4. Sections 9.2–9.3 — Primary Facets, Collapse Geometry, and Lemma `collapse-cap` -/

/-- Pure `x`-endpoint at `t = 0` equals `1` (level-0 stop at label `j`). -/
def IsStop0 (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  T.xLen L j = 1

/-- Pure `x`-endpoint at `t = 1` equals `1` (level-1 stop at label `j`). -/
def IsStop1 (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  T.xLen L j + T.p j = 1

/-- Label `j` has a stop on `L` (at `t = 0` or `t = 1`). -/
def IsStop (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  T.IsStop0 L j ∨ T.IsStop1 L j

/-- Pure `x`-endpoint cone `wCone j = F.adj (baseCone j) (xIdx j)` at `(xLen L j, 0)`. -/
def wCone (T : TriConfig F) (j : Fin 3) : F.ConeIdx :=
  F.adj (T.baseCone j) (T.xIdx j)

/-- Slot of `primRay j` inside `wCone j`. -/
def wXIdx (T : TriConfig F) (j : Fin 3) : Fin 4 :=
  oppIdx F (T.baseCone j) (T.xIdx j)

/-- Slot of `tRay` inside `wCone j`. -/
def wTIdx (T : TriConfig F) (j : Fin 3) : Fin 4 :=
  Classical.choose (F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm)

/-- Slot of `yRay r` (`r ≠ j`) inside `wCone j`. -/
def wYIdx (T : TriConfig F) (j r : Fin 3) (hrj : r ≠ j) : Fin 4 :=
  Classical.choose (F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j r hrj) (T.xIdx_ne_yIdx hrj).symm)

@[simp] lemma coneRays_wXIdx (T : TriConfig F) (j : Fin 3) :
    F.coneRays (T.wCone j) (T.wXIdx j) = T.primRay j := rfl

@[simp] lemma coneRays_wTIdx (T : TriConfig F) (j : Fin 3) :
    F.coneRays (T.wCone j) (T.wTIdx j) = T.tRay :=
  (Classical.choose_spec
    (F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm)).trans
    (T.coneRays_tIdx j)

@[simp] lemma coneRays_wYIdx (T : TriConfig F) (j r : Fin 3) (hrj : r ≠ j) :
    F.coneRays (T.wCone j) (T.wYIdx j r hrj) = T.yRay r :=
  (Classical.choose_spec
    (F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j r hrj) (T.xIdx_ne_yIdx hrj).symm)).trans
    (T.coneRays_yIdx j r hrj)

lemma wXIdx_ne_wTIdx (T : TriConfig F) (j : Fin 3) : T.wXIdx j ≠ T.wTIdx j := fun e =>
  oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j)
    (by rw [T.coneRays_tIdx j, ← T.coneRays_wTIdx j, ← e]; rfl)

lemma wXIdx_ne_wYIdx (T : TriConfig F) {j r : Fin 3} (hrj : r ≠ j) :
    T.wXIdx j ≠ T.wYIdx j r hrj := fun e =>
  oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j r hrj)
    (by rw [T.coneRays_yIdx j r hrj, ← T.coneRays_wYIdx j r hrj, ← e]; rfl)

lemma wTIdx_ne_wYIdx (T : TriConfig F) {j r : Fin 3} (hrj : r ≠ j) :
    T.wTIdx j ≠ T.wYIdx j r hrj := fun e =>
  (T.yRay_ne_tRay r).symm ((T.coneRays_wTIdx j).symm.trans (e ▸ T.coneRays_wYIdx j r hrj))

lemma wYIdx_ne_wYIdx (T : TriConfig F) {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    T.wYIdx j i hij ≠ T.wYIdx j k hkj := fun e =>
  hik (T.yRay_injective ((T.coneRays_wYIdx j i hij).symm.trans (e ▸ T.coneRays_wYIdx j k hkj)))

/-- Top cone of the vertical/lifted pure edge at `wCone j`: `rCone j = F.adj (wCone j) (wTIdx j)`. -/
def rCone (T : TriConfig F) (j : Fin 3) : F.ConeIdx :=
  F.adj (T.wCone j) (T.wTIdx j)

/-- Secondary facet ray at `wCone j` opposing `tRay`: `secRay j = oppRay F (wCone j) (wTIdx j)`. -/
def secRay (T : TriConfig F) (j : Fin 3) : F.RayIdx :=
  oppRay F (T.wCone j) (T.wTIdx j)

/-- Coefficient `q` of `X = primRay j` in `secRay j`. -/
def qSec (T : TriConfig F) (j : Fin 3) : ℤ :=
  -E F (T.secRay j) (F.edgeStep (T.wCone j) (T.wXIdx j))

/-- Coefficient `c_r` of `y_r` in `secRay j` (`0` at `r = j`, `-1` at collapsed `r`, `h_r ≥ 0` off `I`). -/
def cSec0 (T : TriConfig F) (j r : Fin 3) : ℤ :=
  if hrj : r = j then 0
  else -E F (T.secRay j) (F.edgeStep (T.wCone j) (T.wYIdx j r hrj))

@[simp] lemma cSec0_self (T : TriConfig F) (j : Fin 3) : T.cSec0 j j = 0 := by simp [cSec0]

/-- Combined secondary coefficient `η_r = q * β_r + c_r` (`= q * β_r - 1_{r ∈ I} + h_r`). -/
def ηSec (T : TriConfig F) (j r : Fin 3) : ℤ :=
  T.qSec j * T.β j r + T.cSec0 j r

@[simp] lemma ηSec_self (T : TriConfig F) (j : Fin 3) : T.ηSec j j = 0 := by simp [ηSec]

/-- Exact expansion of `secRay j` at `wCone j` (integer coordinates). -/
lemma D_secRay_eq (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (p : Fin 4 → ℤ) :
    D L (T.secRay j) p = L.edgeLength (T.wCone j) (T.wTIdx j) - D L T.tRay p +
      T.qSec j * D L (T.primRay j) p + ∑ r : Fin 3, T.cSec0 j r * D L (T.yRay r) p := by
  obtain ⟨i, k, hij, hkj, hik, _⟩ := fin3_other_two j
  unfold secRay
  rw [D_oppRay_eq L (T.wCone j) (T.wTIdx j) p, T.coneRays_wTIdx j]
  have herase : Finset.univ.erase (T.wTIdx j) =
      {T.wXIdx j, T.wYIdx j i hij, T.wYIdx j k hkj} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hne
      let π := equivOfFour (T.wTIdx j) (T.wXIdx j) (T.wYIdx j i hij) (T.wYIdx j k hkj)
        (T.wXIdx_ne_wTIdx j).symm (T.wTIdx_ne_wYIdx hij) (T.wTIdx_ne_wYIdx hkj)
        (T.wXIdx_ne_wYIdx hij) (T.wXIdx_ne_wYIdx hkj) (T.wYIdx_ne_wYIdx hij hkj hik)
      obtain ⟨idx, rfl⟩ := π.surjective m
      fin_cases idx
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact T.wXIdx_ne_wTIdx j
      · exact (T.wTIdx_ne_wYIdx hij).symm
      · exact (T.wTIdx_ne_wYIdx hkj).symm
  rw [herase, Finset.sum_insert (by simp [T.wXIdx_ne_wYIdx hij, T.wXIdx_ne_wYIdx hkj]),
    Finset.sum_insert (by simp [T.wYIdx_ne_wYIdx hij hkj hik]), Finset.sum_singleton,
    T.coneRays_wXIdx j, T.coneRays_wYIdx j i hij, T.coneRays_wYIdx j k hkj,
    fin3_sum_three hij hkj hik]
  simp only [cSec0, ↓reduceDIte, hij, hkj, zero_mul, zero_add]
  dsimp only [qSec, secRay]; ring

/-- Exact expansion of `secRay j` at `wCone j` (real coordinates). -/
lemma DR_secRay_eq (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) (pt : Fin 4 → ℝ) :
    DR L (T.secRay j) pt = (L.edgeLength (T.wCone j) (T.wTIdx j) : ℝ) - DR L T.tRay pt +
      (T.qSec j : ℝ) * DR L (T.primRay j) pt +
      ∑ r : Fin 3, (T.cSec0 j r : ℝ) * DR L (T.yRay r) pt := by
  obtain ⟨i, k, hij, hkj, hik, _⟩ := fin3_other_two j
  unfold secRay
  rw [DR_oppRay_eq L (T.wCone j) (T.wTIdx j) pt, T.coneRays_wTIdx j]
  have herase : Finset.univ.erase (T.wTIdx j) =
      {T.wXIdx j, T.wYIdx j i hij, T.wYIdx j k hkj} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hne
      let π := equivOfFour (T.wTIdx j) (T.wXIdx j) (T.wYIdx j i hij) (T.wYIdx j k hkj)
        (T.wXIdx_ne_wTIdx j).symm (T.wTIdx_ne_wYIdx hij) (T.wTIdx_ne_wYIdx hkj)
        (T.wXIdx_ne_wYIdx hij) (T.wXIdx_ne_wYIdx hkj) (T.wYIdx_ne_wYIdx hij hkj hik)
      obtain ⟨idx, rfl⟩ := π.surjective m
      fin_cases idx
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact T.wXIdx_ne_wTIdx j
      · exact (T.wTIdx_ne_wYIdx hij).symm
      · exact (T.wTIdx_ne_wYIdx hkj).symm
  rw [herase, Finset.sum_insert (by simp [T.wXIdx_ne_wYIdx hij, T.wXIdx_ne_wYIdx hkj]),
    Finset.sum_insert (by simp [T.wYIdx_ne_wYIdx hij hkj hik]), Finset.sum_singleton,
    T.coneRays_wXIdx j, T.coneRays_wYIdx j i hij, T.coneRays_wYIdx j k hkj,
    fin3_sum_three hij hkj hik]
  simp only [cSec0, ↓reduceDIte, hij, hkj, Int.cast_zero, zero_mul, zero_add]
  dsimp only [qSec, secRay]; push_cast; ring

/-- First `t`-lift of `w = L.vertex (wCone j)`: `wLift L j = L.vertex (wCone j) + e_{w, t}`. -/
def wLift (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : Fin 4 → ℤ :=
  L.vertex (T.wCone j) + F.edgeStep (T.wCone j) (T.wTIdx j)

/-- Far endpoint cone of the `y_r`-releasing edge at `wCone j`. -/
def wYAdj (T : TriConfig F) (j r : Fin 3) (hrj : r ≠ j) : F.ConeIdx :=
  F.adj (T.wCone j) (T.wYIdx j r hrj)

/-- Slot of `tRay` inside `wYAdj j r hrj`. -/
def wYAdjTIdx (T : TriConfig F) (j r : Fin 3) (hrj : r ≠ j) : Fin 4 :=
  Classical.choose (F.adj_shares (T.wCone j) (T.wYIdx j r hrj) (T.wTIdx j) (T.wTIdx_ne_wYIdx hrj))

@[simp] lemma coneRays_wYAdjTIdx (T : TriConfig F) (j r : Fin 3) (hrj : r ≠ j) :
    F.coneRays (T.wYAdj j r hrj) (T.wYAdjTIdx j r hrj) = T.tRay :=
  (Classical.choose_spec
    (F.adj_shares (T.wCone j) (T.wYIdx j r hrj) (T.wTIdx j) (T.wTIdx_ne_wYIdx hrj))).trans
    (T.coneRays_wTIdx j)

/-- First `t`-lift of the far endpoint of the `y_r`-releasing edge at `wCone j`. -/
def wYLift (T : TriConfig F) (L : SmoothPolytopeD F) (j r : Fin 3) (hrj : r ≠ j) : Fin 4 → ℤ :=
  L.vertex (T.wYAdj j r hrj) + F.edgeStep (T.wYAdj j r hrj) (T.wYAdjTIdx j r hrj)

/-- **Collapse predicate (Section 9.2):** the `y_r`-releasing edge from `w = (A_j, 0)` lifts to a
    single point at `t = 1` on `L`. -/
def CollapsesAt (T : TriConfig F) (L : SmoothPolytopeD F) (j r : Fin 3) (hrj : r ≠ j) : Prop :=
  T.wYLift L j r hrj = T.wLift L j

/-- Some receiver `r ≠ j` collapses at `j` on `L`. -/
def HasCollapseAt (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  ∃ (r : Fin 3) (hrj : r ≠ j), T.CollapsesAt L j r hrj

/-! #### Pure `t = 1` interval and primary facet sign/nonvanishing lemmas (Section 9.2) -/

lemma pure_end1_ge_one (T : TriConfig F) (L : SmoothPolytopeD F) {j : Fin 3}
    (h11 : InP L (T.purePt L j 1 1)) : 1 ≤ T.xLen L j + T.p j := by
  have hnn := h11 (T.primRay j)
  rw [T.D_primRay_eq, T.D_xRay_purePt, T.D_tRay_purePt] at hnn
  have hsum0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L j 1 1) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      by_cases hrj : r = j
      · subst hrj; simp
      · rw [T.D_yRay_purePt_ne L hrj, mul_zero]
  rw [hsum0] at hnn; omega

lemma wLift_eq_purePt (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) :
    T.wLift L j = T.purePt L j (T.xLen L j + T.p j) 1 ∧ InP L (T.wLift L j) := by
  have hin : InP L (T.wLift L j) := inP_iff.mpr (L.first_step_mem (T.wCone j) (T.wTIdx j))
  have hsl : ∀ m : Fin 4, D L (F.coneRays (T.wCone j) m) (T.wLift L j) = if m = T.wTIdx j then 1 else 0 := by
    intro m; unfold wLift; rw [D_add, D_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
  have ht : D L T.tRay (T.wLift L j) = 1 := by rw [← T.coneRays_wTIdx j, hsl (T.wTIdx j)]; simp
  have hX : D L (T.primRay j) (T.wLift L j) = 0 := by
    rw [← T.coneRays_wXIdx j, hsl (T.wXIdx j)]; simp [T.wXIdx_ne_wTIdx j]
  have hy : ∀ r : Fin 3, r ≠ j → D L (T.yRay r) (T.wLift L j) = 0 := by
    intro r hrj; rw [← T.coneRays_wYIdx j r hrj, hsl (T.wYIdx j r hrj)]
    simp [(T.wTIdx_ne_wYIdx hrj).symm]
  have hx : D L T.xRay (T.wLift L j) = T.xLen L j + T.p j := by
    have h := T.D_primRay_eq L j (T.wLift L j)
    rw [hX, ht] at h
    have hsum0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.wLift L j) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [hy r hrj, mul_zero]
    rw [hsum0] at h; omega
  refine ⟨T.eq_of_D_tri_eq L j ?_ ?_ ?_, hin⟩
  · rw [hx, T.D_xRay_purePt]
  · rw [ht, T.D_tRay_purePt]
  · intro r hrj; rw [hy r hrj, T.D_yRay_purePt_ne L hrj]

/-- At an ordinary label `j`, the entire segment `[0, xLen L j + p j] × {1}` lies in `D_j(L)`. -/
lemma pure_interval_t1 (T : TriConfig F) (L : SmoothPolytopeD F) {j : Fin 3}
    (h11 : InP L (T.purePt L j 1 1)) {x : ℝ} (hx0 : 0 ≤ x)
    (hxle : x ≤ (T.xLen L j : ℝ) + (T.p j : ℝ)) :
    T.purePtR L j x 1 ∈ L.toSet := by
  have h01 : T.purePtR L j 0 1 ∈ L.toSet :=
    T.purePtR_mem_tAxis L j zero_le_one (by exact_mod_cast T.tLen_pos L j)
  have htop : T.purePtR L j ((T.xLen L j : ℝ) + (T.p j : ℝ)) 1 ∈ L.toSet := by
    obtain ⟨heq, hin⟩ := T.wLift_eq_purePt L j
    rw [heq, inP_iff, T.toReal_purePt] at hin
    simpa using hin
  have hE1 : (1 : ℝ) ≤ (T.xLen L j : ℝ) + (T.p j : ℝ) := by
    exact_mod_cast T.pure_end1_ge_one L h11
  set E_max : ℝ := (T.xLen L j : ℝ) + (T.p j : ℝ)
  have hEpos : 0 < E_max := by linarith
  let lam : ℝ := x / E_max
  have hlam0 : 0 ≤ lam := div_nonneg hx0 (le_of_lt hEpos)
  have hlam1 : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one hEpos).mpr hxle
    linarith
  have hcomb := L.convex_toSet h01 htop hlam1 hlam0 (by ring)
  have heq : (1 - lam) • T.purePtR L j 0 1 + lam • T.purePtR L j E_max 1 = T.purePtR L j x 1 := by
    refine T.eq_of_DR_tri_eq L j ?_ ?_ ?_
    · rw [DR_convex_comb L _ (by ring), T.DR_xRay_purePtR, T.DR_xRay_purePtR, T.DR_xRay_purePtR]
      dsimp only [lam]; field_simp [ne_of_gt hEpos]; ring
    · rw [DR_convex_comb L _ (by ring), T.DR_tRay_purePtR, T.DR_tRay_purePtR, T.DR_tRay_purePtR]; ring
    · intro r hrj; rw [DR_convex_comb L _ (by ring), T.DR_yRay_purePtR_ne L hrj,
        T.DR_yRay_purePtR_ne L hrj, T.DR_yRay_purePtR_ne L hrj]; ring
  rwa [← heq]

/-- **Section 9.2:** at any stop (level 0 or level 1) of an ordinary label `j` (`b ≥ 1`, `c ≥ 0`,
    all labels ordinary if `c = 0`), every primary coefficient `β j i` is nonnegative. -/
lemma primary_beta_nonneg (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hzero : T.c = 0 → ∀ r : Fin 3, T.IsOrdinary P Q r)
    {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q)
    {j : Fin 3} (hord : T.IsOrdinary P Q j) (hstop : T.IsStop L j) :
    ∀ i : Fin 3, 0 ≤ T.β j i := by
  intro i
  by_cases hij : i = j
  · subst hij; simp
  · rcases hstop with h0 | h1
    · -- Level-0 stop (`xLen L j = 1`): test `purePtR L i 1 0`.
      have hmem : T.purePtR L i 1 0 ∈ L.toSet :=
        T.purePtR_mem_xAxis L i zero_le_one (by exact_mod_cast T.xLen_pos L i)
      have hnn := mem_toSet_iff_DR.mp hmem (T.primRay j)
      rw [T.DR_primRay_eq, h0, T.DR_xRay_purePtR, T.DR_tRay_purePtR,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), T.DR_yRay_purePtR_self] at hnn
      have hrest : ∑ r ∈ Finset.univ.erase i, (T.β j r : ℝ) * DR L (T.yRay r) (T.purePtR L i 1 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          rw [T.DR_yRay_purePtR_ne L (Finset.mem_erase.mp hr).1, mul_zero]
      rw [hrest] at hnn
      have hab : (0 : ℝ) < (T.a L : ℝ) + (T.b : ℝ) * 1 + (T.c : ℝ) * 0 := by
        have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
        have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
        linarith
      have hβr : (0 : ℝ) ≤ (T.β j i : ℝ) := by push_cast at hnn; nlinarith
      exact_mod_cast hβr
    · -- Level-1 stop (`xLen L j + p j = 1`): test pure `i` at `(1, 1)` or shared transfer `i → j`.
      by_cases hi_ord : T.IsOrdinary P Q i
      · have hmem : T.purePtR L i 1 1 ∈ L.toSet := by
          have hin : InP L (T.purePt L i 1 1) := by rcases hL with rfl | rfl; exact hi_ord.1; exact hi_ord.2
          rw [inP_iff, T.toReal_purePt] at hin; simpa using hin
        have hnn := mem_toSet_iff_DR.mp hmem (T.primRay j)
        rw [T.DR_primRay_eq, T.DR_xRay_purePtR, T.DR_tRay_purePtR,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i), T.DR_yRay_purePtR_self] at hnn
        have hrest : ∑ r ∈ Finset.univ.erase i, (T.β j r : ℝ) * DR L (T.yRay r) (T.purePtR L i 1 1) = 0 :=
          Finset.sum_eq_zero fun r hr => by
            rw [T.DR_yRay_purePtR_ne L (Finset.mem_erase.mp hr).1, mul_zero]
        rw [hrest] at hnn
        have h1r : (T.xLen L j : ℝ) + (T.p j : ℝ) = 1 := by exact_mod_cast h1
        have habc : (0 : ℝ) < (T.a L : ℝ) + (T.b : ℝ) * 1 + (T.c : ℝ) * 1 := by
          have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
          have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
          have hc' : (0 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
          linarith
        have hβr : (0 : ℝ) ≤ (T.β j i : ℝ) := by nlinarith
        exact_mod_cast hβr
      · have hc1 : 1 ≤ T.c := by
          by_contra hlt
          exact hi_ord (hzero (by omega) i)
        obtain ⟨k, hkj, hki, _⟩ := fin3_third hij
        obtain ⟨pt, hptL, hptx, hptt, hptj, hptk⟩ :=
          T.shared_transfer_le_two (by omega) hc L hi_ord hord zero_le_one zero_le_one (by norm_num)
        have hptk0 : DR L (T.yRay k) pt = 0 := hptk k hki hkj
        have hpti_pos : (0 : ℝ) < DR L (T.yRay i) pt := by
          have hm := T.mass_sum_real L pt
          rw [fin3_sum_three hij hkj hki.symm, hptx, hptt, hptk0] at hm
          have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
          have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
          have hc' : (1 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc1
          linarith
        have hnn := mem_toSet_iff_DR.mp hptL (T.primRay j)
        rw [T.DR_primRay_eq, hptx, hptt, fin3_sum_three hij hkj hki.symm, T.β_self, hptk0] at hnn
        rw [Int.cast_zero] at hnn
        have h1r : (T.xLen L j : ℝ) + (T.p j : ℝ) = 1 := by exact_mod_cast h1
        have hβr : (0 : ℝ) ≤ (T.β j i : ℝ) := by nlinarith
        exact_mod_cast hβr

/-- **Section 9.2:** at any stop of `j` on `L`, both `β j i` cannot vanish (assuming
    `MaxXAtT0GeTwo L`, `¬ TwoPlanes4D L tRay`, `¬ SumTwoNarrow L`). -/
lemma primary_beta_not_both_zero (T : TriConfig F) (L : SmoothPolytopeD F)
    (hmax2 : T.MaxXAtT0GeTwo L) (hno2t : ¬ TwoPlanes4D L T.tRay) (hN : ¬ SumTwoNarrow L)
    {j : Fin 3} (hstop : T.IsStop L j) :
    ∃ i : Fin 3, i ≠ j ∧ T.β j i ≠ 0 := by
  by_contra hall; push Not at hall
  have hβ0 : ∀ r : Fin 3, T.β j r = 0 := fun r => by
    by_cases hrj : r = j
    · subst hrj; simp
    · exact hall r hrj
  have hprim_eq : ∀ p : Fin 4 → ℤ,
      D L (T.primRay j) p = T.xLen L j - D L T.xRay p + T.p j * D L T.tRay p := fun p => by
    rw [T.D_primRay_eq]; simp [hβ0]
  have hnotA1 : T.xLen L j ≠ 1 := by
    intro h1
    obtain ⟨σ, ht0, hx2⟩ := hmax2
    have hnn := InP.vert L σ (T.primRay j)
    rw [hprim_eq, h1, ht0] at hnn; omega
  rcases hstop with h0 | h1
  · exact hnotA1 h0
  · have hA_ge2 : 2 ≤ T.xLen L j := by have := T.xLen_pos L j; omega
    by_cases hA2 : T.xLen L j = 2
    · have hp_m1 : T.p j = -1 := by unfold IsStop1 at h1; omega
      apply hN
      have hpr_ne_x : T.primRay j ≠ T.xRay := fun e => by
        have h := hprim_eq (L.vertex (T.baseCone j))
        rw [e, ← T.coneRays_xIdx j, D_tight, ← T.coneRays_tIdx j, D_tight, hA2] at h; omega
      have hpr_ne_t : T.primRay j ≠ T.tRay := fun e => by
        have h := hprim_eq (L.vertex (T.baseCone j))
        rw [e, ← T.coneRays_xIdx j, D_tight, ← T.coneRays_tIdx j, D_tight, hA2] at h; omega
      exact sumTwoNarrow_of_three hpr_ne_x hpr_ne_t T.xRay_ne_tRay fun p => by
        have h := hprim_eq p; rw [hA2, hp_m1] at h; omega
    · have hA_ge3 : 3 ≤ T.xLen L j := by omega
      obtain ⟨σ, hσt⟩ := reaches_two_of_not_twoPlanes hno2t
      have hnn := InP.vert L σ (T.primRay j)
      rw [hprim_eq] at hnn
      have hσx := InP.vert L σ T.xRay
      unfold IsStop1 at h1; nlinarith

/-- **Section 9.2:** at a level-0 stop (`xLen L j = 1`), any positive receiver `β j i ≥ 1`
    supplies a real transfer at `(2, 0)` of cost `1 / β j i ≤ 1`. -/
lemma transfer_20_of_beta_pos (T : TriConfig F) (L : SmoothPolytopeD F)
    {j i : Fin 3} (hij : i ≠ j) (h0 : T.IsStop0 L j) (hβ : 1 ≤ T.β j i) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 0 ∧
      DR L (T.yRay i) pt ≤ 1 ∧ ∀ k : Fin 3, k ≠ j → k ≠ i → DR L (T.yRay k) pt = 0 := by
  have hβr : (1 : ℝ) ≤ (T.β j i : ℝ) := by exact_mod_cast hβ
  have hβ_pos : (0 : ℝ) < (T.β j i : ℝ) := by linarith
  let lam : ℝ := 1 / (T.β j i : ℝ)
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hβ_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hβ_pos).mpr hβr
  have hlen1 : (1 : ℝ) ≤ (L.edgeLength (T.wCone j) (T.wYIdx j i hij) : ℝ) := by
    exact_mod_cast L.edgeLength_pos (T.wCone j) (T.wYIdx j i hij)
  let pt : Fin 4 → ℝ := toReal (L.vertex (T.wCone j)) + lam • toReal (F.edgeStep (T.wCone j) (T.wYIdx j i hij))
  have hptL : pt ∈ L.toSet := edge_point_mem L (T.wCone j) (T.wYIdx j i hij) hlam0 (hlam1.trans hlen1)
  have hsl : ∀ m : Fin 4, DR L (F.coneRays (T.wCone j) m) pt = if m = T.wYIdx j i hij then lam else 0 := by
    intro m; dsimp only [pt]; rw [DR_add_smul_int, DR_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
  have hpt_t : DR L T.tRay pt = 0 := by
    rw [← T.coneRays_wTIdx j, hsl (T.wTIdx j)]; simp [T.wTIdx_ne_wYIdx hij]
  have hpt_X : DR L (T.primRay j) pt = 0 := by
    rw [← T.coneRays_wXIdx j, hsl (T.wXIdx j)]; simp [T.wXIdx_ne_wYIdx hij]
  have hpt_i : DR L (T.yRay i) pt = lam := by rw [← T.coneRays_wYIdx j i hij, hsl]; simp
  have hpt_k : ∀ k : Fin 3, k ≠ j → k ≠ i → DR L (T.yRay k) pt = 0 := by
    intro k hkj hki; rw [← T.coneRays_wYIdx j k hkj, hsl]
    simp [T.wYIdx_ne_wYIdx hkj hij hki]
  have hpt_x : DR L T.xRay pt = 2 := by
    have h := T.DR_primRay_eq L j pt
    rw [hpt_X, h0, hpt_t] at h
    have hsum : ∑ r : Fin 3, (T.β j r : ℝ) * DR L (T.yRay r) pt = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hpt_i]
      have hrest : ∑ r ∈ Finset.univ.erase i, (T.β j r : ℝ) * DR L (T.yRay r) pt = 0 :=
        Finset.sum_eq_zero fun r hr => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [hpt_k r hrj (Finset.mem_erase.mp hr).1, mul_zero]
      rw [hrest, add_zero]; dsimp only [lam]; exact mul_one_div_cancel (ne_of_gt hβ_pos)
    rw [hsum] at h; push_cast at h; linarith
  exact ⟨pt, hptL, hpt_x, hpt_t, hpt_i.le.trans hlam1, hpt_k⟩

/-! #### Collapse characterization, noncollapsed lift, and collapse geometry (Sections 9.2–9.3) -/

/-- Basic slacks of `wYLift L j r hrj`. -/
lemma wYLift_slacks (T : TriConfig F) (L : SmoothPolytopeD F) {j r : Fin 3} (hrj : r ≠ j) :
    InP L (T.wYLift L j r hrj) ∧
    D L T.tRay (T.wYLift L j r hrj) = 1 ∧
    D L (T.primRay j) (T.wYLift L j r hrj) = 0 ∧
    (∀ k : Fin 3, k ≠ j → k ≠ r → D L (T.yRay k) (T.wYLift L j r hrj) = 0) ∧
    D L (oppRay F (T.wCone j) (T.wYIdx j r hrj)) (T.wYLift L j r hrj) = 0 := by
  let τ := T.wYAdj j r hrj
  let m_t := T.wYAdjTIdx j r hrj
  have hin : InP L (T.wYLift L j r hrj) := inP_iff.mpr (L.first_step_mem τ m_t)
  have hsl : ∀ m : Fin 4, D L (F.coneRays τ m) (T.wYLift L j r hrj) = if m = m_t then 1 else 0 := by
    intro m; unfold wYLift; rw [D_add, D_tight]; dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
  have ht : D L T.tRay (T.wYLift L j r hrj) = 1 := by
    rw [← T.coneRays_wYAdjTIdx j r hrj, hsl m_t]; simp
  have hX : D L (T.primRay j) (T.wYLift L j r hrj) = 0 := by
    obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wYIdx j r hrj) (T.wXIdx j) (T.wXIdx_ne_wYIdx hrj)
    rw [T.coneRays_wXIdx j] at hm
    have h1 : D L (F.coneRays τ m) (T.wYLift L j r hrj) = if m = m_t then 1 else 0 := hsl m
    rw [show F.coneRays τ m = T.primRay j from hm] at h1
    have hne : m ≠ m_t := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j)
        (by
          rw [T.coneRays_tIdx j, ← T.coneRays_wYAdjTIdx j r hrj]
          change F.coneRays τ m_t = T.primRay j
          rw [← e]; exact hm)
    simpa [hne] using h1
  have hk : ∀ k : Fin 3, k ≠ j → k ≠ r → D L (T.yRay k) (T.wYLift L j r hrj) = 0 := by
    intro k hkj hkr
    obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wYIdx j r hrj) (T.wYIdx j k hkj)
      (T.wYIdx_ne_wYIdx hkj hrj hkr)
    rw [T.coneRays_wYIdx j k hkj] at hm
    have h1 : D L (F.coneRays τ m) (T.wYLift L j r hrj) = if m = m_t then 1 else 0 := hsl m
    rw [show F.coneRays τ m = T.yRay k from hm] at h1
    have hne : m ≠ m_t := fun e => T.yRay_ne_tRay k (hm.symm.trans (e ▸ T.coneRays_wYAdjTIdx j r hrj))
    simpa [hne] using h1
  have hopp : D L (oppRay F (T.wCone j) (T.wYIdx j r hrj)) (T.wYLift L j r hrj) = 0 := by
    change D L (F.coneRays τ (oppIdx F (T.wCone j) (T.wYIdx j r hrj))) (T.wYLift L j r hrj) = 0
    rw [hsl]
    have hne : oppIdx F (T.wCone j) (T.wYIdx j r hrj) ≠ m_t := fun e =>
      oppRay_ne_coneRays F (T.wCone j) (T.wYIdx j r hrj) (T.wTIdx j)
        (by
          rw [T.coneRays_wTIdx j, ← T.coneRays_wYAdjTIdx j r hrj]
          change F.coneRays τ m_t = F.coneRays τ (oppIdx F (T.wCone j) (T.wYIdx j r hrj))
          rw [e])
    simp [hne]
  exact ⟨hin, ht, hX, hk, hopp⟩

/-- Collapse at `r` holds iff `y_r(wYLift) = 0`. -/
lemma collapsesAt_iff_y_zero (T : TriConfig F) (L : SmoothPolytopeD F) {j r : Fin 3} (hrj : r ≠ j) :
    T.CollapsesAt L j r hrj ↔ D L (T.yRay r) (T.wYLift L j r hrj) = 0 := by
  constructor
  · intro h
    rw [h, (T.wLift_eq_purePt L j).1, T.D_yRay_purePt_ne L hrj]
  · intro hy0
    obtain ⟨_, ht, hX, hk, _⟩ := T.wYLift_slacks L hrj
    obtain ⟨heq_w, _⟩ := T.wLift_eq_purePt L j
    have hwt : D L T.tRay (T.wLift L j) = 1 := by rw [heq_w, T.D_tRay_purePt]
    have hwX : D L (T.primRay j) (T.wLift L j) = 0 := by
      unfold wLift; rw [← T.coneRays_wXIdx j, D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; simp [T.wXIdx_ne_wTIdx j]
    have hwr : D L (T.yRay r) (T.wLift L j) = 0 := by rw [heq_w, T.D_yRay_purePt_ne L hrj]
    have hwk : ∀ k : Fin 3, k ≠ j → k ≠ r → D L (T.yRay k) (T.wLift L j) = 0 := fun k hkj _ => by
      rw [heq_w, T.D_yRay_purePt_ne L hkj]
    obtain ⟨k, hkj, hkr, _⟩ := fin3_third hrj
    unfold CollapsesAt
    rw [← chartPt_coords L (T.wCone j) (T.wYLift L j r hrj),
        ← chartPt_coords L (T.wCone j) (T.wLift L j)]
    congr 1; funext m
    let π := equivOfFour (T.wXIdx j) (T.wTIdx j) (T.wYIdx j r hrj) (T.wYIdx j k hkj)
      (T.wXIdx_ne_wTIdx j) (T.wXIdx_ne_wYIdx hrj) (T.wXIdx_ne_wYIdx hkj)
      (T.wTIdx_ne_wYIdx hrj) (T.wTIdx_ne_wYIdx hkj) (T.wYIdx_ne_wYIdx hrj hkj hkr.symm)
    obtain ⟨idx, rfl⟩ := π.surjective m
    fin_cases idx
    · change D L (F.coneRays (T.wCone j) (T.wXIdx j)) _ = D L (F.coneRays (T.wCone j) (T.wXIdx j)) _
      rw [T.coneRays_wXIdx, hX, hwX]
    · change D L (F.coneRays (T.wCone j) (T.wTIdx j)) _ = D L (F.coneRays (T.wCone j) (T.wTIdx j)) _
      rw [T.coneRays_wTIdx, ht, hwt]
    · change D L (F.coneRays (T.wCone j) (T.wYIdx j r hrj)) _ =
        D L (F.coneRays (T.wCone j) (T.wYIdx j r hrj)) _
      rw [T.coneRays_wYIdx, hy0, hwr]
    · change D L (F.coneRays (T.wCone j) (T.wYIdx j k hkj)) _ =
        D L (F.coneRays (T.wCone j) (T.wYIdx j k hkj)) _
      rw [T.coneRays_wYIdx, hk k hkj hkr, hwk k hkj hkr]

/-- **Section 9.2 (Noncollapsed level-1 transfer):** at a level-1 stop (`xLen L j + p j = 1`),
    any noncollapsed positive receiver `r ≠ j` (`1 ≤ β j r`) gives a real transfer at `(2, 1)`
    of cost `1 / β j r ≤ 1`. -/
lemma transfer_21_of_noncollapsed (T : TriConfig F) (L : SmoothPolytopeD F)
    {j r : Fin 3} (hrj : r ≠ j) (h1 : T.IsStop1 L j) (hβ : 1 ≤ T.β j r)
    (hnc : ¬ T.CollapsesAt L j r hrj) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
      DR L (T.yRay r) pt ≤ 1 ∧ ∀ k : Fin 3, k ≠ j → k ≠ r → DR L (T.yRay k) pt = 0 := by
  obtain ⟨hpin, ht, hX, hk, _⟩ := T.wYLift_slacks L hrj
  have hM_pos : 1 ≤ D L (T.yRay r) (T.wYLift L j r hrj) := by
    have hnn := hpin (T.yRay r)
    have hne : D L (T.yRay r) (T.wYLift L j r hrj) ≠ 0 := mt (T.collapsesAt_iff_y_zero L hrj).mpr hnc
    omega
  set M : ℤ := D L (T.yRay r) (T.wYLift L j r hrj)
  have hx_p : D L T.xRay (T.wYLift L j r hrj) = 1 + T.β j r * M := by
    have h := T.D_primRay_eq L j (T.wYLift L j r hrj)
    rw [hX, ht] at h
    have hsum : ∑ u : Fin 3, T.β j u * D L (T.yRay u) (T.wYLift L j r hrj) = T.β j r * M := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hrest : ∑ u ∈ Finset.univ.erase r, T.β j u * D L (T.yRay u) (T.wYLift L j r hrj) = 0 :=
        Finset.sum_eq_zero fun u hu => by
          by_cases huj : u = j
          · subst huj; simp
          · rw [hk u huj (Finset.mem_erase.mp hu).1, mul_zero]
      linarith
    rw [hsum] at h; unfold IsStop1 at h1; omega
  have hβM : (1 : ℝ) ≤ (T.β j r : ℝ) * (M : ℝ) := by
    have : (1 : ℤ) ≤ T.β j r * M := by nlinarith
    exact_mod_cast this
  have hβM_pos : (0 : ℝ) < (T.β j r : ℝ) * (M : ℝ) := by linarith
  let lam : ℝ := 1 / ((T.β j r : ℝ) * (M : ℝ))
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hβM_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hβM_pos).mpr hβM
  obtain ⟨hw_eq, hw_in⟩ := T.wLift_eq_purePt L j
  let pt : Fin 4 → ℝ := (1 - lam) • toReal (T.wLift L j) + lam • toReal (T.wYLift L j r hrj)
  refine ⟨pt, L.convex_toSet (inP_iff.mp hw_in) (inP_iff.mp hpin) (by linarith) hlam0 (by ring),
    ?_, ?_, ?_, ?_⟩
  · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), DR_toReal, DR_toReal,
      hw_eq, T.D_xRay_purePt, h1, hx_p]
    dsimp only [lam]; push_cast; field_simp [ne_of_gt hβM_pos]; ring
  · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), DR_toReal, DR_toReal,
      hw_eq, T.D_tRay_purePt, ht]; norm_num
  · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), DR_toReal, DR_toReal,
      hw_eq, T.D_yRay_purePt_ne L hrj]
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hM_ne : (M : ℝ) ≠ 0 := by linarith
    have hβ_ge1 : (1 : ℝ) ≤ (T.β j r : ℝ) := by exact_mod_cast hβ
    have hval : (1 - lam) * 0 + lam * (M : ℝ) = 1 / (T.β j r : ℝ) := by
      dsimp only [lam]; field_simp [hM_ne, (by linarith : (T.β j r : ℝ) ≠ 0)]; ring
    have hle1 : 1 / (T.β j r : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβ_ge1
    change (1 - lam) * ((0 : ℤ) : ℝ) + lam * (M : ℝ) ≤ 1
    rw [Int.cast_zero]; linarith
  · intro k hkj hkr
    dsimp only [pt]; rw [DR_convex_comb L _ (by ring), DR_toReal, DR_toReal,
      hw_eq, T.D_yRay_purePt_ne L hkj, hk k hkj hkr]; norm_num

/-- **Exact fan + edge-length characterization of collapse:**
    `CollapsesAt L j r hrj` iff `L.edgeLength (wCone j) (wTIdx j) = 1` AND
    `oppRay F (wCone j) (wYIdx j r hrj) = secRay j`. -/
theorem collapsesAt_iff_fan (T : TriConfig F) (L : SmoothPolytopeD F) {j r : Fin 3} (hrj : r ≠ j) :
    T.CollapsesAt L j r hrj ↔
      L.edgeLength (T.wCone j) (T.wTIdx j) = 1 ∧
      oppRay F (T.wCone j) (T.wYIdx j r hrj) = T.secRay j := by
  let g_r := oppRay F (T.wCone j) (T.wYIdx j r hrj)
  constructor
  · intro hcol
    have hg_0 : D L g_r (T.wLift L j) = 0 := by
      rw [← hcol]; exact (T.wYLift_slacks L hrj).2.2.2.2
    have hg_w : D L g_r (L.vertex (T.wCone j)) = L.edgeLength (T.wCone j) (T.wYIdx j r hrj) :=
      D_oppRay_eq_edgeLength L (T.wCone j) (T.wYIdx j r hrj)
    have hE_gt : E F g_r (F.edgeStep (T.wCone j) (T.wTIdx j)) =
        L.edgeLength (T.wCone j) (T.wYIdx j r hrj) := by
      unfold wLift at hg_0; rw [D_add, hg_w] at hg_0; omega
    have hg_r : D L g_r (L.vertex (T.rCone j)) =
        L.edgeLength (T.wCone j) (T.wYIdx j r hrj) * (1 - L.edgeLength (T.wCone j) (T.wTIdx j)) := by
      unfold rCone; rw [L.vertex_adj_eq, D_add, hg_w, E_smul, hE_gt]; ring
    have hnn := InP.vert L (T.rCone j) g_r
    rw [hg_r] at hnn
    have hly := L.edgeLength_pos (T.wCone j) (T.wYIdx j r hrj)
    have hlt := L.edgeLength_pos (T.wCone j) (T.wTIdx j)
    have hlt1 : L.edgeLength (T.wCone j) (T.wTIdx j) = 1 := by nlinarith
    have hg_r0 : D L g_r (L.vertex (T.rCone j)) = 0 := by rw [hg_r, hlt1]; ring
    have hray : g_r = T.secRay j := eq_oppRay_of_tight_adj (by omega) hg_r0
    exact ⟨hlt1, hray⟩
  · rintro ⟨hlt1, hray⟩
    rw [T.collapsesAt_iff_y_zero L hrj]
    have hsec0 : D L (T.secRay j) (T.wYLift L j r hrj) = 0 := by
      rw [← hray]; exact (T.wYLift_slacks L hrj).2.2.2.2
    have hc_m1 : T.cSec0 j r = -1 := by
      simp only [cSec0, hrj, ↓reduceDIte, ← hray]
      rw [E_oppRay_edgeStep]
    obtain ⟨_, ht, hX, hk, _⟩ := T.wYLift_slacks L hrj
    rw [T.D_secRay_eq, hlt1, ht, hX, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hc_m1] at hsec0
    have hrest : ∑ u ∈ Finset.univ.erase r, T.cSec0 j u * D L (T.yRay u) (T.wYLift L j r hrj) = 0 :=
      Finset.sum_eq_zero fun u hu => by
        by_cases huj : u = j
        · subst huj; simp
        · rw [hk u huj (Finset.mem_erase.mp hu).1, mul_zero]
    rw [hrest] at hsec0; omega

/-- If `oppRay F (wCone j) (wYIdx j r hrj) = secRay j`, then on EVERY polytope `M` on `F`,
    the `y_r`-edge at `wCone j` has the same length as the `t`-edge at `wCone j`, and `cSec0 j r = -1`. -/
lemma collapse_ray_edgeLength_eq (T : TriConfig F) {j r : Fin 3} (hrj : r ≠ j)
    (hray : oppRay F (T.wCone j) (T.wYIdx j r hrj) = T.secRay j) :
    T.cSec0 j r = -1 ∧
    ∀ M : SmoothPolytopeD F, M.edgeLength (T.wCone j) (T.wYIdx j r hrj) =
      M.edgeLength (T.wCone j) (T.wTIdx j) := by
  refine ⟨by simp only [cSec0, hrj, ↓reduceDIte, ← hray, E_oppRay_edgeStep], fun M => ?_⟩
  rw [← D_oppRay_eq_edgeLength M (T.wCone j) (T.wYIdx j r hrj), hray]
  exact D_oppRay_eq_edgeLength M (T.wCone j) (T.wTIdx j)

/-- **Common-fan invariance of two-receiver collapse:** if `i` collapses at `j` on `L₁` and `k`
    collapses at `j` on `L₂`, then `k` ALSO collapses at `j` on `L₁` and `i` ALSO collapses at `j`
    on `L₂`. -/
lemma collapse_common_fan_both (T : TriConfig F) {L₁ L₂ : SmoothPolytopeD F}
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j)
    (h1 : T.CollapsesAt L₁ j i hij) (h2 : T.CollapsesAt L₂ j k hkj) :
    T.CollapsesAt L₁ j k hkj ∧ T.CollapsesAt L₂ j i hij := by
  rw [T.collapsesAt_iff_fan L₁ hij] at h1
  rw [T.collapsesAt_iff_fan L₂ hkj] at h2
  rw [T.collapsesAt_iff_fan L₁ hkj, T.collapsesAt_iff_fan L₂ hij]
  exact ⟨⟨h1.1, h2.2⟩, ⟨h2.1, h1.2⟩⟩

/-- **Section 9.3 — Full Collapse Geometry:**
    At a level-1 stop `IsStop1 L j` of an ordinary label `j` (`InP L (purePt L j 1 1)`,
    `0 ≤ b, 0 ≤ c`) where some receiver `r₀ ≠ j` collapses (`CollapsesAt L j r₀ hr₀`):
    1. `L.edgeLength (wCone j) (wTIdx j) = 1` and `L.vertex (rCone j) = purePt L j 1 1`,
    2. `2 ≤ tLen L j` (pure `t`-axis cannot have length 1!),
    3. `xLen L j = 1` and `p j = 0` (vertical primary edge),
    4. `1 ≤ qSec j`,
    5. For every `u ≠ j`: if `CollapsesAt L j u huj`, then `cSec0 j u = -1` (and `1 ≤ β j u` when `1 ≤ b, 0 ≤ β j u`);
       if `¬ CollapsesAt L j u huj`, then `0 ≤ cSec0 j u`,
    6. Consequently `0 ≤ ηSec j u` for all `u` (when `1 ≤ b` and `∀ u, 0 ≤ β j u`). -/
theorem collapse_geometry (T : TriConfig F) (L : SmoothPolytopeD F)
    (_hb : 0 ≤ T.b) (hc : 0 ≤ T.c) {j r₀ : Fin 3} (hr₀ : r₀ ≠ j)
    (h11 : InP L (T.purePt L j 1 1)) (hstop1 : T.IsStop1 L j) (hcol : T.CollapsesAt L j r₀ hr₀) :
    L.edgeLength (T.wCone j) (T.wTIdx j) = 1 ∧
    L.vertex (T.rCone j) = T.purePt L j 1 1 ∧
    2 ≤ T.tLen L j ∧
    T.xLen L j = 1 ∧
    T.p j = 0 ∧
    1 ≤ T.qSec j ∧
    (∀ u : Fin 3, ∀ huj : u ≠ j, T.CollapsesAt L j u huj → T.cSec0 j u = -1) ∧
    (∀ u : Fin 3, ∀ huj : u ≠ j, ¬ T.CollapsesAt L j u huj → 0 ≤ T.cSec0 j u) ∧
    (1 ≤ T.b → (∀ u : Fin 3, 0 ≤ T.β j u) →
      (∀ u : Fin 3, ∀ huj : u ≠ j, T.CollapsesAt L j u huj → 1 ≤ T.β j u) ∧
      (∀ u : Fin 3, 0 ≤ T.ηSec j u)) := by
  obtain ⟨hlt1, hray0⟩ := (T.collapsesAt_iff_fan L hr₀).mp hcol
  have hr_eq_wLift : L.vertex (T.rCone j) = T.wLift L j := by
    unfold rCone wLift; rw [L.vertex_adj_eq, hlt1, one_smul]
  have hr_eq_11 : L.vertex (T.rCone j) = T.purePt L j 1 1 := by
    rw [hr_eq_wLift, (T.wLift_eq_purePt L j).1, hstop1]
  have hc0 : T.cSec0 j r₀ = -1 := (T.collapse_ray_edgeLength_eq hr₀ hray0).1
  obtain ⟨k₀, hk₀j, hk₀r, _⟩ := fin3_third hr₀
  -- Step 1: Prove `2 ≤ T.tLen L j` (pure `t`-axis cannot have length `1`).
  have htLen2 : 2 ≤ T.tLen L j := by
    by_contra hlt
    have htLen1 : T.tLen L j = 1 := by have := T.tLen_pos L j; omega
    let σ_t := F.adj (T.baseCone j) (T.tIdx j)
    let T_top := oppRay F (T.baseCone j) (T.tIdx j)
    let p' : ℤ := -E F T_top (F.edgeStep (T.baseCone j) (T.xIdx j))
    have hTtop_pure : ∀ x t : ℤ, D L T_top (T.purePt L j x t) = 1 - t + p' * x := by
      intro x t
      dsimp only [T_top]
      rw [D_oppRay_eq L (T.baseCone j) (T.tIdx j), T.coneRays_tIdx j,
        show L.edgeLength (T.baseCone j) (T.tIdx j) = 1 from htLen1, T.D_tRay_purePt]
      have herase : Finset.univ.erase (T.tIdx j) =
          {T.xIdx j, T.yIdx j r₀ hr₀, T.yIdx j k₀ hk₀j} := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hne
          let π := equivOfFour (T.tIdx j) (T.xIdx j) (T.yIdx j r₀ hr₀) (T.yIdx j k₀ hk₀j)
            (T.xIdx_ne_tIdx j).symm (T.tIdx_ne_yIdx hr₀) (T.tIdx_ne_yIdx hk₀j)
            (T.xIdx_ne_yIdx hr₀) (T.xIdx_ne_yIdx hk₀j) (T.yIdx_ne_yIdx hr₀ hk₀j hk₀r.symm)
          obtain ⟨idx, rfl⟩ := π.surjective m
          fin_cases idx
          · exact False.elim (hne rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact T.xIdx_ne_tIdx j
          · exact (T.tIdx_ne_yIdx hr₀).symm
          · exact (T.tIdx_ne_yIdx hk₀j).symm
      rw [herase, Finset.sum_insert (by simp [T.xIdx_ne_yIdx hr₀, T.xIdx_ne_yIdx hk₀j]),
        Finset.sum_insert (by simp [T.yIdx_ne_yIdx hr₀ hk₀j hk₀r.symm]), Finset.sum_singleton,
        T.coneRays_xIdx j, T.coneRays_yIdx j r₀ hr₀, T.coneRays_yIdx j k₀ hk₀j,
        T.D_xRay_purePt, T.D_yRay_purePt_ne L hr₀, T.D_yRay_purePt_ne L hk₀j]
      dsimp only [p', T_top]; ring
    have hp'_nn : 0 ≤ p' := by
      have hnn := h11 T_top; rw [hTtop_pure] at hnn; omega
    obtain ⟨m_x, hm_x⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
    rw [T.coneRays_xIdx j] at hm_x
    let v_step : Fin 4 → ℤ := L.vertex σ_t + F.edgeStep σ_t m_x
    have hvstep_in : InP L v_step := inP_iff.mpr (L.first_step_mem σ_t m_x)
    have hvstep_sl : ∀ m : Fin 4, D L (F.coneRays σ_t m) v_step = if m = m_x then 1 else 0 := by
      intro m; dsimp only [v_step]; rw [D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hvstep_x : D L T.xRay v_step = 1 := by rw [← hm_x, hvstep_sl m_x]; simp
    have hvstep_y : ∀ u : Fin 3, u ≠ j → D L (T.yRay u) v_step = 0 := by
      intro u huj
      obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j u huj) (T.tIdx_ne_yIdx huj).symm
      rw [T.coneRays_yIdx j u huj] at hm; rw [← hm, hvstep_sl m]
      have hne : m ≠ m_x := fun e => T.yRay_ne_xRay u (hm.symm.trans (e ▸ hm_x))
      simp [hne]
    have hvstep_T : D L T_top v_step = 0 := by
      change D L (F.coneRays σ_t (oppIdx F (T.baseCone j) (T.tIdx j))) v_step = 0
      rw [hvstep_sl]
      have hne : oppIdx F (T.baseCone j) (T.tIdx j) ≠ m_x := fun e =>
        oppRay_ne_coneRays F (T.baseCone j) (T.tIdx j) (T.xIdx j)
          (by rw [T.coneRays_xIdx j, ← hm_x, ← e]; rfl)
      simp [hne]
    have hvstep_eq : v_step = T.purePt L j 1 (1 + p') := by
      have ht_val : D L T.tRay v_step = 1 + p' := by
        have h1 : v_step = T.purePt L j 1 (D L T.tRay v_step) :=
          T.eq_of_D_tri_eq L j (by rw [hvstep_x, T.D_xRay_purePt]) (by rw [T.D_tRay_purePt])
            (fun u huj => by rw [hvstep_y u huj, T.D_yRay_purePt_ne L huj])
        rw [h1, hTtop_pure] at hvstep_T; omega
      exact T.eq_of_D_tri_eq L j (by rw [hvstep_x, T.D_xRay_purePt])
        (by rw [ht_val, T.D_tRay_purePt])
        (fun u huj => by rw [hvstep_y u huj, T.D_yRay_purePt_ne L huj])
    -- `p' = 0`: if `p' ≥ 1`, then `r = (1, 1)` is a strict convex combination of `(1, 0)` and `(1, 1 + p')`.
    have hp'0 : p' = 0 := by
      by_contra hne
      have hp'1 : 1 ≤ p' := by omega
      have h10_mem : T.purePtR L j 1 0 ∈ L.toSet :=
        T.purePtR_mem_xAxis L j zero_le_one (by exact_mod_cast T.xLen_pos L j)
      have hden_pos : (0 : ℝ) < 1 + (p' : ℝ) := by
        have hpr : (1 : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hp'1
        linarith
      let a : ℝ := (p' : ℝ) / (1 + (p' : ℝ))
      let b' : ℝ := 1 / (1 + (p' : ℝ))
      have ha_pos : 0 < a := div_pos (by exact_mod_cast (by omega : (0 : ℤ) < p')) hden_pos
      have hb_pos : 0 < b' := div_pos zero_lt_one hden_pos
      have hab : a + b' = 1 := by dsimp only [a, b']; field_simp [ne_of_gt hden_pos]; ring
      have hcomb : a • T.purePtR L j 1 0 + b' • toReal v_step = toReal (L.vertex (T.rCone j)) := by
        rw [hr_eq_11, T.toReal_purePt, hvstep_eq, T.toReal_purePt]
        refine T.eq_of_DR_tri_eq L j ?_ ?_ ?_
        · rw [DR_convex_comb L _ hab, T.DR_xRay_purePtR, T.DR_xRay_purePtR, T.DR_xRay_purePtR]
          push_cast; linarith
        · rw [DR_convex_comb L _ hab, T.DR_tRay_purePtR, T.DR_tRay_purePtR, T.DR_tRay_purePtR]
          dsimp only [a, b']; push_cast; field_simp [ne_of_gt hden_pos]; ring
        · intro u huj; rw [DR_convex_comb L _ hab, T.DR_yRay_purePtR_ne L huj,
            T.DR_yRay_purePtR_ne L huj, T.DR_yRay_purePtR_ne L huj]; ring
      have heq := (eq_vertex_of_strict_convex_comb h10_mem (inP_iff.mp hvstep_in) ha_pos hb_pos hab hcomb).1
      have ht_eq := congrArg (DR L T.tRay) heq
      rw [hr_eq_11, T.toReal_purePt, T.DR_tRay_purePtR, T.DR_tRay_purePtR] at ht_eq
      norm_num at ht_eq
    -- Since `p' = 0`, `v_step = purePt L j 1 1 = L.vertex (rCone j)`, forcing `L.edgeLength σ_t m_x = 1`.
    have hvstep_r : v_step = L.vertex (T.rCone j) := by rw [hvstep_eq, hp'0, add_zero, hr_eq_11]
    have hlen_mx1 : L.edgeLength σ_t m_x = 1 := by
      by_contra hne
      have hge2 : 2 ≤ L.edgeLength σ_t m_x := by have := L.edgeLength_pos σ_t m_x; omega
      have hlen_r : (2 : ℝ) ≤ (L.edgeLength σ_t m_x : ℝ) := by exact_mod_cast hge2
      let b' : ℝ := 1 / (L.edgeLength σ_t m_x : ℝ)
      let a : ℝ := 1 - b'
      have hb_pos : 0 < b' := div_pos zero_lt_one (by linarith)
      have ha_pos : 0 < a := by
        have : b' ≤ 1 / 2 := by dsimp only [b']; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        dsimp only [a]; linarith
      have hcomb : a • toReal (L.vertex σ_t) + b' • toReal (L.vertex (F.adj σ_t m_x))
          = toReal (L.vertex (T.rCone j)) := by
        rw [L.vertex_adj_eq σ_t m_x, toReal_add, toReal_smul, ← hvstep_r]
        dsimp only [v_step]; rw [toReal_add]; ext idx
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b']
        field_simp [(by linarith : (L.edgeLength σ_t m_x : ℝ) ≠ 0)]; ring
      have heq := (eq_vertex_of_strict_convex_comb (L.vertex_mem σ_t) (L.vertex_mem (F.adj σ_t m_x))
        ha_pos hb_pos (by dsimp only [a]; ring) hcomb).1
      have hx_eq := congrArg (DR L T.xRay) heq
      rw [hr_eq_11, T.toReal_purePt, T.DR_xRay_purePtR, ← hm_x, DR_tight] at hx_eq
      norm_num at hx_eq
    have hv_adj_eq : L.vertex (F.adj σ_t m_x) = L.vertex (T.rCone j) := by
      rw [L.vertex_adj_eq, hlen_mx1, one_smul]; exact hvstep_r
    -- `T_top` is a ray of `F.adj σ_t m_x`, hence of `rCone j`, forcing `T_top = secRay j`!
    have hTtop_in_r : ∃ m : Fin 4, F.coneRays (T.rCone j) m = T_top := by
      rw [← same_coneRays_of_vertex_eq hv_adj_eq]
      have hne : oppIdx F (T.baseCone j) (T.tIdx j) ≠ m_x := fun e =>
        oppRay_ne_coneRays F (T.baseCone j) (T.tIdx j) (T.xIdx j)
          (by rw [T.coneRays_xIdx j, ← hm_x, ← e]; rfl)
      obtain ⟨m, hm⟩ := F.adj_shares σ_t m_x (oppIdx F (T.baseCone j) (T.tIdx j)) hne
      exact ⟨m, hm⟩
    have hTtop_eq_sec : T_top = T.secRay j := by
      obtain ⟨m, hm⟩ := hTtop_in_r
      rcases adj_coneRays_eq_opp_or_shared F (T.wCone j) (T.wTIdx j) m with rfl | ⟨l, hlne, hml⟩
      · exact hm.symm
      · exfalso
        have h0_w : D L T_top (L.vertex (T.wCone j)) = 0 := by
          rw [← hm]; change D L (F.coneRays (F.adj (T.wCone j) (T.wTIdx j)) m) _ = 0
          rw [hml, D_tight]
        have hw_pure : L.vertex (T.wCone j) = T.purePt L j (T.xLen L j) 0 := by
          refine T.eq_of_D_tri_eq L j ?_ ?_ ?_
          · rw [T.D_xRay_purePt]; unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx]
          · rw [T.D_tRay_purePt, ← T.coneRays_wTIdx j, D_tight]
          · intro u huj; rw [T.D_yRay_purePt_ne L huj, ← T.coneRays_wYIdx j u huj, D_tight]
        rw [hw_pure, hTtop_pure, hp'0] at h0_w; omega
    -- Hence `D L (secRay j) (L.vertex σ_t) = 0`, which forces `qSec j = 0`!
    have hq0 : T.qSec j = 0 := by
      have h0 : D L (T.secRay j) (L.vertex σ_t) = 0 := by
        rw [← hTtop_eq_sec]; exact D_tight L σ_t (oppIdx F (T.baseCone j) (T.tIdx j))
      have hσt_pure : L.vertex σ_t = T.purePt L j 0 1 := by
        refine T.eq_of_D_tri_eq L j ?_ ?_ ?_
        · rw [T.D_xRay_purePt, ← hm_x, D_tight]
        · rw [T.D_tRay_purePt]; dsimp only [σ_t]
          rw [← T.coneRays_tIdx j]; exact htLen1
        · intro u huj
          obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j u huj)
            (T.tIdx_ne_yIdx huj).symm
          rw [T.coneRays_yIdx j u huj] at hm
          rw [T.D_yRay_purePt_ne L huj, ← hm, D_tight]
      rw [T.D_secRay_eq, hlt1, hσt_pure, T.D_tRay_purePt, T.D_primRay_eq,
        T.D_xRay_purePt, T.D_tRay_purePt] at h0
      have hsum1 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L j 0 1) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [T.D_yRay_purePt_ne L hrj, mul_zero]
      have hsum2 : ∑ r : Fin 3, T.cSec0 j r * D L (T.yRay r) (T.purePt L j 0 1) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [T.D_yRay_purePt_ne L hrj, mul_zero]
      rw [hsum1, hsum2] at h0; unfold IsStop1 at hstop1; nlinarith
    -- Testing `purePt L r₀ 0 1 ∈ L` gives `0 ≤ -(a_L + c) ≤ -1`, contradiction!
    have hr0_mem : T.purePtR L r₀ 0 1 ∈ L.toSet :=
      T.purePtR_mem_tAxis L r₀ zero_le_one (by exact_mod_cast T.tLen_pos L r₀)
    have hnn := mem_toSet_iff_DR.mp hr0_mem (T.secRay j)
    rw [T.DR_secRay_eq, hlt1, hq0, T.DR_tRay_purePtR,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hc0, T.DR_yRay_purePtR_self] at hnn
    have hrest : ∑ r ∈ Finset.univ.erase r₀, (T.cSec0 j r : ℝ) * DR L (T.yRay r) (T.purePtR L r₀ 0 1) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [T.DR_yRay_purePtR_ne L (Finset.mem_erase.mp hr).1, mul_zero]
    rw [hrest] at hnn
    have hac : (1 : ℝ) ≤ (T.a L : ℝ) + (T.c : ℝ) := by
      have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
      have hc' : (0 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
      linarith
    push_cast at hnn; linarith
  -- Step 2: `T.xLen L j = 1` (else `(1, 1)` is midpoint of `(2, 0)` and `(0, 2)`), hence `T.p j = 0`.
  have hxLen1 : T.xLen L j = 1 := by
    by_contra hne
    have hx2 : 2 ≤ T.xLen L j := by have := T.xLen_pos L j; omega
    have h20 : T.purePtR L j 2 0 ∈ L.toSet :=
      T.purePtR_mem_xAxis L j (by norm_num) (by exact_mod_cast hx2)
    have h02 : T.purePtR L j 0 2 ∈ L.toSet :=
      T.purePtR_mem_tAxis L j (by norm_num) (by exact_mod_cast htLen2)
    have hmid : (1 / 2 : ℝ) • T.purePtR L j 2 0 + (1 / 2 : ℝ) • T.purePtR L j 0 2 =
        toReal (L.vertex (T.rCone j)) := by
      rw [hr_eq_11, T.toReal_purePt]
      refine T.eq_of_DR_tri_eq L j ?_ ?_ ?_
      · rw [DR_convex_comb L _ (by norm_num), T.DR_xRay_purePtR, T.DR_xRay_purePtR, T.DR_xRay_purePtR]; norm_num
      · rw [DR_convex_comb L _ (by norm_num), T.DR_tRay_purePtR, T.DR_tRay_purePtR, T.DR_tRay_purePtR]; norm_num
      · intro u huj; rw [DR_convex_comb L _ (by norm_num), T.DR_yRay_purePtR_ne L huj,
          T.DR_yRay_purePtR_ne L huj, T.DR_yRay_purePtR_ne L huj]; norm_num
    have heq := (eq_vertex_of_strict_convex_comb h20 h02 (by norm_num) (by norm_num) (by norm_num) hmid).1
    have hx_eq := congrArg (DR L T.xRay) heq
    rw [hr_eq_11, T.toReal_purePt, T.DR_xRay_purePtR, T.DR_xRay_purePtR] at hx_eq
    norm_num at hx_eq
  have hp0 : T.p j = 0 := by unfold IsStop1 at hstop1; omega
  -- Step 3: `1 ≤ T.qSec j` (test `(0, 2) ∈ D_j(L)`).
  have hq1 : 1 ≤ T.qSec j := by
    have h02 : T.purePtR L j 0 2 ∈ L.toSet :=
      T.purePtR_mem_tAxis L j (by norm_num) (by exact_mod_cast htLen2)
    have hnn := mem_toSet_iff_DR.mp h02 (T.secRay j)
    rw [T.DR_secRay_eq, hlt1, T.DR_tRay_purePtR, T.DR_primRay_eq, hxLen1, hp0,
      T.DR_xRay_purePtR, T.DR_tRay_purePtR] at hnn
    have hsum1 : ∑ r : Fin 3, (T.β j r : ℝ) * DR L (T.yRay r) (T.purePtR L j 0 2) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [T.DR_yRay_purePtR_ne L hrj, mul_zero]
    have hsum2 : ∑ r : Fin 3, (T.cSec0 j r : ℝ) * DR L (T.yRay r) (T.purePtR L j 0 2) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [T.DR_yRay_purePtR_ne L hrj, mul_zero]
    rw [hsum1, hsum2] at hnn
    have hqr : (1 : ℝ) ≤ (T.qSec j : ℝ) := by push_cast at hnn; linarith
    exact_mod_cast hqr
  -- Step 4: Signs of `cSec0 j u` for collapsed vs. noncollapsed `u ≠ j`.
  have hc_col : ∀ u : Fin 3, ∀ huj : u ≠ j, T.CollapsesAt L j u huj → T.cSec0 j u = -1 := fun u huj hu =>
    (T.collapse_ray_edgeLength_eq huj ((T.collapsesAt_iff_fan L huj).mp hu).2).1
  have hc_nc : ∀ u : Fin 3, ∀ huj : u ≠ j, ¬ T.CollapsesAt L j u huj → 0 ≤ T.cSec0 j u := by
    intro u huj hnc
    obtain ⟨hpin, ht, hX, hk, _⟩ := T.wYLift_slacks L huj
    have hy_pos : 1 ≤ D L (T.yRay u) (T.wYLift L j u huj) := by
      have hnn := hpin (T.yRay u)
      have hne : D L (T.yRay u) (T.wYLift L j u huj) ≠ 0 := mt (T.collapsesAt_iff_y_zero L huj).mpr hnc
      omega
    have hnn := hpin (T.secRay j)
    rw [T.D_secRay_eq, hlt1, ht, hX, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hnn
    have hrest : ∑ v ∈ Finset.univ.erase u, T.cSec0 j v * D L (T.yRay v) (T.wYLift L j u huj) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        by_cases hvj : v = j
        · subst hvj; simp
        · rw [hk v hvj (Finset.mem_erase.mp hv).1, mul_zero]
    rw [hrest] at hnn; nlinarith
  -- Step 5: When `1 ≤ b` and `∀ u, 0 ≤ β j u`, every collapsed `u` has `1 ≤ β j u` and every `ηSec j u ≥ 0`.
  have hβ_η : 1 ≤ T.b → (∀ u : Fin 3, 0 ≤ T.β j u) →
      (∀ u : Fin 3, ∀ huj : u ≠ j, T.CollapsesAt L j u huj → 1 ≤ T.β j u) ∧
      (∀ u : Fin 3, 0 ≤ T.ηSec j u) := by
    intro hb1 hβnn
    have hβ_pos_col : ∀ u : Fin 3, ∀ huj : u ≠ j, T.CollapsesAt L j u huj → 1 ≤ T.β j u := by
      intro u huj hu
      by_contra hlt
      have hβ0 : T.β j u = 0 := by have := hβnn u; omega
      have hmem : T.purePtR L u 1 0 ∈ L.toSet :=
        T.purePtR_mem_xAxis L u zero_le_one (by exact_mod_cast T.xLen_pos L u)
      have hnn := mem_toSet_iff_DR.mp hmem (T.secRay j)
      rw [T.DR_secRay_eq, hlt1, T.DR_tRay_purePtR, T.DR_primRay_eq, hxLen1, hp0,
        T.DR_xRay_purePtR, T.DR_tRay_purePtR,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hβ0,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hc_col u huj hu,
        T.DR_yRay_purePtR_self] at hnn
      have hrest1 : ∑ v ∈ Finset.univ.erase u, (T.β j v : ℝ) * DR L (T.yRay v) (T.purePtR L u 1 0) = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [T.DR_yRay_purePtR_ne L (Finset.mem_erase.mp hv).1, mul_zero]
      have hrest2 : ∑ v ∈ Finset.univ.erase u, (T.cSec0 j v : ℝ) * DR L (T.yRay v) (T.purePtR L u 1 0) = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [T.DR_yRay_purePtR_ne L (Finset.mem_erase.mp hv).1, mul_zero]
      rw [hrest1, hrest2] at hnn
      have hab : (2 : ℝ) ≤ (T.a L : ℝ) + (T.b : ℝ) := by
        have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
        have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb1
        linarith
      push_cast at hnn; linarith
    refine ⟨hβ_pos_col, fun u => ?_⟩
    by_cases huj : u = j
    · subst huj; simp
    · unfold ηSec
      by_cases hu : T.CollapsesAt L j u huj
      · rw [hc_col u huj hu]; have := hβ_pos_col u huj hu; nlinarith
      · have := hc_nc u huj hu; have := hβnn u; nlinarith
  exact ⟨hlt1, hr_eq_11, htLen2, hxLen1, hp0, hq1, hc_col, hc_nc, hβ_η⟩

/-- **X = 1 Simplex Lift at a collapsing edge (`oppRay F (wCone j) (wYIdx j u huj) = secRay j`):**
    Works for ANY polytope `M` on `F` with arbitrary edge length `m_M := M.edgeLength (wCone j) (wTIdx j) ≥ 1`
    and `q := qSec j ≥ 1`: produces BOTH `X = 1` corner lifts on `secRay j = 0`:
    1. `pt_t ∈ M.toSet` with `X = 1, t = m_M + q, y_u = 0, y_other = 0`,
    2. `pt_u ∈ M.toSet` with `X = 1, t = 0, y_u = m_M + q, y_other = 0`.
    Reused by BOTH Lemma `collapse-cap` (`m_M = 1`) and Proposition `extras-prop` (arbitrary `m_M ≥ 1`)! -/
lemma collapse_X1_corner_lifts (T : TriConfig F) (M : SmoothPolytopeD F)
    {j u : Fin 3} (huj : u ≠ j)
    (hray : oppRay F (T.wCone j) (T.wYIdx j u huj) = T.secRay j) :
    let m_M := M.edgeLength (T.wCone j) (T.wTIdx j)
    (∃ pt_t ∈ M.toSet,
      DR M (T.primRay j) pt_t = 1 ∧
      DR M T.tRay pt_t = (m_M : ℝ) + (T.qSec j : ℝ) ∧
      DR M (T.yRay u) pt_t = 0 ∧
      ∀ v : Fin 3, v ≠ j → v ≠ u → DR M (T.yRay v) pt_t = 0) ∧
    (∃ pt_u ∈ M.toSet,
      DR M (T.primRay j) pt_u = 1 ∧
      DR M T.tRay pt_u = 0 ∧
      DR M (T.yRay u) pt_u = (m_M : ℝ) + (T.qSec j : ℝ) ∧
      ∀ v : Fin 3, v ≠ j → v ≠ u → DR M (T.yRay v) pt_u = 0) := by
  intro m_M
  have hc_u : T.cSec0 j u = -1 := (T.collapse_ray_edgeLength_eq huj hray).1
  constructor
  · -- Lift `rCone j` along `primRay j`.
    obtain ⟨m_X, hm_X⟩ := F.adj_shares (T.wCone j) (T.wTIdx j) (T.wXIdx j) (T.wXIdx_ne_wTIdx j)
    rw [T.coneRays_wXIdx j] at hm_X
    let pt_t : Fin 4 → ℝ := toReal (M.vertex (T.rCone j) + F.edgeStep (T.rCone j) m_X)
    have hptM : pt_t ∈ M.toSet := M.first_step_mem (T.rCone j) m_X
    have hsl : ∀ m : Fin 4, DR M (F.coneRays (T.rCone j) m) pt_t = if m = m_X then 1 else 0 := by
      intro m; dsimp only [pt_t]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep (T.rCone j) m_X)), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hX : DR M (T.primRay j) pt_t = 1 := by
      have h1 := hsl m_X; rw [show F.coneRays (T.rCone j) m_X = T.primRay j from hm_X] at h1
      simpa using h1
    have hy_all : ∀ r : Fin 3, r ≠ j → DR M (T.yRay r) pt_t = 0 := by
      intro r hrj
      obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wTIdx j) (T.wYIdx j r hrj) (T.wTIdx_ne_wYIdx hrj).symm
      rw [T.coneRays_wYIdx j r hrj] at hm
      have h1 := hsl m; rw [show F.coneRays (T.rCone j) m = T.yRay r from hm] at h1
      have hne : m ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j r hrj)
          (by rw [T.coneRays_yIdx j r hrj, ← hm, e]; exact hm_X)
      simpa [hne] using h1
    have hsec : DR M (T.secRay j) pt_t = 0 := by
      change DR M (F.coneRays (T.rCone j) (oppIdx F (T.wCone j) (T.wTIdx j))) pt_t = 0
      rw [hsl]
      have hne : oppIdx F (T.wCone j) (T.wTIdx j) ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.wCone j) (T.wTIdx j) (T.wXIdx j)
          (by rw [T.coneRays_wXIdx j, ← hm_X, ← e]; rfl)
      simp [hne]
    have ht : DR M T.tRay pt_t = (m_M : ℝ) + (T.qSec j : ℝ) := by
      have h := T.DR_secRay_eq M j pt_t
      rw [hsec, hX] at h
      have hsum0 : ∑ r : Fin 3, (T.cSec0 j r : ℝ) * DR M (T.yRay r) pt_t = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [hy_all r hrj, mul_zero]
      rw [hsum0] at h; dsimp only [m_M]; linarith
    exact ⟨pt_t, hptM, hX, ht, hy_all u huj, fun v hvj _ => hy_all v hvj⟩
  · -- Lift `wYAdj j u huj` along `primRay j`.
    obtain ⟨m_X, hm_X⟩ := F.adj_shares (T.wCone j) (T.wYIdx j u huj) (T.wXIdx j) (T.wXIdx_ne_wYIdx huj)
    rw [T.coneRays_wXIdx j] at hm_X
    let τ := T.wYAdj j u huj
    let pt_u : Fin 4 → ℝ := toReal (M.vertex τ + F.edgeStep τ m_X)
    have hptM : pt_u ∈ M.toSet := M.first_step_mem τ m_X
    have hsl : ∀ m : Fin 4, DR M (F.coneRays τ m) pt_u = if m = m_X then 1 else 0 := by
      intro m; dsimp only [pt_u]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep τ m_X)), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hX : DR M (T.primRay j) pt_u = 1 := by
      have h1 := hsl m_X; rw [show F.coneRays τ m_X = T.primRay j from hm_X] at h1
      simpa using h1
    have ht : DR M T.tRay pt_u = 0 := by
      rw [← T.coneRays_wYAdjTIdx j u huj, hsl (T.wYAdjTIdx j u huj)]
      have hne : T.wYAdjTIdx j u huj ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j)
          (by rw [T.coneRays_tIdx j, ← T.coneRays_wYAdjTIdx j u huj, e]; exact hm_X)
      simp [hne]
    have hv : ∀ v : Fin 3, v ≠ j → v ≠ u → DR M (T.yRay v) pt_u = 0 := by
      intro v hvj hvu
      obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wYIdx j u huj) (T.wYIdx j v hvj)
        (T.wYIdx_ne_wYIdx hvj huj hvu)
      rw [T.coneRays_wYIdx j v hvj] at hm
      have h1 := hsl m; rw [show F.coneRays τ m = T.yRay v from hm] at h1
      have hne : m ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j v hvj)
          (by rw [T.coneRays_yIdx j v hvj, ← hm, e]; exact hm_X)
      simpa [hne] using h1
    have hsec : DR M (T.secRay j) pt_u = 0 := by
      rw [← hray]
      change DR M (F.coneRays τ (oppIdx F (T.wCone j) (T.wYIdx j u huj))) pt_u = 0
      rw [hsl]
      have hne : oppIdx F (T.wCone j) (T.wYIdx j u huj) ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.wCone j) (T.wYIdx j u huj) (T.wXIdx j)
          (by rw [T.coneRays_wXIdx j, ← hm_X, ← e]; rfl)
      simp [hne]
    have hu : DR M (T.yRay u) pt_u = (m_M : ℝ) + (T.qSec j : ℝ) := by
      have h := T.DR_secRay_eq M j pt_u
      rw [hsec, ht, hX, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hc_u] at h
      have hrest : ∑ r ∈ Finset.univ.erase u, (T.cSec0 j r : ℝ) * DR M (T.yRay r) pt_u = 0 :=
        Finset.sum_eq_zero fun r hr => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [hv r hrj (Finset.mem_erase.mp hr).1, mul_zero]
      rw [hrest] at h; dsimp only [m_M]; push_cast at h; linarith
    exact ⟨pt_u, hptM, hX, ht, hu, hv⟩

/-- **Section 9.3 — Lemma `collapse-cap` (`collapse_capacity`):**
    At a collapsed level-1 stop (`j` ordinary on `L`, `IsStop1 L j`, `CollapsesAt L j r₀ hr₀`,
    `1 ≤ b`, `0 ≤ c`, `∀ u, 0 ≤ β j u`), for any nonnegative integral capacities `C : Fin 3 → ℤ`:
    there exists a real transfer `pt ∈ L.toSet` at `(x, t) = (2, 1)` with `y_r(pt) ≤ C r` for all `r ≠ j`
    IF AND ONLY IF `∑_{r ≠ j} β_r C_r ≥ 1` AND `∑_{r ≠ j} η_r C_r ≥ q`. -/
theorem collapse_capacity (T : TriConfig F) (L : SmoothPolytopeD F)
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) {j r₀ : Fin 3} (hr₀ : r₀ ≠ j)
    (h11 : InP L (T.purePt L j 1 1)) (hstop1 : T.IsStop1 L j) (hcol : T.CollapsesAt L j r₀ hr₀)
    (hβnn : ∀ u : Fin 3, 0 ≤ T.β j u)
    (C : Fin 3 → ℤ) (hCnn : ∀ u : Fin 3, u ≠ j → 0 ≤ C u) :
    (∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
      ∀ u : Fin 3, u ≠ j → DR L (T.yRay u) pt ≤ (C u : ℝ)) ↔
    (1 ≤ ∑ u ∈ Finset.univ.erase j, T.β j u * C u ∧
     T.qSec j ≤ ∑ u ∈ Finset.univ.erase j, T.ηSec j u * C u) := by
  obtain ⟨hlt1, hr11, _, hxLen1, hp0, hq1, hc_col, hc_nc, hβ_η⟩ :=
    T.collapse_geometry L (by omega) hc hr₀ h11 hstop1 hcol
  obtain ⟨hβ_col1, hη_nn⟩ := hβ_η hb hβnn
  -- Formula for `X = primRay j` and `T = secRay j` at `(x, t) = (2, 1)`.
  have hX_eval : ∀ pt : Fin 4 → ℝ,
      DR L (T.primRay j) pt = 1 - DR L T.xRay pt +
        ∑ u ∈ Finset.univ.erase j, (T.β j u : ℝ) * DR L (T.yRay u) pt := by
    intro pt; rw [T.DR_primRay_eq, hxLen1, hp0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      T.β_self]; simp
  have hT_eval : ∀ pt : Fin 4 → ℝ,
      DR L (T.secRay j) pt = 1 + (T.qSec j : ℝ) - (T.qSec j : ℝ) * DR L T.xRay pt - DR L T.tRay pt +
        ∑ u ∈ Finset.univ.erase j, (T.ηSec j u : ℝ) * DR L (T.yRay u) pt := by
    intro pt
    rw [T.DR_secRay_eq, hlt1, hX_eval pt, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), T.cSec0_self]
    have hcomb : (T.qSec j : ℝ) * (∑ u ∈ Finset.univ.erase j, (T.β j u : ℝ) * DR L (T.yRay u) pt) +
        ∑ u ∈ Finset.univ.erase j, (T.cSec0 j u : ℝ) * DR L (T.yRay u) pt =
        ∑ u ∈ Finset.univ.erase j, (T.ηSec j u : ℝ) * DR L (T.yRay u) pt := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by unfold ηSec; push_cast; ring
    push_cast; linarith
  constructor
  -- Necessity (`→`)
  · rintro ⟨pt, hptL, hptx, hptt, hpty⟩
    have hXnn := mem_toSet_iff_DR.mp hptL (T.primRay j)
    have hTnn := mem_toSet_iff_DR.mp hptL (T.secRay j)
    rw [hX_eval pt, hptx] at hXnn
    rw [hT_eval pt, hptx, hptt] at hTnn
    have hsum1 : ∑ u ∈ Finset.univ.erase j, (T.β j u : ℝ) * DR L (T.yRay u) pt ≤
        ((∑ u ∈ Finset.univ.erase j, T.β j u * C u : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_le_sum fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (hpty u (Finset.mem_erase.mp hu).1) (by exact_mod_cast hβnn u)
    have hsum2 : ∑ u ∈ Finset.univ.erase j, (T.ηSec j u : ℝ) * DR L (T.yRay u) pt ≤
        ((∑ u ∈ Finset.univ.erase j, T.ηSec j u * C u : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_le_sum fun u hu => ?_
      exact mul_le_mul_of_nonneg_left (hpty u (Finset.mem_erase.mp hu).1) (by exact_mod_cast hη_nn u)
    have h1 : (1 : ℝ) ≤ ((∑ u ∈ Finset.univ.erase j, T.β j u * C u : ℤ) : ℝ) := by linarith
    have h2 : (T.qSec j : ℝ) ≤ ((∑ u ∈ Finset.univ.erase j, T.ηSec j u * C u : ℤ) : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- Sufficiency (`←`)
  · rintro ⟨hsumβ, hsumη⟩
    have hqr : (1 : ℝ) ≤ (T.qSec j : ℝ) := by exact_mod_cast hq1
    have hrX : DR L (T.primRay j) (toReal (L.vertex (T.rCone j))) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wTIdx j) (T.wXIdx j) (T.wXIdx_ne_wTIdx j)
      rw [T.coneRays_wXIdx j] at hm
      rw [← hm]; exact DR_tight L (T.rCone j) m
    -- Helper: for any collapsing `u ≠ j`, construct `pt_lift_u ∈ L.toSet` at `(X = 1, t = 1, y_u = q, y_other = 0)`.
    have hlift_u : ∀ (u : Fin 3) (huj : u ≠ j), T.CollapsesAt L j u huj →
        ∃ pt ∈ L.toSet, DR L (T.primRay j) pt = 1 ∧ DR L T.tRay pt = 1 ∧
          DR L (T.yRay u) pt = (T.qSec j : ℝ) ∧
          ∀ v : Fin 3, v ≠ j → v ≠ u → DR L (T.yRay v) pt = 0 := by
      intro u huj hu
      have hray := ((T.collapsesAt_iff_fan L huj).mp hu).2
      obtain ⟨⟨pt_t, hpt_tL, htX, htt, htu, htv⟩, ⟨pt_u, hpt_uL, huX, hut, huu, huv⟩⟩ :=
        T.collapse_X1_corner_lifts L huj hray
      rw [hlt1] at htt huu
      have hq1_pos : (0 : ℝ) < 1 + (T.qSec j : ℝ) := by linarith
      have hq1_ne : 1 + (T.qSec j : ℝ) ≠ 0 := ne_of_gt hq1_pos
      let w1 : ℝ := 1 / (1 + (T.qSec j : ℝ))
      let w2 : ℝ := (T.qSec j : ℝ) / (1 + (T.qSec j : ℝ))
      have hw12 : w1 + w2 = 1 := by dsimp only [w1, w2]; field_simp [hq1_ne]
      let pt : Fin 4 → ℝ := w1 • pt_t + w2 • pt_u
      refine ⟨pt, L.convex_toSet hpt_tL hpt_uL
        (div_nonneg zero_le_one (le_of_lt hq1_pos))
        (div_nonneg (by linarith) (le_of_lt hq1_pos)) hw12, ?_, ?_, ?_, ?_⟩
      · dsimp only [pt]; rw [DR_convex_comb L _ hw12, htX, huX]; linarith
      · dsimp only [pt]; rw [DR_convex_comb L _ hw12, htt, hut]
        dsimp only [w1, w2]; push_cast; field_simp [hq1_ne]; ring
      · dsimp only [pt]; rw [DR_convex_comb L _ hw12, htu, huu]
        dsimp only [w1, w2]; push_cast; field_simp [hq1_ne]; ring
      · intro v hvj hvu; dsimp only [pt]; rw [DR_convex_comb L _ hw12, htv v hvj hvu, huv v hvj hvu]; ring
    -- Case 1: Some available noncollapsed `u ≠ j` has `β j u ≥ 1`.
    by_cases hcase1 : ∃ (u : Fin 3) (huj : u ≠ j), 1 ≤ C u ∧ 1 ≤ T.β j u ∧ ¬ T.CollapsesAt L j u huj
    · obtain ⟨u, huj, hCu, hβu, hnc⟩ := hcase1
      obtain ⟨pt, hptL, hptx, hptt, hptu, hptv⟩ := T.transfer_21_of_noncollapsed L huj hstop1 hβu hnc
      refine ⟨pt, hptL, hptx, hptt, fun v hvj => ?_⟩
      by_cases hvu : v = u
      · subst hvu; have hCr : (1 : ℝ) ≤ (C v : ℝ) := by exact_mod_cast hCu
        linarith
      · rw [hptv v hvj hvu]; exact_mod_cast hCnn v hvj
    -- Case 2: Some available collapsed `u ≠ j` has `β j u ≥ 2` → use `simplex_lift_fee`.
    by_cases hcase2 : ∃ (u : Fin 3) (huj : u ≠ j), 1 ≤ C u ∧ 2 ≤ T.β j u ∧ T.CollapsesAt L j u huj
    · obtain ⟨u, huj, hCu, hβu2, hu_col⟩ := hcase2
      obtain ⟨pt1, hpt1L, h1X, h1t, h1u, h1v⟩ := hlift_u u huj hu_col
      have hqb : 2 ≤ T.qSec j * T.β j u := by nlinarith
      obtain ⟨hlam0, hlam1, hfee_eq, hfee_val⟩ := simplex_lift_fee hq1 hqb
      set lam : ℝ := 1 / ((T.qSec j : ℝ) * (T.β j u : ℝ) - 1)
      let pt : Fin 4 → ℝ := (1 - lam) • toReal (L.vertex (T.rCone j)) + lam • pt1
      have hptX : DR L (T.primRay j) pt = lam := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hrX, h1X]; ring
      have hptt : DR L T.tRay pt = 1 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_tRay_purePtR, h1t]; norm_num
      have hptu : DR L (T.yRay u) pt = lam * (T.qSec j : ℝ) := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L huj, h1u]; ring
      have hptv : ∀ v : Fin 3, v ≠ j → v ≠ u → DR L (T.yRay v) pt = 0 := by
        intro v hvj hvu
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hvj, h1v v hvj hvu]; ring
      have hptx : DR L T.xRay pt = 2 := by
        have h := hX_eval pt
        rw [hptX, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huj, Finset.mem_univ u⟩), hptu] at h
        have hrest : ∑ v ∈ (Finset.univ.erase j).erase u, (T.β j v : ℝ) * DR L (T.yRay v) pt = 0 :=
          Finset.sum_eq_zero fun v hv => by
            have hv1 := Finset.mem_erase.mp hv
            have hv2 := Finset.mem_erase.mp hv1.2
            rw [hptv v hv2.1 hv1.1, mul_zero]
        rw [hrest, add_zero] at h; linarith
      have hcost_le1 : lam * (T.qSec j : ℝ) ≤ 1 := by
        rw [hfee_val, div_le_one (by
          have : (2 : ℝ) ≤ (T.qSec j : ℝ) * (T.β j u : ℝ) := by exact_mod_cast hqb
          linarith)]
        have hβ2r : (2 : ℝ) ≤ (T.β j u : ℝ) := by exact_mod_cast hβu2
        nlinarith
      refine ⟨pt, L.convex_toSet (L.vertex_mem (T.rCone j)) hpt1L (by linarith) hlam0 (by ring),
        hptx, hptt, fun v hvj => ?_⟩
      by_cases hvu : v = u
      · subst hvu; have hCr : (1 : ℝ) ≤ (C v : ℝ) := by exact_mod_cast hCu
        linarith
      · rw [hptv v hvj hvu]; exact_mod_cast hCnn v hvj
    -- Outside Cases 1 & 2: every available `u` with `β j u > 0` has `β j u = 1` and collapses!
    push Not at hcase1 hcase2
    -- Case 3 (`H > 0`): some noncollapsed `k ≠ j` has `C k ≥ 1` and `cSec0 j k ≥ 1` (hence `β j k = 0`).
    by_cases hcase3 : ∃ (k : Fin 3) (hkj : k ≠ j), 1 ≤ C k ∧ 1 ≤ T.cSec0 j k ∧ ¬ T.CollapsesAt L j k hkj
    · obtain ⟨k, hkj, hCk, hhk, hk_nc⟩ := hcase3
      have hβk0 : T.β j k = 0 := by
        by_contra hne; have : 1 ≤ T.β j k := by have := hβnn k; omega
        exact hk_nc (hcase1 k hkj hCk this)
      obtain ⟨i, hij, hik, _⟩ := fin3_third hkj
      have hsumβ_i : 1 ≤ T.β j i * C i := by
        have herase : Finset.univ.erase j = {i, k} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro huj; rcases (fin3_other_two j |> fun _ => by omega : u = i ∨ u = k) with rfl | rfl <;> simp
          · rintro (rfl | rfl); exact hij; exact hkj
        rw [herase, Finset.sum_pair hik, hβk0, zero_mul, add_zero] at hsumβ
        exact hsumβ
      have hCi : 1 ≤ C i := by have := hβnn i; have := hCnn i hij; nlinarith
      have hβi1 : 1 ≤ T.β j i := by have := hβnn i; have := hCnn i hij; nlinarith
      have hi_col : T.CollapsesAt L j i hij := hcase1 i hij hCi hβi1
      have hβi_eq1 : T.β j i = 1 := by
        by_contra hne; exact hcase2 i hij hCi (by omega) hi_col
      have hray_i := ((T.collapsesAt_iff_fan L hij).mp hi_col).2
      have hci_m1 : T.cSec0 j i = -1 := hc_col i hij hi_col
      -- Release `y_k` at `rCone j` (`X = 0, y_i = 0, y_k = 1, t = 1 + h_k`)
      -- and at `wYAdj j i hij` (`X = 0, t = 0, y_k = 1, y_i = 1 + h_k`).
      obtain ⟨m_kr, hm_kr⟩ := F.adj_shares (T.wCone j) (T.wTIdx j) (T.wYIdx j k hkj) (T.wTIdx_ne_wYIdx hkj).symm
      rw [T.coneRays_wYIdx j k hkj] at hm_kr
      let pt_r : Fin 4 → ℝ := toReal (L.vertex (T.rCone j) + F.edgeStep (T.rCone j) m_kr)
      have hptr_L : pt_r ∈ L.toSet := L.first_step_mem (T.rCone j) m_kr
      have hptr_sl : ∀ m : Fin 4, DR L (F.coneRays (T.rCone j) m) pt_r = if m = m_kr then 1 else 0 := by
        intro m; dsimp only [pt_r]
        rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep (T.rCone j) m_kr)), DR_add_smul_int, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hptr_k : DR L (T.yRay k) pt_r = 1 := by
        have h1 := hptr_sl m_kr; rw [show F.coneRays (T.rCone j) m_kr = T.yRay k from hm_kr] at h1
        simpa using h1
      have hptr_X : DR L (T.primRay j) pt_r = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wTIdx j) (T.wXIdx j) (T.wXIdx_ne_wTIdx j)
        rw [T.coneRays_wXIdx j] at hm
        have h1 := hptr_sl m; rw [show F.coneRays (T.rCone j) m = T.primRay j from hm] at h1
        have hne : m ≠ m_kr := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j k hkj)
            (by rw [T.coneRays_yIdx j k hkj, ← hm_kr, ← e]; exact hm)
        simpa [hne] using h1
      have hptr_i : DR L (T.yRay i) pt_r = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wTIdx j) (T.wYIdx j i hij) (T.wTIdx_ne_wYIdx hij).symm
        rw [T.coneRays_wYIdx j i hij] at hm
        have h1 := hptr_sl m; rw [show F.coneRays (T.rCone j) m = T.yRay i from hm] at h1
        have hne : m ≠ m_kr := fun e => hik (T.yRay_injective (hm.symm.trans (e ▸ hm_kr)))
        simpa [hne] using h1
      have hptr_sec : DR L (T.secRay j) pt_r = 0 := by
        change DR L (F.coneRays (T.rCone j) (oppIdx F (T.wCone j) (T.wTIdx j))) pt_r = 0
        rw [hptr_sl]
        have hne : oppIdx F (T.wCone j) (T.wTIdx j) ≠ m_kr := fun e =>
          oppRay_ne_coneRays F (T.wCone j) (T.wTIdx j) (T.wYIdx j k hkj)
            (by rw [T.coneRays_wYIdx j k hkj, ← hm_kr, ← e]; rfl)
        simp [hne]
      have hptr_t : DR L T.tRay pt_r = 1 + (T.cSec0 j k : ℝ) := by
        have h := T.DR_secRay_eq L j pt_r
        rw [hptr_sec, hlt1, hptr_X, fin3_sum_three hij hkj hik, T.cSec0_self, hptr_i, hptr_k] at h
        push_cast at h; linarith
      -- Second lifted point at `wYAdj j i hij`:
      obtain ⟨m_ki, hm_ki⟩ := F.adj_shares (T.wCone j) (T.wYIdx j i hij) (T.wYIdx j k hkj)
        (T.wYIdx_ne_wYIdx hkj hij hik.symm)
      rw [T.coneRays_wYIdx j k hkj] at hm_ki
      let τi := T.wYAdj j i hij
      let pt_i : Fin 4 → ℝ := toReal (L.vertex τi + F.edgeStep τi m_ki)
      have hpti_L : pt_i ∈ L.toSet := L.first_step_mem τi m_ki
      have hpti_sl : ∀ m : Fin 4, DR L (F.coneRays τi m) pt_i = if m = m_ki then 1 else 0 := by
        intro m; dsimp only [pt_i]
        rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep τi m_ki)), DR_add_smul_int, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hpti_k : DR L (T.yRay k) pt_i = 1 := by
        have h1 := hpti_sl m_ki; rw [show F.coneRays τi m_ki = T.yRay k from hm_ki] at h1
        simpa using h1
      have hpti_X : DR L (T.primRay j) pt_i = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.wCone j) (T.wYIdx j i hij) (T.wXIdx j) (T.wXIdx_ne_wYIdx hij)
        rw [T.coneRays_wXIdx j] at hm
        have h1 := hpti_sl m; rw [show F.coneRays τi m = T.primRay j from hm] at h1
        have hne : m ≠ m_ki := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j k hkj)
            (by rw [T.coneRays_yIdx j k hkj, ← hm_ki, ← e]; exact hm)
        simpa [hne] using h1
      have hpti_t : DR L T.tRay pt_i = 0 := by
        rw [← T.coneRays_wYAdjTIdx j i hij, hpti_sl (T.wYAdjTIdx j i hij)]
        have hne : T.wYAdjTIdx j i hij ≠ m_ki := fun e =>
          (T.yRay_ne_tRay k).symm ((T.coneRays_wYAdjTIdx j i hij).symm.trans (e ▸ hm_ki))
        simp [hne]
      have hpti_sec : DR L (T.secRay j) pt_i = 0 := by
        rw [← hray_i]
        change DR L (F.coneRays τi (oppIdx F (T.wCone j) (T.wYIdx j i hij))) pt_i = 0
        rw [hpti_sl]
        have hne : oppIdx F (T.wCone j) (T.wYIdx j i hij) ≠ m_ki := fun e =>
          oppRay_ne_coneRays F (T.wCone j) (T.wYIdx j i hij) (T.wYIdx j k hkj)
            (by rw [T.coneRays_wYIdx j k hkj, ← hm_ki, ← e]; rfl)
        simp [hne]
      have hpti_i : DR L (T.yRay i) pt_i = 1 + (T.cSec0 j k : ℝ) := by
        have h := T.DR_secRay_eq L j pt_i
        rw [hpti_sec, hlt1, hpti_t, hpti_X, fin3_sum_three hij hkj hik, T.cSec0_self,
          hci_m1, hpti_k] at h
        push_cast at h; linarith
      -- Interpolate `pt_r` and `pt_i` to `(X = 0, t = 1, y_i = h_k, y_k = 1)`, then with `r` to `(X = 0, t = 1, y_i = 1, y_k = 1/h_k)`.
      have hhk_r : (1 : ℝ) ≤ (T.cSec0 j k : ℝ) := by exact_mod_cast hhk
      have hden_pos : (0 : ℝ) < 1 + (T.cSec0 j k : ℝ) := by linarith
      have hden_ne : 1 + (T.cSec0 j k : ℝ) ≠ 0 := ne_of_gt hden_pos
      let w1 : ℝ := 1 / (1 + (T.cSec0 j k : ℝ))
      let w2 : ℝ := (T.cSec0 j k : ℝ) / (1 + (T.cSec0 j k : ℝ))
      have hw12 : w1 + w2 = 1 := by dsimp only [w1, w2]; field_simp [hden_ne]
      let pt_h : Fin 4 → ℝ := w1 • pt_r + w2 • pt_i
      have hpth_L : pt_h ∈ L.toSet := L.convex_toSet hptr_L hpti_L
        (div_nonneg zero_le_one (le_of_lt hden_pos))
        (div_nonneg (by linarith) (le_of_lt hden_pos)) hw12
      have hpth_X : DR L (T.primRay j) pt_h = 0 := by
        dsimp only [pt_h]; rw [DR_convex_comb L _ hw12, hptr_X, hpti_X]; ring
      have hpth_t : DR L T.tRay pt_h = 1 := by
        dsimp only [pt_h]; rw [DR_convex_comb L _ hw12, hptr_t, hpti_t]
        dsimp only [w1, w2]; field_simp [hden_ne]; ring
      have hpth_i : DR L (T.yRay i) pt_h = (T.cSec0 j k : ℝ) := by
        dsimp only [pt_h]; rw [DR_convex_comb L _ hw12, hptr_i, hpti_i]
        dsimp only [w1, w2]; field_simp [hden_ne]; ring
      have hpth_k : DR L (T.yRay k) pt_h = 1 := by
        dsimp only [pt_h]; rw [DR_convex_comb L _ hw12, hptr_k, hpti_k]; linarith
      let lam : ℝ := 1 / (T.cSec0 j k : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr hhk_r
      let pt : Fin 4 → ℝ := (1 - lam) • toReal (L.vertex (T.rCone j)) + lam • pt_h
      have hptX : DR L (T.primRay j) pt = 0 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hrX, hpth_X]; ring
      have hptt : DR L T.tRay pt = 1 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_tRay_purePtR, hpth_t]; norm_num
      have hpti_val : DR L (T.yRay i) pt = 1 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hij, hpth_i]
        dsimp only [lam]; field_simp [(by linarith : (T.cSec0 j k : ℝ) ≠ 0)]; ring
      have hptk_val : DR L (T.yRay k) pt = lam := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hkj, hpth_k]; ring
      have hptx : DR L T.xRay pt = 2 := by
        have h := T.DR_primRay_eq L j pt
        rw [hptX, hxLen1, hp0, hptt, fin3_sum_three hij hkj hik, T.β_self, hβi_eq1, hβk0,
          hpti_val, hptk_val] at h
        push_cast at h; linarith
      refine ⟨pt, L.convex_toSet (L.vertex_mem (T.rCone j)) hpth_L (by linarith) hlam0 (by ring),
        hptx, hptt, fun v hvj => ?_⟩
      rcases (show v = i ∨ v = k by omega) with hv | hv
      · rw [hv, hpti_val]; exact_mod_cast hCi
      · rw [hv, hptk_val]; have hCk_r : (1 : ℝ) ≤ (C k : ℝ) := by exact_mod_cast hCk
        linarith
    -- Case 4 (`H = 0`): every available `u ≠ j` with `ηSec j u > 0` or `β j u > 0` is collapsed with `β j u = 1`.
    push Not at hcase3
    -- Set `S := {u ≠ j | CollapsesAt L j u ∧ 1 ≤ C u}` (every `u ∈ S` has `β j u = 1`, `η j u = q - 1`).
    obtain ⟨i, k, hij, hkj, hik, _⟩ := fin3_other_two j
    have herase : Finset.univ.erase j = {i, k} := by
      ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro huj; omega
      · rintro (rfl | rfl); exact hij; exact hkj
    -- For each `u ∈ {i, k}`: either `C u ≥ 1 ∧ CollapsesAt` (with `β = 1, η = q - 1`), or `β_u * C u = 0 ∧ η_u * C u = 0`!
    have hterm_class : ∀ (u : Fin 3) (huj : u ≠ j),
        (1 ≤ C u ∧ T.CollapsesAt L j u huj ∧ T.β j u = 1 ∧ T.ηSec j u = T.qSec j - 1) ∨
        (T.β j u * C u = 0 ∧ T.ηSec j u * C u = 0) := by
      intro u huj
      by_cases hCu : 1 ≤ C u
      · by_cases hcol_u : T.CollapsesAt L j u huj
        · left
          have hβ1 : 1 ≤ T.β j u := hβ_col1 u huj hcol_u
          have hβ_eq1 : T.β j u = 1 := by
            by_contra hne; exact hcase2 u huj hCu (by omega) hcol_u
          have hη : T.ηSec j u = T.qSec j - 1 := by
            unfold ηSec; rw [hβ_eq1, hc_col u huj hcol_u]; ring
          exact ⟨hCu, hcol_u, hβ_eq1, hη⟩
        · right
          have hβ0 : T.β j u = 0 := by
            by_contra hne; exact hcol_u (hcase1 u huj hCu (by have := hβnn u; omega))
          have hc0 : T.cSec0 j u = 0 := by
            have hge := hc_nc u huj hcol_u
            by_contra hne; exact hcol_u (hcase3 u huj hCu (by omega))
          have hη0 : T.ηSec j u = 0 := by unfold ηSec; rw [hβ0, hc0]; ring
          rw [hβ0, hη0]; simp
      · right
        have hC0 : C u = 0 := by have := hCnn u huj; omega
        rw [hC0]; simp
    -- Split by which of `{i, k}` belong to the active collapsed set:
    rcases hterm_class i hij with ⟨hCi, hi_col, hβi1, hηi⟩ | ⟨hβi0, hηi0⟩ <;>
    rcases hterm_class k hkj with ⟨hCk, hk_col, hβk1, hηk⟩ | ⟨hβk0, hηk0⟩
    · -- Both `i` and `k` active collapsed with `β = 1`, `M = C i + C k ≥ 2`, `q ≥ 2`!
      rw [herase, Finset.sum_pair hik, hηi, hηk] at hsumη
      set M : ℤ := C i + C k
      have hM2 : 2 ≤ M := by omega
      have hq2 : 2 ≤ T.qSec j := by
        by_contra hlt; have hq_eq1 : T.qSec j = 1 := by omega
        rw [hq_eq1] at hsumη; omega
      obtain ⟨pt_i, hptiL, hiX, hit, hii, hik0⟩ := hlift_u i hij hi_col
      obtain ⟨pt_k, hptkL, hkX, hkt, hkk, hki0⟩ := hlift_u k hkj hk_col
      have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      let wi : ℝ := (C i : ℝ) / (M : ℝ)
      let wk : ℝ := (C k : ℝ) / (M : ℝ)
      have hwik : wi + wk = 1 := by dsimp only [wi, wk, M]; push_cast; field_simp [hM_ne]
      let ptM : Fin 4 → ℝ := wi • pt_i + wk • pt_k
      have hptM_L : ptM ∈ L.toSet := L.convex_toSet hptiL hptkL
        (div_nonneg (by exact_mod_cast hCnn i hij) (le_of_lt hM_pos))
        (div_nonneg (by exact_mod_cast hCnn k hkj) (le_of_lt hM_pos)) hwik
      have hMX : DR L (T.primRay j) ptM = 1 := by
        dsimp only [ptM]; rw [DR_convex_comb L _ hwik, hiX, hkX]; linarith
      have hMt : DR L T.tRay ptM = 1 := by
        dsimp only [ptM]; rw [DR_convex_comb L _ hwik, hit, hkt]; linarith
      have hMi : DR L (T.yRay i) ptM = (T.qSec j : ℝ) * (C i : ℝ) / (M : ℝ) := by
        dsimp only [ptM]; rw [DR_convex_comb L _ hwik, hii, hki0 i hij hik]; dsimp only [wi]; ring
      have hMk : DR L (T.yRay k) ptM = (T.qSec j : ℝ) * (C k : ℝ) / (M : ℝ) := by
        dsimp only [ptM]; rw [DR_convex_comb L _ hwik, hik0 k hkj hik.symm, hkk]; dsimp only [wk]; ring
      -- Interpolate `r` with `ptM` at `λ = 1 / (q - 1) ∈ (0, 1]`.
      have hq2r : (2 : ℝ) ≤ (T.qSec j : ℝ) := by exact_mod_cast hq2
      have hqm1_pos : (0 : ℝ) < (T.qSec j : ℝ) - 1 := by linarith
      have hqm1_ne : (T.qSec j : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
      let lam : ℝ := 1 / ((T.qSec j : ℝ) - 1)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hqm1_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hqm1_pos).mpr (by linarith)
      let pt : Fin 4 → ℝ := (1 - lam) • toReal (L.vertex (T.rCone j)) + lam • ptM
      have hptX : DR L (T.primRay j) pt = lam := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hrX, hMX]; ring
      have hptt : DR L T.tRay pt = 1 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_tRay_purePtR, hMt]; norm_num
      have hpti_val : DR L (T.yRay i) pt = lam * ((T.qSec j : ℝ) * (C i : ℝ) / (M : ℝ)) := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hij, hMi]; ring
      have hptk_val : DR L (T.yRay k) pt = lam * ((T.qSec j : ℝ) * (C k : ℝ) / (M : ℝ)) := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hkj, hMk]; ring
      have hptx : DR L T.xRay pt = 2 := by
        have h := T.DR_primRay_eq L j pt
        rw [hptX, hxLen1, hp0, hptt, fin3_sum_three hij hkj hik, T.β_self, hβi1, hβk1,
          hpti_val, hptk_val] at h
        have hsum_ik : lam * ((T.qSec j : ℝ) * (C i : ℝ) / (M : ℝ)) +
            lam * ((T.qSec j : ℝ) * (C k : ℝ) / (M : ℝ)) = lam * (T.qSec j : ℝ) := by
          dsimp only [M]; push_cast; field_simp [hM_ne]
        have hdiff : lam * (T.qSec j : ℝ) - lam = 1 := by
          dsimp only [lam]; field_simp [hqm1_ne]
        push_cast at h; linarith
      have hq_div_le : lam * (T.qSec j : ℝ) ≤ (M : ℝ) := by
        have hle2 : lam * (T.qSec j : ℝ) ≤ 2 := by
          dsimp only [lam]; rw [one_div_mul_eq_div, div_le_iff₀ hqm1_pos]; linarith
        linarith
      refine ⟨pt, L.convex_toSet (L.vertex_mem (T.rCone j)) hptM_L (by linarith) hlam0 (by ring),
        hptx, hptt, fun v hvj => ?_⟩
      have hCi_nn : (0 : ℝ) ≤ (C i : ℝ) := by exact_mod_cast hCnn i hij
      have hCk_nn : (0 : ℝ) ≤ (C k : ℝ) := by exact_mod_cast hCnn k hkj
      rcases (show v = i ∨ v = k by omega) with hv | hv
      · rw [hv, hpti_val]
        have : lam * ((T.qSec j : ℝ) * (C i : ℝ) / (M : ℝ)) = (lam * (T.qSec j : ℝ)) / (M : ℝ) * (C i : ℝ) := by ring
        rw [this]
        have hfac : (lam * (T.qSec j : ℝ)) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hq_div_le
        nlinarith
      · rw [hv, hptk_val]
        have : lam * ((T.qSec j : ℝ) * (C k : ℝ) / (M : ℝ)) = (lam * (T.qSec j : ℝ)) / (M : ℝ) * (C k : ℝ) := by ring
        rw [this]
        have hfac : (lam * (T.qSec j : ℝ)) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hq_div_le
        nlinarith
    · -- Only `i` active collapsed with `β_i = 1`, `C i ≥ 2`, `q ≥ 2`.
      rw [herase, Finset.sum_pair hik, hηi, hηk0, add_zero] at hsumη
      have hq2 : 2 ≤ T.qSec j := by
        by_contra hlt; have hq_eq1 : T.qSec j = 1 := by omega
        rw [hq_eq1] at hsumη; omega
      have hCi2 : 2 ≤ C i := by
        by_contra hlt; have hCi1 : C i = 1 := by omega
        rw [hCi1] at hsumη; omega
      obtain ⟨pt_i, hptiL, hiX, hit, hii, hik0⟩ := hlift_u i hij hi_col
      have hq2r : (2 : ℝ) ≤ (T.qSec j : ℝ) := by exact_mod_cast hq2
      have hqm1_pos : (0 : ℝ) < (T.qSec j : ℝ) - 1 := by linarith
      have hqm1_ne : (T.qSec j : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
      let lam : ℝ := 1 / ((T.qSec j : ℝ) - 1)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hqm1_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hqm1_pos).mpr (by linarith)
      let pt : Fin 4 → ℝ := (1 - lam) • toReal (L.vertex (T.rCone j)) + lam • pt_i
      have hptX : DR L (T.primRay j) pt = lam := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hrX, hiX]; ring
      have hptt : DR L T.tRay pt = 1 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_tRay_purePtR, hit]; norm_num
      have hpti_val : DR L (T.yRay i) pt = lam * (T.qSec j : ℝ) := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hij, hii]; ring
      have hptk_val : DR L (T.yRay k) pt = 0 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hkj, hik0 k hkj hik.symm]; ring
      have hptx : DR L T.xRay pt = 2 := by
        have h := T.DR_primRay_eq L j pt
        rw [hptX, hxLen1, hp0, hptt, fin3_sum_three hij hkj hik, T.β_self, hβi1,
          hpti_val, hptk_val] at h
        have hdiff : lam * (T.qSec j : ℝ) - lam = 1 := by
          dsimp only [lam]; field_simp [hqm1_ne]
        push_cast at h; linarith
      refine ⟨pt, L.convex_toSet (L.vertex_mem (T.rCone j)) hptiL (by linarith) hlam0 (by ring),
        hptx, hptt, fun v hvj => ?_⟩
      rcases (show v = i ∨ v = k by omega) with hv | hv
      · rw [hv, hpti_val]
        have hle2 : lam * (T.qSec j : ℝ) ≤ 2 := by
          dsimp only [lam]; rw [one_div_mul_eq_div, div_le_iff₀ hqm1_pos]; linarith
        have hCi2r : (2 : ℝ) ≤ (C i : ℝ) := by exact_mod_cast hCi2
        linarith
      · rw [hv, hptk_val]; exact_mod_cast hCnn k hkj
    · -- Only `k` active collapsed with `β_k = 1`, `C k ≥ 2`, `q ≥ 2`.
      rw [herase, Finset.sum_pair hik, hηi0, hηk, zero_add] at hsumη
      have hq2 : 2 ≤ T.qSec j := by
        by_contra hlt; have hq_eq1 : T.qSec j = 1 := by omega
        rw [hq_eq1] at hsumη; omega
      have hCk2 : 2 ≤ C k := by
        by_contra hlt; have hCk1 : C k = 1 := by omega
        rw [hCk1] at hsumη; omega
      obtain ⟨pt_k, hptkL, hkX, hkt, hkk, hki0⟩ := hlift_u k hkj hk_col
      have hq2r : (2 : ℝ) ≤ (T.qSec j : ℝ) := by exact_mod_cast hq2
      have hqm1_pos : (0 : ℝ) < (T.qSec j : ℝ) - 1 := by linarith
      have hqm1_ne : (T.qSec j : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
      let lam : ℝ := 1 / ((T.qSec j : ℝ) - 1)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hqm1_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hqm1_pos).mpr (by linarith)
      let pt : Fin 4 → ℝ := (1 - lam) • toReal (L.vertex (T.rCone j)) + lam • pt_k
      have hptX : DR L (T.primRay j) pt = lam := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hrX, hkX]; ring
      have hptt : DR L T.tRay pt = 1 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_tRay_purePtR, hkt]; norm_num
      have hptk_val : DR L (T.yRay k) pt = lam * (T.qSec j : ℝ) := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hkj, hkk]; ring
      have hpti_val : DR L (T.yRay i) pt = 0 := by
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hr11, T.toReal_purePt,
          T.DR_yRay_purePtR_ne L hij, hki0 i hij hik]; ring
      have hptx : DR L T.xRay pt = 2 := by
        have h := T.DR_primRay_eq L j pt
        rw [hptX, hxLen1, hp0, hptt, fin3_sum_three hij hkj hik, T.β_self, hβk1,
          hpti_val, hptk_val] at h
        have hdiff : lam * (T.qSec j : ℝ) - lam = 1 := by
          dsimp only [lam]; field_simp [hqm1_ne]
        push_cast at h; linarith
      refine ⟨pt, L.convex_toSet (L.vertex_mem (T.rCone j)) hptkL (by linarith) hlam0 (by ring),
        hptx, hptt, fun v hvj => ?_⟩
      rcases (show v = i ∨ v = k by omega) with hv | hv
      · rw [hv, hpti_val]; exact_mod_cast hCnn i hij
      · rw [hv, hptk_val]
        have hle2 : lam * (T.qSec j : ℝ) ≤ 2 := by
          dsimp only [lam]; rw [one_div_mul_eq_div, div_le_iff₀ hqm1_pos]; linarith
        have hCk2r : (2 : ℝ) ≤ (C k : ℝ) := by exact_mod_cast hCk2
        linarith
    · -- Neither active: contradicts `1 ≤ ∑ β_u C_u`!
      rw [herase, Finset.sum_pair hik, hβi0, hβk0] at hsumβ; omega

/-- **Section 9.3 Eq. `(diagonal)`:** when a collapsed stop at `j` has `qSec j = 1` and
    `β j i = 1` (`CollapsesAt L j i hij`, `¬ SumTwoNarrow L`), the secondary facet `secRay j`
    is a diagonal specifying the third label `k`: `T = 2 - x - t + η_k y_k` with `η_k ≥ 1`.
    Moreover, if `k` also collapses (`|I| = 2`), then `β j k ≥ 2` and `k` costs at most `1`
    at `(2, 1)` on EVERY polytope `M` (on which `j` is ordinary)! -/
theorem collapse_diagonal_of_q1_beta1 (T : TriConfig F) (L : SmoothPolytopeD F)
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hN : ¬ SumTwoNarrow L)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (h11 : InP L (T.purePt L j 1 1)) (hstop1 : T.IsStop1 L j)
    (hcol : T.CollapsesAt L j i hij) (hβnn : ∀ u : Fin 3, 0 ≤ T.β j u)
    (hq1 : T.qSec j = 1) (hβi1 : T.β j i = 1) :
    T.IsDiagonal L k (T.secRay j) (T.ηSec j k) ∧
    (T.CollapsesAt L j k hkj →
      2 ≤ T.β j k ∧
      ∀ M : SmoothPolytopeD F, InP M (T.purePt M j 1 1) →
        ∃ pt ∈ M.toSet, DR M T.xRay pt = 2 ∧ DR M T.tRay pt = 1 ∧
          DR M (T.yRay k) pt ≤ 1 ∧ DR M (T.yRay i) pt = 0) := by
  obtain ⟨hlt1, _, _, hxLen1, hp0, _, hc_col, _, hβ_η⟩ :=
    T.collapse_geometry L (by omega) hc hij h11 hstop1 hcol
  obtain ⟨_, hη_nn⟩ := hβ_η hb hβnn
  have hηi0 : T.ηSec j i = 0 := by unfold ηSec; rw [hq1, hβi1, hc_col i hij hcol]; ring
  have hsec_eq : ∀ p : Fin 4 → ℤ,
      D L (T.secRay j) p = 2 - D L T.xRay p - D L T.tRay p + T.ηSec j k * D L (T.yRay k) p := by
    intro p
    rw [T.D_secRay_eq, hlt1, hq1, T.D_primRay_eq, hxLen1, hp0,
      fin3_sum_three hij hkj hik, fin3_sum_three hij hkj hik]
    simp only [T.β_self, T.cSec0_self, zero_mul, zero_add]
    have h1 : T.cSec0 j i = -T.β j i := by
      have := hc_col i hij hcol; omega
    have h2 : T.ηSec j k = T.β j k + T.cSec0 j k := by unfold ηSec; rw [hq1]; ring
    rw [h1, h2]; ring
  have hηk_pos : 1 ≤ T.ηSec j k := by
    by_contra hlt
    have hηk0 : T.ηSec j k = 0 := by have := hη_nn k; omega
    apply hN
    have hne_x : T.secRay j ≠ T.xRay := fun e => by
      have h := hsec_eq (L.vertex (T.baseCone j))
      rw [e, ← T.coneRays_xIdx j, D_tight, ← T.coneRays_tIdx j, D_tight, hηk0] at h; omega
    have hne_t : T.secRay j ≠ T.tRay := fun e => by
      have h := hsec_eq (L.vertex (T.baseCone j))
      rw [e, ← T.coneRays_xIdx j, D_tight, ← T.coneRays_tIdx j, D_tight, hηk0] at h; omega
    exact sumTwoNarrow_of_three hne_x hne_t T.xRay_ne_tRay fun p => by
      have h := hsec_eq p; rw [hηk0] at h; omega
  refine ⟨⟨hηk_pos, hsec_eq⟩, fun hk_col => ?_⟩
  have hβk2 : 2 ≤ T.β j k := by
    have hck : T.cSec0 j k = -1 := hc_col k hkj hk_col
    unfold ηSec at hηk_pos; rw [hq1, hck] at hηk_pos; omega
  refine ⟨hβk2, fun M hM11 => ?_⟩
  by_cases hM_stop : T.IsStop1 M j
  · by_cases hk_colM : T.CollapsesAt M j k hkj
    · -- `k` collapses on `M` with `β_k ≥ 2`: apply `collapse_capacity` with `C = (0, 1)`!
      let C : Fin 3 → ℤ := fun u => if u = k then 1 else 0
      have hcap := (T.collapse_capacity M hb hc hkj hM11 hM_stop hk_colM hβnn C
        (fun u _ => by dsimp only [C]; split_ifs <;> omega)).mpr
      have herase : Finset.univ.erase j = {i, k} := by
        ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro huj; omega
        · rintro (rfl | rfl); exact hij; exact hkj
      obtain ⟨pt, hptM, hptx, hptt, hpty⟩ := hcap ⟨by
        rw [herase, Finset.sum_pair hik]; simp [C, hik]; omega, by
        rw [herase, Finset.sum_pair hik]; simp [C, hik]; omega⟩
      have hpti0 : DR M (T.yRay i) pt = 0 :=
        le_antisymm (by simpa [C, hik] using hpty i hij) (mem_toSet_iff_DR.mp hptM (T.yRay i))
      exact ⟨pt, hptM, hptx, hptt, by simpa [C] using hpty k hkj, hpti0⟩
    · -- `k` does not collapse on `M` (`m_M ≥ 2`): use `transfer_21_of_noncollapsed`!
      obtain ⟨pt, hptM, hptx, hptt, hptk, hpti⟩ :=
        T.transfer_21_of_noncollapsed M hkj hM_stop (by omega) hk_colM
      exact ⟨pt, hptM, hptx, hptt, hptk, hpti i hij hik⟩
  · -- Not a level-1 stop on `M` (`xLen M j + p j ≥ 2`): pure `(2, 1)` lies in `M`!
    have hge2 : 2 ≤ T.xLen M j + T.p j := by
      have := T.pure_end1_ge_one M hM11; unfold IsStop1 at hM_stop; omega
    refine ⟨T.purePtR M j 2 1, T.pure_interval_t1 M hM11 (by norm_num) (by exact_mod_cast hge2),
      T.DR_xRay_purePtR M j 2 1, T.DR_tRay_purePtR M j 2 1,
      by rw [T.DR_yRay_purePtR_ne M hkj]; norm_num, T.DR_yRay_purePtR_ne M hij 2 1⟩

/-! ### 5. Section 9.4 — Matching Receivers (`match_receivers`) & Corollary `plaincor` -/

/-- A primary facet at a stop of `j` on `L` is a *singleton* specifying `i ≠ j` if `β j i ≥ 1`
    and the third coefficient vanishes (`β j k = 0`). -/
def IsSingleton (T : TriConfig F) (L : SmoothPolytopeD F) (j i : Fin 3) : Prop :=
  i ≠ j ∧ T.IsStop L j ∧ 1 ≤ T.β j i ∧ ∀ k : Fin 3, k ≠ j → k ≠ i → T.β j k = 0

/-- A singleton primary facet at `j` on `L` is *nondiagonal* if `p j ≠ -1` (a pure fan property,
    automatic at level-0 stops of ordinary labels). -/
def IsNondiagSingleton (T : TriConfig F) (L : SmoothPolytopeD F) (j i : Fin 3) : Prop :=
  T.IsSingleton L j i ∧ T.p j ≠ -1

/-- A collapsed unit nondiagonal singleton `x ≤ 1 + y_i` at ordinary `j` on `L`. -/
def IsCollapsedUnitSingleton (T : TriConfig F) (L : SmoothPolytopeD F) (j i : Fin 3)
    (hij : i ≠ j) : Prop :=
  T.IsNondiagSingleton L j i ∧ T.IsStop1 L j ∧ T.CollapsesAt L j i hij ∧ T.β j i = 1

/-- Some ordinary label `j` has a nondiagonal singleton specifying `i` on `P` or `Q`. -/
def HasNondiagSingleton (T : TriConfig F) (P Q : SmoothPolytopeD F) (i : Fin 3) : Prop :=
  ∃ j : Fin 3, T.IsOrdinary P Q j ∧ (T.IsNondiagSingleton P j i ∨ T.IsNondiagSingleton Q j i)

/-- Unit-coefficient double contraction at label `j` on `L`: level-1 stop where both receivers
    collapse with primary coefficient `1`. -/
def IsUnitDoubleContraction (T : TriConfig F) (L : SmoothPolytopeD F) (j : Fin 3) : Prop :=
  T.IsStop1 L j ∧ ∀ (r : Fin 3) (hrj : r ≠ j), T.CollapsesAt L j r hrj ∧ T.β j r = 1

/-- **Section 9.4 Lemma `matchlem` (1):**
    Every nondiagonal singleton at an ordinary label `j` on `L ∈ {P, Q}`:
    1. omits a second ordinary label `k`,
    2. is primary at `k` as well (`primRay k = primRay j`, `p k = p j`, `β k = β j`,
       and `∀ M, xLen M k = xLen M j`). -/
theorem match_receivers_1 (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q)
    {j i k : Fin 3} (hord_j : T.IsOrdinary P Q j) (hkj : k ≠ j) (hki : k ≠ i)
    (hsing : T.IsNondiagSingleton L j i) :
    T.IsOrdinary P Q k ∧
    T.primRay k = T.primRay j ∧
    T.p k = T.p j ∧
    T.β k = T.β j ∧
    (∀ M : SmoothPolytopeD F, T.xLen M k = T.xLen M j) := by
  obtain ⟨⟨hij, hstop, hβi, hβk_all⟩, hp_ne⟩ := hsing
  have hβk0 : T.β j k = 0 := hβk_all k hkj hki
  have hj11 : InP L (T.purePt L j 1 1) := by rcases hL with rfl | rfl; exact hord_j.1; exact hord_j.2
  -- Helper: `primRay j` on `D_k` (i.e. `y_i = 0`).
  have hprim_k : ∀ p : Fin 4 → ℤ, D L (T.yRay i) p = 0 →
      D L (T.primRay j) p = T.xLen L j - D L T.xRay p + T.p j * D L T.tRay p := by
    intro p hpi0
    rw [T.D_primRay_eq, fin3_sum_three hij hkj hki.symm, T.β_self, hβk0, hpi0]; ring
  -- Part A: Prove `T.IsOrdinary P Q k`.
  have hord_k : T.IsOrdinary P Q k := by
    by_contra hsh_k
    have hdj_pos : 1 ≤ T.β k j := T.shared_coeff_ordinary_pos (by omega) hc hsh_k hord_j
    rcases hstop with h0 | h1
    · -- Level-0 stop (`xLen L j = 1`): `primRay j` is tight at `wCone k`, forcing `primRay j = primRay k`,
      -- contradicting `D L (primRay j) (baseCone j) = 1 < 1 + β k j * a_L = D L (primRay k) (baseCone j)`.
      have hxk1 : T.xLen L k = 1 := by
        have hnn := InP.vert L (T.wCone k) (T.primRay j)
        have hwi : D L (T.yRay i) (L.vertex (T.wCone k)) = 0 := by
          rw [← T.coneRays_wYIdx k i hki.symm, D_tight]
        have hwt : D L T.tRay (L.vertex (T.wCone k)) = 0 := by
          rw [← T.coneRays_wTIdx k, D_tight]
        have hwx : D L T.xRay (L.vertex (T.wCone k)) = T.xLen L k := by
          unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx k]
        rw [hprim_k _ hwi, h0, hwx, hwt] at hnn
        have := T.xLen_pos L k; omega
      have hpos_bk : 0 < D L (T.primRay j) (L.vertex (T.baseCone k)) := by
        have hbi : D L (T.yRay i) (L.vertex (T.baseCone k)) = 0 := by
          rw [← T.coneRays_yIdx k i hki.symm, D_tight]
        have hbx : D L T.xRay (L.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_xIdx k, D_tight]
        have hbt : D L T.tRay (L.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_tIdx k, D_tight]
        rw [hprim_k _ hbi, h0, hbx, hbt]; omega
      have hzero_wk : D L (T.primRay j) (L.vertex (T.wCone k)) = 0 := by
        have hwi : D L (T.yRay i) (L.vertex (T.wCone k)) = 0 := by
          rw [← T.coneRays_wYIdx k i hki.symm, D_tight]
        have hwt : D L T.tRay (L.vertex (T.wCone k)) = 0 := by rw [← T.coneRays_wTIdx k, D_tight]
        have hwx : D L T.xRay (L.vertex (T.wCone k)) = 1 := by
          rw [← hxk1]; unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx k]
        rw [hprim_k _ hwi, h0, hwx, hwt]; omega
      have hray_eq : T.primRay j = T.primRay k := eq_oppRay_of_tight_adj hpos_bk hzero_wk
      -- Evaluate both sides at `L.vertex (T.baseCone j)` (`x = t = y_i = y_k = 0, y_j = a_L ≥ 1`).
      have hev1 : D L (T.primRay j) (L.vertex (T.baseCone j)) = 1 := by
        rw [← h0]; exact D_oppRay_eq_edgeLength L (T.baseCone j) (T.xIdx j)
      have hev2 : D L (T.primRay k) (L.vertex (T.baseCone j)) = 1 + T.β k j * T.a L := by
        rw [T.D_primRay_eq, hxk1]
        have hx0 : D L T.xRay (L.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_xIdx j, D_tight]
        have ht0 : D L T.tRay (L.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_tIdx j, D_tight]
        have hyi : D L (T.yRay i) (L.vertex (T.baseCone j)) = 0 := by
          rw [← T.coneRays_yIdx j i hij, D_tight]
        have hyk : D L (T.yRay k) (L.vertex (T.baseCone j)) = 0 := by
          rw [← T.coneRays_yIdx j k hkj, D_tight]
        have hyj : D L (T.yRay j) (L.vertex (T.baseCone j)) = T.a L := by
          have hm := T.mass_sum L (L.vertex (T.baseCone j))
          rw [fin3_sum_three hij hkj hki.symm, hx0, ht0, hyi, hyk] at hm; omega
        rw [hx0, ht0, fin3_sum_three hij hkj hki.symm, hyj, hyi, hyk]; ring
      rw [hray_eq] at hev1
      have ha1 := T.a_pos L
      nlinarith
    · -- Level-1 stop (`xLen L j + p j = 1`, `p j ≠ -1`).
      by_cases hA1 : T.xLen L j = 1
      · -- Same as level-0 stop!
        have hxk1 : T.xLen L k = 1 := by
          have hnn := InP.vert L (T.wCone k) (T.primRay j)
          have hwi : D L (T.yRay i) (L.vertex (T.wCone k)) = 0 := by
            rw [← T.coneRays_wYIdx k i hki.symm, D_tight]
          have hwt : D L T.tRay (L.vertex (T.wCone k)) = 0 := by rw [← T.coneRays_wTIdx k, D_tight]
          have hwx : D L T.xRay (L.vertex (T.wCone k)) = T.xLen L k := by
            unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx k]
          rw [hprim_k _ hwi, hA1, hwx, hwt] at hnn
          have := T.xLen_pos L k; omega
        have hpos_bk : 0 < D L (T.primRay j) (L.vertex (T.baseCone k)) := by
          have hbi : D L (T.yRay i) (L.vertex (T.baseCone k)) = 0 := by
            rw [← T.coneRays_yIdx k i hki.symm, D_tight]
          have hbx : D L T.xRay (L.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_xIdx k, D_tight]
          have hbt : D L T.tRay (L.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_tIdx k, D_tight]
          rw [hprim_k _ hbi, hA1, hbx, hbt]; omega
        have hzero_wk : D L (T.primRay j) (L.vertex (T.wCone k)) = 0 := by
          have hwi : D L (T.yRay i) (L.vertex (T.wCone k)) = 0 := by
            rw [← T.coneRays_wYIdx k i hki.symm, D_tight]
          have hwt : D L T.tRay (L.vertex (T.wCone k)) = 0 := by rw [← T.coneRays_wTIdx k, D_tight]
          have hwx : D L T.xRay (L.vertex (T.wCone k)) = 1 := by
            rw [← hxk1]; unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx k]
          rw [hprim_k _ hwi, hA1, hwx, hwt]; omega
        have hray_eq : T.primRay j = T.primRay k := eq_oppRay_of_tight_adj hpos_bk hzero_wk
        have hev1 : D L (T.primRay j) (L.vertex (T.baseCone j)) = 1 := by
          rw [← hA1]; exact D_oppRay_eq_edgeLength L (T.baseCone j) (T.xIdx j)
        have hev2 : D L (T.primRay k) (L.vertex (T.baseCone j)) = 1 + T.β k j * T.a L := by
          rw [T.D_primRay_eq, hxk1]
          have hx0 : D L T.xRay (L.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_xIdx j, D_tight]
          have ht0 : D L T.tRay (L.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_tIdx j, D_tight]
          have hyi : D L (T.yRay i) (L.vertex (T.baseCone j)) = 0 := by
            rw [← T.coneRays_yIdx j i hij, D_tight]
          have hyk : D L (T.yRay k) (L.vertex (T.baseCone j)) = 0 := by
            rw [← T.coneRays_yIdx j k hkj, D_tight]
          have hyj : D L (T.yRay j) (L.vertex (T.baseCone j)) = T.a L := by
            have hm := T.mass_sum L (L.vertex (T.baseCone j))
            rw [fin3_sum_three hij hkj hki.symm, hx0, ht0, hyi, hyk] at hm; omega
          rw [hx0, ht0, fin3_sum_three hij hkj hki.symm, hyj, hyi, hyk]; ring
        rw [hray_eq] at hev1
        have ha1 := T.a_pos L
        nlinarith
      · -- `3 ≤ xLen L j` and `p j = 1 - xLen L j`: transfer `k → j` to `(0, 2)` at `y_i = 0`!
        have hA3 : 3 ≤ T.xLen L j := by have := T.xLen_pos L j; unfold IsStop1 at h1; omega
        obtain ⟨pt, hptL, hptx, hptt, _, hpti⟩ :=
          T.shared_transfer_le_two (by omega) hc L hsh_k hord_j (x := 0) (t := 2)
            le_rfl (by norm_num) (by norm_num)
        have hpti0 : DR L (T.yRay i) pt = 0 := hpti i hki.symm hij
        have hnn := mem_toSet_iff_DR.mp hptL (T.primRay j)
        rw [T.DR_primRay_eq, hptx, hptt, fin3_sum_three hij hkj hki.symm, T.β_self, hβk0, hpti0] at hnn
        have hp_r : (T.p j : ℝ) = 1 - (T.xLen L j : ℝ) := by
          have : T.p j = 1 - T.xLen L j := by unfold IsStop1 at h1; omega
          exact_mod_cast this
        have hA3r : (3 : ℝ) ≤ (T.xLen L j : ℝ) := by exact_mod_cast hA3
        push_cast at hnn; linarith
  -- Part B: Prove `T.primRay k = T.primRay j` (so `primRay j` is primary at `k`).
  have hk11 : InP L (T.purePt L k 1 1) := by rcases hL with rfl | rfl; exact hord_k.1; exact hord_k.2
  have hprim_eq : T.primRay k = T.primRay j := by
    have hpos_bk : 0 < D L (T.primRay j) (L.vertex (T.baseCone k)) := by
      have hbi : D L (T.yRay i) (L.vertex (T.baseCone k)) = 0 := by
        rw [← T.coneRays_yIdx k i hki.symm, D_tight]
      have hbx : D L T.xRay (L.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_xIdx k, D_tight]
      have hbt : D L T.tRay (L.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_tIdx k, D_tight]
      rw [hprim_k _ hbi, hbx, hbt]; have := T.xLen_pos L j; omega
    have hxk_le : T.xLen L k ≤ T.xLen L j := by
      have hnn := InP.vert L (T.wCone k) (T.primRay j)
      have hwi : D L (T.yRay i) (L.vertex (T.wCone k)) = 0 := by
        rw [← T.coneRays_wYIdx k i hki.symm, D_tight]
      have hwt : D L T.tRay (L.vertex (T.wCone k)) = 0 := by rw [← T.coneRays_wTIdx k, D_tight]
      have hwx : D L T.xRay (L.vertex (T.wCone k)) = T.xLen L k := by
        unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx k]
      rw [hprim_k _ hwi, hwx, hwt] at hnn; omega
    -- Show `T.xLen L k = T.xLen L j`.
    have hxk_eq : T.xLen L k = T.xLen L j := by
      by_cases hA1 : T.xLen L j = 1
      · have := T.xLen_pos L k; omega
      · -- Must be level-1 stop with `3 ≤ xLen L j` and `p j = 1 - xLen L j`.
        have h1 : T.IsStop1 L j := hstop.resolve_left hA1
        have hA3 : 3 ≤ T.xLen L j := by have := T.xLen_pos L j; unfold IsStop1 at h1; omega
        by_contra hne
        have hlt : T.xLen L k < T.xLen L j := by omega
        -- At `wLift L k`, `primRay j ≥ 0` forces `xLen L k + p k = 1` and `primRay j (wLift L k) = 0`.
        obtain ⟨hwk_eq, hwk_in⟩ := T.wLift_eq_purePt L k
        have hwk_i : D L (T.yRay i) (T.wLift L k) = 0 := by
          rw [hwk_eq, T.D_yRay_purePt_ne L hki.symm]
        have hnn_wk := hwk_in (T.primRay j)
        rw [hprim_k _ hwk_i, hwk_eq, T.D_xRay_purePt, T.D_tRay_purePt] at hnn_wk
        have hk_end1 : 1 ≤ T.xLen L k + T.p k := T.pure_end1_ge_one L hk11
        have hk_stop1 : T.xLen L k + T.p k = 1 := by unfold IsStop1 at h1; omega
        have hwk_zero : D L (T.primRay j) (T.wLift L k) = 0 := by
          rw [hprim_k _ hwk_i, hwk_eq, T.D_xRay_purePt, T.D_tRay_purePt]; unfold IsStop1 at h1; omega
        have hwk_pos : D L (T.primRay j) (L.vertex (T.wCone k)) = T.xLen L j - T.xLen L k := by
          have hwi : D L (T.yRay i) (L.vertex (T.wCone k)) = 0 := by
            rw [← T.coneRays_wYIdx k i hki.symm, D_tight]
          have hwt : D L T.tRay (L.vertex (T.wCone k)) = 0 := by rw [← T.coneRays_wTIdx k, D_tight]
          have hwx : D L T.xRay (L.vertex (T.wCone k)) = T.xLen L k := by
            unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx k]
          rw [hprim_k _ hwi, hwx, hwt]; ring
        have hE_pt : E F (T.primRay j) (F.edgeStep (T.wCone k) (T.wTIdx k)) = T.xLen L j - T.xLen L k := by
          unfold wLift at hwk_zero; rw [D_add, hwk_pos] at hwk_zero; omega
        have hrk_val : D L (T.primRay j) (L.vertex (T.rCone k)) =
            (T.xLen L j - T.xLen L k) * (1 - L.edgeLength (T.wCone k) (T.wTIdx k)) := by
          unfold rCone; rw [L.vertex_adj_eq, D_add, hwk_pos, E_smul, hE_pt]; ring
        have hnn_rk := InP.vert L (T.rCone k) (T.primRay j)
        rw [hrk_val] at hnn_rk
        have hlen_rk1 : L.edgeLength (T.wCone k) (T.wTIdx k) = 1 := by
          have := L.edgeLength_pos (T.wCone k) (T.wTIdx k); nlinarith
        have hrk_zero : D L (T.primRay j) (L.vertex (T.rCone k)) = 0 := by
          rw [hrk_val, hlen_rk1]; ring
        have hsec_eq : T.primRay j = T.secRay k := eq_oppRay_of_tight_adj (by omega) hrk_zero
        -- Release `primRay k` at `rCone k`: gives `p_next ∈ L` on `D_k` with `primRay k = 1, primRay j = 0`,
        -- forcing `t = 2` and `x = 2 - xLen L j ≤ -1 < 0`, contradiction!
        obtain ⟨m_Xk, hm_Xk⟩ := F.adj_shares (T.wCone k) (T.wTIdx k) (T.wXIdx k) (T.wXIdx_ne_wTIdx k)
        rw [T.coneRays_wXIdx k] at hm_Xk
        let p_next : Fin 4 → ℤ := L.vertex (T.rCone k) + F.edgeStep (T.rCone k) m_Xk
        have hpnext_in : InP L p_next := inP_iff.mpr (L.first_step_mem (T.rCone k) m_Xk)
        have hpnext_sl : ∀ m : Fin 4, D L (F.coneRays (T.rCone k) m) p_next = if m = m_Xk then 1 else 0 := by
          intro m; dsimp only [p_next]; rw [D_add, D_tight]; dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
        have hpn_Xk : D L (T.primRay k) p_next = 1 := by
          have h1' := hpnext_sl m_Xk; rw [show F.coneRays (T.rCone k) m_Xk = T.primRay k from hm_Xk] at h1'
          simpa using h1'
        have hpn_y : ∀ r : Fin 3, r ≠ k → D L (T.yRay r) p_next = 0 := by
          intro r hrk
          obtain ⟨m, hm⟩ := F.adj_shares (T.wCone k) (T.wTIdx k) (T.wYIdx k r hrk) (T.wTIdx_ne_wYIdx hrk).symm
          rw [T.coneRays_wYIdx k r hrk] at hm
          have h1' := hpnext_sl m; rw [show F.coneRays (T.rCone k) m = T.yRay r from hm] at h1'
          have hne' : m ≠ m_Xk := fun e =>
            oppRay_ne_coneRays F (T.baseCone k) (T.xIdx k) (T.yIdx k r hrk)
              (by rw [T.coneRays_yIdx k r hrk, ← hm, e]; exact hm_Xk)
          simpa [hne'] using h1'
        have hpn_Xj : D L (T.primRay j) p_next = 0 := by
          rw [hsec_eq]
          change D L (F.coneRays (T.rCone k) (oppIdx F (T.wCone k) (T.wTIdx k))) p_next = 0
          rw [hpnext_sl]
          have hne' : oppIdx F (T.wCone k) (T.wTIdx k) ≠ m_Xk := fun e =>
            oppRay_ne_coneRays F (T.wCone k) (T.wTIdx k) (T.wXIdx k)
              (by rw [T.coneRays_wXIdx k, ← hm_Xk, ← e]; rfl)
          simp [hne']
        have heq_k : D L (T.primRay k) p_next = T.xLen L k - D L T.xRay p_next + T.p k * D L T.tRay p_next := by
          rw [T.D_primRay_eq]
          have hsum0 : ∑ r : Fin 3, T.β k r * D L (T.yRay r) p_next = 0 :=
            Finset.sum_eq_zero fun r _ => by
              by_cases hrk : r = k
              · subst hrk; simp
              · rw [hpn_y r hrk, mul_zero]
          rw [hsum0, add_zero]
        have heq_j := hprim_k p_next (hpn_y i hki.symm)
        rw [hpn_Xk] at heq_k; rw [hpn_Xj] at heq_j
        have hdiff : (T.xLen L j - T.xLen L k) * (D L T.tRay p_next - 1) = 1 := by
          unfold IsStop1 at h1; nlinarith
        have hdt_ge2 : D L T.tRay p_next = 2 := by
          have hpos_d : 1 ≤ T.xLen L j - T.xLen L k := by omega
          have hdt_pos : 1 ≤ D L T.tRay p_next - 1 := by nlinarith
          have hdt_le1 : D L T.tRay p_next - 1 ≤ 1 := by nlinarith
          omega
        have hx_nn := hpnext_in T.xRay
        unfold IsStop1 at h1; rw [hdt_ge2] at heq_j; nlinarith
    have hzero_wk : D L (T.primRay j) (L.vertex (T.wCone k)) = 0 := by
      have hwi : D L (T.yRay i) (L.vertex (T.wCone k)) = 0 := by
        rw [← T.coneRays_wYIdx k i hki.symm, D_tight]
      have hwt : D L T.tRay (L.vertex (T.wCone k)) = 0 := by rw [← T.coneRays_wTIdx k, D_tight]
      have hwx : D L T.xRay (L.vertex (T.wCone k)) = T.xLen L k := by
        unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx k]
      rw [hprim_k _ hwi, hwx, hwt, hxk_eq]; ring
    exact (eq_oppRay_of_tight_adj hpos_bk hzero_wk).symm
  -- Part C: Deduce `xLen M k = xLen M j`, `p k = p j`, and `β k = β j` on all `M`!
  have hxLen_all : ∀ M : SmoothPolytopeD F, T.xLen M k = T.xLen M j := fun M => by
    have h1 : D M (T.primRay k) (M.vertex (T.baseCone k)) = T.xLen M k :=
      D_oppRay_eq_edgeLength M (T.baseCone k) (T.xIdx k)
    rw [hprim_eq, T.D_primRay_eq] at h1
    have hbx : D M T.xRay (M.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_xIdx k, D_tight]
    have hbt : D M T.tRay (M.vertex (T.baseCone k)) = 0 := by rw [← T.coneRays_tIdx k, D_tight]
    have hbi : D M (T.yRay i) (M.vertex (T.baseCone k)) = 0 := by
      rw [← T.coneRays_yIdx k i hki.symm, D_tight]
    have hbj : D M (T.yRay j) (M.vertex (T.baseCone k)) = 0 := by
      rw [← T.coneRays_yIdx k j hkj.symm, D_tight]
    rw [hbx, hbt, fin3_sum_three hij hkj hki.symm, T.β_self, hβk0, hbi, hbj] at h1; omega
  have hp_eq : T.p k = T.p j := by
    have h1 := T.D_primRay_eq L k (T.purePt L k 0 1)
    rw [hprim_eq, T.D_primRay_eq, hxLen_all L, T.D_xRay_purePt, T.D_tRay_purePt] at h1
    have hsum1 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L k 0 1) = 0 := by
      rw [fin3_sum_three hij hkj hki.symm, T.β_self, hβk0, T.D_yRay_purePt_ne L hki.symm]; ring
    have hsum2 : ∑ r : Fin 3, T.β k r * D L (T.yRay r) (T.purePt L k 0 1) = 0 := by
      rw [fin3_sum_three hij hkj hki.symm, T.β_self, T.D_yRay_purePt_ne L hkj.symm,
        T.D_yRay_purePt_ne L hki.symm]; ring
    rw [hsum1, hsum2] at h1; omega
  have hβ_eq : T.β k = T.β j := by
    funext r
    by_cases hrk : r = k
    · subst hrk; rw [T.β_self, hβk0]
    · let p := L.vertex (T.baseCone k) + F.edgeStep (T.baseCone k) (T.yIdx k r hrk)
      have hsl : ∀ m : Fin 4, D L (F.coneRays (T.baseCone k) m) p = if m = T.yIdx k r hrk then 1 else 0 := by
        intro m; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hpx : D L T.xRay p = 0 := by rw [← T.coneRays_xIdx k, hsl]; simp [T.xIdx_ne_yIdx hrk]
      have hpt : D L T.tRay p = 0 := by rw [← T.coneRays_tIdx k, hsl]; simp [T.tIdx_ne_yIdx hrk]
      have hpy : ∀ u : Fin 3, u ≠ k → D L (T.yRay u) p = if u = r then 1 else 0 := by
        intro u huk; rw [← T.coneRays_yIdx k u huk, hsl]
        by_cases hur : u = r
        · subst hur; simp
        · simp [hur, T.yIdx_ne_yIdx huk hrk hur]
      have h1 := T.D_primRay_eq L k p
      rw [hprim_eq, T.D_primRay_eq, hxLen_all L, hpx, hpt] at h1
      have hsum_k : ∑ u : Fin 3, T.β k u * D L (T.yRay u) p = T.β k r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hpy r hrk]
        simp only [↓reduceIte, mul_one]
        have hrest : ∑ u ∈ Finset.univ.erase r, T.β k u * D L (T.yRay u) p = 0 :=
          Finset.sum_eq_zero fun u hu => by
            by_cases huk : u = k
            · subst huk; simp
            · rw [hpy u huk]; simp [(Finset.mem_erase.mp hu).1]
        linarith
      have hsum_j : ∑ u : Fin 3, T.β j u * D L (T.yRay u) p = T.β j r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hpy r hrk]
        simp only [↓reduceIte, mul_one]
        have hrest : ∑ u ∈ Finset.univ.erase r, T.β j u * D L (T.yRay u) p = 0 :=
          Finset.sum_eq_zero fun u hu => by
            by_cases huk : u = k
            · subst huk; rw [hβk0, zero_mul]
            · rw [hpy u huk]; simp [(Finset.mem_erase.mp hu).1]
        linarith
      rw [hsum_k, hsum_j] at h1; omega
  exact ⟨hord_k, hprim_eq, hp_eq, hβ_eq, hxLen_all⟩

/-- **Section 9.4 Lemma `matchlem` (1), Uniqueness & Shared-Receiver Corollary:**
    1. Across BOTH sides `P` and `Q`, every nondiagonal singleton specifies the EXACT SAME receiver.
    2. If any label `s` is shared, then any nondiagonal singleton MUST specify `s` (and `s` is
       the unique shared label). -/
theorem match_receivers_1_unique (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) :
    (∀ i₁ i₂ : Fin 3, T.HasNondiagSingleton P Q i₁ → T.HasNondiagSingleton P Q i₂ → i₁ = i₂) ∧
    (∀ i s : Fin 3, T.HasNondiagSingleton P Q i → T.IsShared P Q s → s = i) := by
  have h1 : ∀ {i : Fin 3}, T.HasNondiagSingleton P Q i →
      ∀ u : Fin 3, u ≠ i → T.IsOrdinary P Q u ∧ 1 ≤ T.β u i ∧
        ∀ v : Fin 3, v ≠ u → v ≠ i → T.β u v = 0 := by
    intro i ⟨j, hj_ord, hj_sing⟩ u hui
    have hL_sing : ∃ L : SmoothPolytopeD F, (L = P ∨ L = Q) ∧ T.IsNondiagSingleton L j i := by
      rcases hj_sing with hP | hQ
      · exact ⟨P, Or.inl rfl, hP⟩
      · exact ⟨Q, Or.inr rfl, hQ⟩
    obtain ⟨L, hL, hsing⟩ := hL_sing
    have hij := hsing.1.1
    by_cases huj : u = j
    · subst huj; exact ⟨hj_ord, hsing.1.2.2.1, hsing.1.2.2.2⟩
    · obtain ⟨hord_u, _, _, hβ_eq, _⟩ := T.match_receivers_1 hb hc hL hj_ord huj hui hsing
      refine ⟨hord_u, ?_, fun v hvu hvi => ?_⟩
      · rw [hβ_eq]; exact hsing.1.2.2.1
      · rw [hβ_eq]
        by_cases hvj : v = j
        · subst hvj; simp
        · exact hsing.1.2.2.2 v hvj hvi
  constructor
  · intro i₁ i₂ hs₁ hs₂
    by_contra hne
    obtain ⟨u, hu2, hu1, _⟩ := fin3_third hne
    have hA := h1 hs₁ u hu1
    have hB := h1 hs₂ u hu2
    have h0 := hA.2.2 i₂ hu2.symm (Ne.symm hne)
    have hge1 := hB.2.1
    omega
  · intro i s hs hsh
    by_contra hne
    exact hsh (h1 hs s hne).1

/-- **Structural characterization of a diagonal omitting an ordinary label `l`:**
    On any `L` where `InP L (purePt L l 1 1)`, if `IsDiagonal L s g γ` (`s ≠ l`), then either:
    - Case A: `xLen L l = 2 ∧ p l = -1 ∧ g = primRay l ∧ β l s = γ ∧ β l m = 0`, or
    - Case B: `xLen L l = 1 ∧ p l = 0 ∧ L.edgeLength (wCone l) (wTIdx l) = 1 ∧ g = secRay l`. -/
lemma diagonal_char_at_ordinary (T : TriConfig F) (L : SmoothPolytopeD F)
    {l s : Fin 3} (hsl : s ≠ l) (hl11 : InP L (T.purePt L l 1 1))
    {g : F.RayIdx} {γ : ℤ} (hdiag : T.IsDiagonal L s g γ) :
    (T.xLen L l = 2 ∧ T.p l = -1 ∧ g = T.primRay l ∧ T.β l s = γ ∧
      ∀ m : Fin 3, m ≠ l → m ≠ s → T.β l m = 0) ∨
    (T.xLen L l = 1 ∧ T.p l = 0 ∧ L.edgeLength (T.wCone l) (T.wTIdx l) = 1 ∧ g = T.secRay l) := by
  have hx_le2 : T.xLen L l ≤ 2 := by
    have hnn := InP.vert L (T.wCone l) g
    rw [hdiag.2] at hnn
    have hwx : D L T.xRay (L.vertex (T.wCone l)) = T.xLen L l := by
      unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx l]
    have hwt : D L T.tRay (L.vertex (T.wCone l)) = 0 := by rw [← T.coneRays_wTIdx l, D_tight]
    have hws : D L (T.yRay s) (L.vertex (T.wCone l)) = 0 := by
      rw [← T.coneRays_wYIdx l s hsl, D_tight]
    rw [hwx, hwt, hws] at hnn; omega
  have hx_pos := T.xLen_pos L l
  by_cases hx2 : T.xLen L l = 2
  · left
    have hg_pos : 0 < D L g (L.vertex (T.baseCone l)) := by
      rw [hdiag.2, ← T.coneRays_xIdx l, D_tight, ← T.coneRays_tIdx l, D_tight,
        ← T.coneRays_yIdx l s hsl, D_tight]; omega
    have hg_zero : D L g (L.vertex (T.wCone l)) = 0 := by
      rw [hdiag.2]
      have hwx : D L T.xRay (L.vertex (T.wCone l)) = 2 := by
        rw [← hx2]; unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx l]
      have hwt : D L T.tRay (L.vertex (T.wCone l)) = 0 := by rw [← T.coneRays_wTIdx l, D_tight]
      have hws : D L (T.yRay s) (L.vertex (T.wCone l)) = 0 := by
        rw [← T.coneRays_wYIdx l s hsl, D_tight]
      rw [hwx, hwt, hws]; ring
    have hg_eq : g = T.primRay l := eq_oppRay_of_tight_adj hg_pos hg_zero
    have hp_m1 : T.p l = -1 := by
      have h1 := hdiag.2 (T.purePt L l 0 1)
      rw [hg_eq, T.D_primRay_eq, hx2, T.D_xRay_purePt, T.D_tRay_purePt,
        T.D_yRay_purePt_ne L hsl] at h1
      have hsum0 : ∑ r : Fin 3, T.β l r * D L (T.yRay r) (T.purePt L l 0 1) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrl : r = l
          · subst hrl; simp
          · rw [T.D_yRay_purePt_ne L hrl, mul_zero]
      rw [hsum0] at h1; omega
    have hβ_eval : ∀ r : Fin 3, ∀ hrl : r ≠ l, T.β l r = if r = s then γ else 0 := by
      intro r hrl
      let p := L.vertex (T.baseCone l) + F.edgeStep (T.baseCone l) (T.yIdx l r hrl)
      have hsl_p : ∀ m : Fin 4, D L (F.coneRays (T.baseCone l) m) p = if m = T.yIdx l r hrl then 1 else 0 := by
        intro m; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hpx : D L T.xRay p = 0 := by rw [← T.coneRays_xIdx l, hsl_p]; simp [T.xIdx_ne_yIdx hrl]
      have hpt : D L T.tRay p = 0 := by rw [← T.coneRays_tIdx l, hsl_p]; simp [T.tIdx_ne_yIdx hrl]
      have hpy : ∀ u : Fin 3, u ≠ l → D L (T.yRay u) p = if u = r then 1 else 0 := by
        intro u hul; rw [← T.coneRays_yIdx l u hul, hsl_p]
        by_cases hur : u = r
        · subst hur; simp
        · simp [hur, T.yIdx_ne_yIdx hul hrl hur]
      have h1 := hdiag.2 p
      rw [hg_eq, T.D_primRay_eq, hx2, hpx, hpt, hpy s hsl] at h1
      have hsum_l : ∑ u : Fin 3, T.β l u * D L (T.yRay u) p = T.β l r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hpy r hrl]
        simp only [↓reduceIte, mul_one]
        have hrest : ∑ u ∈ Finset.univ.erase r, T.β l u * D L (T.yRay u) p = 0 :=
          Finset.sum_eq_zero fun u hu => by
            by_cases hul : u = l
            · subst hul; simp
            · rw [hpy u hul]; simp [(Finset.mem_erase.mp hu).1]
        linarith
      rw [hsum_l] at h1
      by_cases hrs : r = s
      · subst hrs; simp at h1 ⊢; omega
      · have hsr : s ≠ r := Ne.symm hrs; simp [hrs, hsr] at h1 ⊢; omega
    exact ⟨hx2, hp_m1, hg_eq, by simpa using hβ_eval s hsl,
      fun m hml hms => by simpa [hms] using hβ_eval m hml⟩
  · right
    have hx1 : T.xLen L l = 1 := by omega
    have hp_ge : 0 ≤ T.p l := by have := T.pure_end1_ge_one L hl11; omega
    obtain ⟨hwl_eq, hwl_in⟩ := T.wLift_eq_purePt L l
    have hp_le : T.p l ≤ 0 := by
      have hnn := hwl_in g
      rw [hdiag.2, hwl_eq, T.D_xRay_purePt, T.D_tRay_purePt, T.D_yRay_purePt_ne L hsl, hx1] at hnn
      omega
    have hp0 : T.p l = 0 := le_antisymm hp_le hp_ge
    have hg_w : D L g (L.vertex (T.wCone l)) = 1 := by
      rw [hdiag.2]
      have hwx : D L T.xRay (L.vertex (T.wCone l)) = 1 := by
        rw [← hx1]; unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_xIdx l]
      have hwt : D L T.tRay (L.vertex (T.wCone l)) = 0 := by rw [← T.coneRays_wTIdx l, D_tight]
      have hws : D L (T.yRay s) (L.vertex (T.wCone l)) = 0 := by
        rw [← T.coneRays_wYIdx l s hsl, D_tight]
      rw [hwx, hwt, hws]; ring
    have hg_lift : D L g (T.wLift L l) = 0 := by
      rw [hdiag.2, hwl_eq, T.D_xRay_purePt, T.D_tRay_purePt, T.D_yRay_purePt_ne L hsl, hx1, hp0]; ring
    have hE_gt : E F g (F.edgeStep (T.wCone l) (T.wTIdx l)) = 1 := by
      unfold wLift at hg_lift; rw [D_add, hg_w] at hg_lift; omega
    have hg_r : D L g (L.vertex (T.rCone l)) = 1 - L.edgeLength (T.wCone l) (T.wTIdx l) := by
      unfold rCone; rw [L.vertex_adj_eq, D_add, hg_w, E_smul, hE_gt]; ring
    have hnn_r := InP.vert L (T.rCone l) g
    rw [hg_r] at hnn_r
    have hlen1 : L.edgeLength (T.wCone l) (T.wTIdx l) = 1 := by
      have := L.edgeLength_pos (T.wCone l) (T.wTIdx l); omega
    have hg_r0 : D L g (L.vertex (T.rCone l)) = 0 := by rw [hg_r, hlen1]; ring
    exact ⟨hx1, hp0, hlen1, eq_oppRay_of_tight_adj (by omega) hg_r0⟩

/-- **Section 9.4 Lemma `matchlem` (2):**
    At a fixed ordinary label `l`, all diagonals on `P` or `Q` specifying a label `≠ l`
    are the EXACT SAME ray `g₁ = g₂` and specify the EXACT SAME label `s₁ = s₂` with `γ₁ = γ₂`! -/
theorem match_receivers_2 (T : TriConfig F) {P Q : SmoothPolytopeD F}
    {L₁ L₂ : SmoothPolytopeD F} (hL₁ : L₁ = P ∨ L₁ = Q) (hL₂ : L₂ = P ∨ L₂ = Q)
    {l s₁ s₂ : Fin 3} (hord_l : T.IsOrdinary P Q l) (hs₁ : s₁ ≠ l) (hs₂ : s₂ ≠ l)
    {g₁ g₂ : F.RayIdx} {γ₁ γ₂ : ℤ}
    (hd₁ : T.IsDiagonal L₁ s₁ g₁ γ₁) (hd₂ : T.IsDiagonal L₂ s₂ g₂ γ₂) :
    g₁ = g₂ ∧ s₁ = s₂ ∧ γ₁ = γ₂ := by
  have hl1 : InP L₁ (T.purePt L₁ l 1 1) := by rcases hL₁ with rfl | rfl; exact hord_l.1; exact hord_l.2
  have hl2 : InP L₂ (T.purePt L₂ l 1 1) := by rcases hL₂ with rfl | rfl; exact hord_l.1; exact hord_l.2
  have hg_eq : g₁ = g₂ := by
    rcases T.diagonal_char_at_ordinary L₁ hs₁ hl1 hd₁ with ⟨_, hp1, hg1, _, _⟩ | ⟨_, hp1, _, hg1⟩ <;>
    rcases T.diagonal_char_at_ordinary L₂ hs₂ hl2 hd₂ with ⟨_, hp2, hg2, _, _⟩ | ⟨_, hp2, _, hg2⟩
    · rw [hg1, hg2]
    · omega
    · omega
    · rw [hg1, hg2]
  -- Compare `-E F g₁ (e_{baseCone l, yIdx l s₁})` on `L₁` (`= γ₁ ≥ 1`) and `L₂` (`= if s₁ = s₂ then γ₂ else 0`).
  have hE_diag : ∀ (M : SmoothPolytopeD F) (s : Fin 3) (g : F.RayIdx) (γ : ℤ),
      T.IsDiagonal M s g γ → s ≠ l →
      -E F g (F.edgeStep (T.baseCone l) (T.yIdx l s₁ hs₁)) = if s₁ = s then γ else 0 := by
    intro M s g γ hd hsl
    let p := M.vertex (T.baseCone l) + F.edgeStep (T.baseCone l) (T.yIdx l s₁ hs₁)
    have h1 := hd.2 p
    have h0 := hd.2 (M.vertex (T.baseCone l))
    have hsl_p : ∀ m : Fin 4, D M (F.coneRays (T.baseCone l) m) p = if m = T.yIdx l s₁ hs₁ then 1 else 0 := by
      intro m; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hpx : D M T.xRay p = 0 := by rw [← T.coneRays_xIdx l, hsl_p]; simp [T.xIdx_ne_yIdx hs₁]
    have hpt : D M T.tRay p = 0 := by rw [← T.coneRays_tIdx l, hsl_p]; simp [T.tIdx_ne_yIdx hs₁]
    have hps : D M (T.yRay s) p = if s = s₁ then 1 else 0 := by
      rw [← T.coneRays_yIdx l s hsl, hsl_p]
      by_cases hss : s = s₁
      · subst hss; simp
      · simp [hss, T.yIdx_ne_yIdx hsl hs₁ hss]
    have h0x : D M T.xRay (M.vertex (T.baseCone l)) = 0 := by rw [← T.coneRays_xIdx l, D_tight]
    have h0t : D M T.tRay (M.vertex (T.baseCone l)) = 0 := by rw [← T.coneRays_tIdx l, D_tight]
    have h0s : D M (T.yRay s) (M.vertex (T.baseCone l)) = 0 := by rw [← T.coneRays_yIdx l s hsl, D_tight]
    dsimp only [p] at h1; rw [D_add] at h1
    rw [h0x, h0t, h0s] at h0; rw [hpx, hpt, hps] at h1
    by_cases hss : s₁ = s
    · subst hss; simp at h1 ⊢; omega
    · have hss' : s ≠ s₁ := Ne.symm hss; simp [hss, hss'] at h1 ⊢; omega
  have hE1 := hE_diag L₁ s₁ g₁ γ₁ hd₁ hs₁
  have hE2 := hE_diag L₂ s₂ g₂ γ₂ hd₂ hs₂
  rw [← hg_eq] at hE2
  simp at hE1
  rw [hE1] at hE2
  have hγ1 := hd₁.1
  by_cases hss : s₁ = s₂
  · simp [hss] at hE2; exact ⟨hg_eq, hss, hE2⟩
  · simp [hss] at hE2; omega

/-- **Section 9.4 Lemma `matchlem` (3):**
    Suppose a diagonal on `L ∈ {P, Q}` specifies `s ≠ l` (`l` ordinary, `m` third label). Then:
    1. For ANY `M ∈ {P, Q}` where `l` has a level-1 stop with BOTH `1 ≤ β l s` and `1 ≤ β l m`,
       `s` costs at most `1` at `(2, 1)` on `M` (`∃ pt ∈ M.toSet, x = 2 ∧ t = 1 ∧ y_s ≤ 1 ∧ y_m = 0`).
    2. If `l` has a nondiagonal singleton specifying `m` on `M ∈ {P, Q}`, then on the witnessing
       side `L`, it is a collapsed unit singleton `x ≤ 1 + y_m` (`IsCollapsedUnitSingleton L l m`). -/
theorem match_receivers_3 (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hzero : T.c = 0 → ∀ r : Fin 3, T.IsOrdinary P Q r)
    {L M : SmoothPolytopeD F} (hL : L = P ∨ L = Q) (hM : M = P ∨ M = Q)
    {l s m : Fin 3} (hord_l : T.IsOrdinary P Q l) (hsl : s ≠ l) (hml : m ≠ l) (hms : m ≠ s)
    {g : F.RayIdx} {γ : ℤ} (hdiag : T.IsDiagonal L s g γ) :
    ((T.IsStop1 M l ∧ 1 ≤ T.β l s ∧ 1 ≤ T.β l m) →
      ∃ pt ∈ M.toSet, DR M T.xRay pt = 2 ∧ DR M T.tRay pt = 1 ∧
        DR M (T.yRay s) pt ≤ 1 ∧ DR M (T.yRay m) pt = 0) ∧
    (T.IsNondiagSingleton M l m → T.IsCollapsedUnitSingleton L l m hml) := by
  have hlL : InP L (T.purePt L l 1 1) := by rcases hL with rfl | rfl; exact hord_l.1; exact hord_l.2
  have hlM : InP M (T.purePt M l 1 1) := by rcases hM with rfl | rfl; exact hord_l.1; exact hord_l.2
  constructor
  · rintro ⟨hMstop1, hβs1, hβm1⟩
    rcases T.diagonal_char_at_ordinary L hsl hlL hdiag with ⟨_, _, _, _, hβm0⟩ | ⟨hx1, hp0, hlen1, hg_sec⟩
    · have := hβm0 m hml hms; omega
    · by_cases hs_colM : T.CollapsesAt M l s hsl
      · -- `s` collapses on `M` ⇒ `cSec0 l s = -1`, and comparing `secRay l = g` gives `q = 1, β l s = 1 + γ ≥ 2`!
        have hray_s := ((T.collapsesAt_iff_fan M hsl).mp hs_colM).2
        have hcs_m1 : T.cSec0 l s = -1 := (T.collapse_ray_edgeLength_eq hsl hray_s).1
        -- Compute `qSec l = 1` by evaluating `D L g` at `baseCone l` (`x = t = y_s = y_m = 0`).
        have hq1 : T.qSec l = 1 := by
          have h1 := hdiag.2 (L.vertex (T.baseCone l))
          rw [hg_sec, T.D_secRay_eq, hlen1, T.D_primRay_eq, hx1, hp0] at h1
          have hbx : D L T.xRay (L.vertex (T.baseCone l)) = 0 := by rw [← T.coneRays_xIdx l, D_tight]
          have hbt : D L T.tRay (L.vertex (T.baseCone l)) = 0 := by rw [← T.coneRays_tIdx l, D_tight]
          have hbs : D L (T.yRay s) (L.vertex (T.baseCone l)) = 0 := by
            rw [← T.coneRays_yIdx l s hsl, D_tight]
          have hbm : D L (T.yRay m) (L.vertex (T.baseCone l)) = 0 := by
            rw [← T.coneRays_yIdx l m hml, D_tight]
          rw [hbx, hbt, hbs, fin3_sum_three hsl hml hms.symm, fin3_sum_three hsl hml hms.symm,
            T.β_self, T.cSec0_self, hbs, hbm] at h1; omega
        -- Compute `β l s = 1 + γ` by evaluating `D L g` at `L.vertex (baseCone l) + e_{l, s}`.
        have hβs2 : 2 ≤ T.β l s := by
          let p := L.vertex (T.baseCone l) + F.edgeStep (T.baseCone l) (T.yIdx l s hsl)
          have hsl_p : ∀ k : Fin 4, D L (F.coneRays (T.baseCone l) k) p = if k = T.yIdx l s hsl then 1 else 0 := by
            intro k; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
            rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
          have hpx : D L T.xRay p = 0 := by rw [← T.coneRays_xIdx l, hsl_p]; simp [T.xIdx_ne_yIdx hsl]
          have hpt : D L T.tRay p = 0 := by rw [← T.coneRays_tIdx l, hsl_p]; simp [T.tIdx_ne_yIdx hsl]
          have hps : D L (T.yRay s) p = 1 := by rw [← T.coneRays_yIdx l s hsl, hsl_p]; simp
          have hpm : D L (T.yRay m) p = 0 := by
            rw [← T.coneRays_yIdx l m hml, hsl_p]; simp [T.yIdx_ne_yIdx hml hsl hms]
          have h1 := hdiag.2 p
          rw [hg_sec, T.D_secRay_eq, hlen1, hq1, T.D_primRay_eq, hx1, hp0, hpx, hpt,
            fin3_sum_three hsl hml hms.symm, fin3_sum_three hsl hml hms.symm,
            T.β_self, T.cSec0_self, hps, hpm, hcs_m1] at h1
          have hγ1 := hdiag.1; omega
        -- Apply `collapse_capacity` on `M` with `C = (1 on s, 0 on m)`!
        have hβnn := T.primary_beta_nonneg hb hc hzero hM hord_l (Or.inr hMstop1)
        let C : Fin 3 → ℤ := fun u => if u = s then 1 else 0
        have hcap := (T.collapse_capacity M hb hc hsl hlM hMstop1 hs_colM hβnn C
          (fun u _ => by dsimp only [C]; split_ifs <;> omega)).mpr
        have herase : Finset.univ.erase l = {s, m} := by
          ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hul; omega
          · rintro (rfl | rfl); exact hsl; exact hml
        have hηs : T.ηSec l s = T.β l s - 1 := by unfold ηSec; rw [hq1, hcs_m1]; ring
        obtain ⟨pt, hptM, hptx, hptt, hpty⟩ := hcap ⟨by
          rw [herase, Finset.sum_pair hms.symm]; simp [C, hms]; omega, by
          rw [herase, Finset.sum_pair hms.symm]; simp [C, hms, hηs, hq1]; omega⟩
        have hptm0 : DR M (T.yRay m) pt = 0 :=
          le_antisymm (by simpa [C, hms] using hpty m hml) (mem_toSet_iff_DR.mp hptM (T.yRay m))
        exact ⟨pt, hptM, hptx, hptt, by simpa [C] using hpty s hsl, hptm0⟩
      · -- `s` does not collapse on `M`: use `transfer_21_of_noncollapsed`!
        obtain ⟨pt, hptM, hptx, hptt, hpts, hptm⟩ :=
          T.transfer_21_of_noncollapsed M hsl hMstop1 hβs1 hs_colM
        exact ⟨pt, hptM, hptx, hptt, hpts, hptm m hml hms⟩
  · -- Part (2): Nondiagonal singleton specifying `m ≠ s` at `l` ⇒ collapsed unit singleton on `L`.
    rintro ⟨⟨_, _, hβm1, hβs_all⟩, hp_ne⟩
    have hβs0 : T.β l s = 0 := hβs_all s hsl hms.symm
    rcases T.diagonal_char_at_ordinary L hsl hlL hdiag with ⟨_, hp_m1, _, _, _⟩ | ⟨hx1, hp0, hlen1, _⟩
    · exact False.elim (hp_ne hp_m1)
    · -- Release `y_m` at `wCone l`: gives `p_m ∈ L` with `t = 0, y_s = 0, y_m = 1, x = 1 + β l m`.
      let p_m : Fin 4 → ℤ := L.vertex (T.wCone l) + F.edgeStep (T.wCone l) (T.wYIdx l m hml)
      have hpm_in : InP L p_m := inP_iff.mpr (L.first_step_mem (T.wCone l) (T.wYIdx l m hml))
      have hpm_sl : ∀ k : Fin 4, D L (F.coneRays (T.wCone l) k) p_m = if k = T.wYIdx l m hml then 1 else 0 := by
        intro k; dsimp only [p_m]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hpm_m : D L (T.yRay m) p_m = 1 := by rw [← T.coneRays_wYIdx l m hml, hpm_sl]; simp
      have hpm_t : D L T.tRay p_m = 0 := by rw [← T.coneRays_wTIdx l, hpm_sl]; simp [T.wTIdx_ne_wYIdx hml]
      have hpm_X : D L (T.primRay l) p_m = 0 := by rw [← T.coneRays_wXIdx l, hpm_sl]; simp [T.wXIdx_ne_wYIdx hml]
      have hpm_s : D L (T.yRay s) p_m = 0 := by
        rw [← T.coneRays_wYIdx l s hsl, hpm_sl]; simp [T.wYIdx_ne_wYIdx hsl hml hms.symm]
      have hpm_x : D L T.xRay p_m = 1 + T.β l m := by
        have h := T.D_primRay_eq L l p_m
        rw [hpm_X, hx1, hp0, hpm_t, fin3_sum_three hsl hml hms.symm, T.β_self, hβs0, hpm_m] at h
        omega
      have hβm_eq1 : T.β l m = 1 := by
        have hnn := hpm_in g; rw [hdiag.2, hpm_x, hpm_t, hpm_s] at hnn; omega
      -- Test `wYLift L l m hml` in `g ≥ 0` ⇒ `y_m = 0` ⇒ `CollapsesAt L l m hml`!
      have hm_col : T.CollapsesAt L l m hml := by
        rw [T.collapsesAt_iff_y_zero L hml]
        obtain ⟨hin_yl, hyl_t, hyl_X, hyl_other, _⟩ := T.wYLift_slacks L hml
        have hyl_s : D L (T.yRay s) (T.wYLift L l m hml) = 0 := hyl_other s hsl hms.symm
        have hyl_x : D L T.xRay (T.wYLift L l m hml) = 1 + D L (T.yRay m) (T.wYLift L l m hml) := by
          have h := T.D_primRay_eq L l (T.wYLift L l m hml)
          rw [hyl_X, hx1, hp0, hyl_t, fin3_sum_three hsl hml hms.symm, T.β_self, hβs0, hβm_eq1] at h
          omega
        have hnn := hin_yl g
        rw [hdiag.2, hyl_x, hyl_t, hyl_s] at hnn
        have hym_nn := hin_yl (T.yRay m)
        omega
      exact ⟨⟨⟨hml, Or.inr (by unfold IsStop1; omega), hβm1, hβs_all⟩, hp_ne⟩,
        by unfold IsStop1; omega, hm_col, hβm_eq1⟩

/-- **Section 9.4 — Corollary `plaincor` (`plain_basis_ordinary_check`):**
    Under the hypotheses of Lemma `matchlem`, fix an ordinary starting label `l` having no starting
    unit-coefficient double contraction on either `P` or `Q`, and assume no collapsed unit
    nondiagonal singleton `x ≤ 1 + y_r` (`r ≠ l`) occurs at any ordinary label on `P` or `Q`.
    Then there exists a receiver `s ≠ l` (with third label `m`) such that:
    1. Any diagonal on `P` or `Q` specifying a label `≠ l` specifies `s` (in particular, `¬ HasDiagonal L m`).
    2. For every `L ∈ {P, Q}` and every ordinary label `j ∈ {l, s, m}`:
       - At `(2, 0)`, any vector with `Y l ≥ 1, Y s ≥ 1` has a transfer at `j`.
       - At `(2, 1)`, any integral vector `Y` with `Y s = 1`, `Y m ∈ {0, 1}`, `Y l ≥ 3 - Y m`,
         and `Y j ≥ 1` has a real transfer `pt ∈ L.toSet` with `y_r(pt) ≤ Y r` for all `r ≠ j`. -/
theorem plain_basis_ordinary_check (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hzero : T.c = 0 → ∀ r : Fin 3, T.IsOrdinary P Q r)
    (hmaxP : T.MaxXAtT0GeTwo P) (hmaxQ : T.MaxXAtT0GeTwo Q)
    (hno2tP : ¬ TwoPlanes4D P T.tRay) (hno2tQ : ¬ TwoPlanes4D Q T.tRay)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    {l : Fin 3} (hord_l : T.IsOrdinary P Q l)
    (hno_dc : ¬ T.IsUnitDoubleContraction P l ∧ ¬ T.IsUnitDoubleContraction Q l)
    (hno_cus : ∀ (r : Fin 3), r ≠ l → ∀ (j : Fin 3), T.IsOrdinary P Q j → ∀ (hrj : r ≠ j),
      ¬ T.IsCollapsedUnitSingleton P j r hrj ∧ ¬ T.IsCollapsedUnitSingleton Q j r hrj) :
    ∃ (s m : Fin 3), s ≠ l ∧ m ≠ l ∧ m ≠ s ∧
      (∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ T.HasDiagonal L m) ∧
      (∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ∀ j : Fin 3, T.IsOrdinary P Q j →
        (∀ Y : Fin 3 → ℤ, (∀ r, 0 ≤ Y r) → 1 ≤ Y l → 1 ≤ Y s →
          ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 0 ∧
            ∀ r : Fin 3, r ≠ j → DR L (T.yRay r) pt ≤ (Y r : ℝ)) ∧
        (∀ Y : Fin 3 → ℤ, (∀ r, 0 ≤ Y r) → Y s = 1 → (Y m = 0 ∨ Y m = 1) →
          3 - Y m ≤ Y l → 1 ≤ Y j →
          ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
            ∀ r : Fin 3, r ≠ j → DR L (T.yRay r) pt ≤ (Y r : ℝ))) := by
  have hmax : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → T.MaxXAtT0GeTwo L := by
    rintro L (rfl | rfl); exact hmaxP; exact hmaxQ
  have hno2t : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ TwoPlanes4D L T.tRay := by
    rintro L (rfl | rfl); exact hno2tP; exact hno2tQ
  have hN : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ SumTwoNarrow L := by
    rintro L (rfl | rfl); exact hNP; exact hNQ
  have hno_cus_L : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) →
      ∀ (r : Fin 3), r ≠ l → ∀ (j : Fin 3), T.IsOrdinary P Q j → ∀ (hrj : r ≠ j),
        ¬ T.IsCollapsedUnitSingleton L j r hrj := by
    rintro L (rfl | rfl) r hrl j hj hrj
    · exact (hno_cus r hrl j hj hrj).1
    · exact (hno_cus r hrl j hj hrj).2
  have hord_in : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ∀ j : Fin 3, T.IsOrdinary P Q j →
      InP L (T.purePt L j 1 1) := by
    rintro L (rfl | rfl) j hj; exact hj.1; exact hj.2
  -- Helper: any label `u ≠ l` with a nondiagonal singleton has `l` as an omitted label, so `IsNondiagSingleton M l u`!
  have hsing_at_l : ∀ (u : Fin 3), u ≠ l → T.HasNondiagSingleton P Q u →
      ∃ M : SmoothPolytopeD F, (M = P ∨ M = Q) ∧ T.IsNondiagSingleton M l u := by
    intro u hul ⟨j, hj_ord, hj_s⟩
    have hL_ex : ∃ M : SmoothPolytopeD F, (M = P ∨ M = Q) ∧ T.IsNondiagSingleton M j u := by
      rcases hj_s with hP | hQ; exact ⟨P, Or.inl rfl, hP⟩; exact ⟨Q, Or.inr rfl, hQ⟩
    obtain ⟨M, hM, hsing⟩ := hL_ex
    by_cases hlj : l = j
    · subst hlj; exact ⟨M, hM, hsing⟩
    · obtain ⟨_, _, hp_eq, hβ_eq, hxLen_eq⟩ := T.match_receivers_1 hb hc hM hj_ord hlj hul.symm hsing
      refine ⟨M, hM, ⟨⟨hul, ?_, ?_, fun v hvl hvu => ?_⟩, ?_⟩⟩
      · rcases hsing.1.2.1 with h0 | h1
        · exact Or.inl (by unfold IsStop0 at h0 ⊢; rw [hxLen_eq M]; exact h0)
        · exact Or.inr (by unfold IsStop1 at h1 ⊢; rw [hxLen_eq M, hp_eq]; exact h1)
      · rw [hβ_eq]; exact hsing.1.2.2.1
      · rw [hβ_eq]; by_cases hvj : v = j
        · subst hvj; simp
        · exact hsing.1.2.2.2 v hvj hvu
      · rw [hp_eq]; exact hsing.2
  -- Step 1: Choose `s ≠ l` (and third label `m`) satisfying:
  --   (a) No diagonal on `P` or `Q` specifies `m`,
  --   (b) No nondiagonal singleton on `P` or `Q` specifies `m`,
  --   (c) `s` costs at most `1` at `l` on BOTH `P` and `Q` (at both `(2, 0)` and `(2, 1)`).
  have hchoose : ∃ (s m : Fin 3), s ≠ l ∧ m ≠ l ∧ m ≠ s ∧
      (∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ T.HasDiagonal L m) ∧
      (¬ T.HasNondiagSingleton P Q m) ∧
      (∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) →
        (∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 0 ∧
          DR L (T.yRay s) pt ≤ 1 ∧ DR L (T.yRay m) pt = 0) ∧
        (∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
          DR L (T.yRay s) pt ≤ 1 ∧ DR L (T.yRay m) pt = 0)) := by
    -- Helper: if `s ≠ l` has no nondiag singleton for `m` and no diagonal for `m`, AND `s` doesn't fail
    -- at `(2, 1)` by collapsing with `β l s = 1`, then `s` costs `1` at `l` on `L`.
    have hcost1_at_l : ∀ (s m : Fin 3) (hsl : s ≠ l) (hml : m ≠ l) (hms : m ≠ s),
        (∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ T.HasDiagonal L m) →
        (¬ T.HasNondiagSingleton P Q m) →
        (∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → T.IsStop1 L l → T.CollapsesAt L l s hsl →
          2 ≤ T.β l s) →
        ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) →
          (∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 0 ∧
            DR L (T.yRay s) pt ≤ 1 ∧ DR L (T.yRay m) pt = 0) ∧
          (∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
            DR L (T.yRay s) pt ≤ 1 ∧ DR L (T.yRay m) pt = 0) := by
      intro s m hsl hml hms hnod_m hnos_m hcol_ge2 L hL
      have hlL := hord_in L hL l hord_l
      constructor
      · -- `(2, 0)` at `l`:
        by_cases h0 : T.IsStop0 L l
        · have hβnn := T.primary_beta_nonneg hb hc hzero hL hord_l (Or.inl h0)
          have hβs : 1 ≤ T.β l s := by
            by_contra hlt
            have hβs0 : T.β l s = 0 := by have := hβnn s; omega
            obtain ⟨u, hul, hβu⟩ := T.primary_beta_not_both_zero L (hmax L hL) (hno2t L hL) (hN L hL) (Or.inl h0)
            have hum : u = m := by
              by_contra hne
              have : u = s := by omega
              subst this; exact hβu hβs0
            subst hum
            have hβm1 : 1 ≤ T.β l u := by have := hβnn u; omega
            have hp_ne : T.p l ≠ -1 := by have := T.pure_end1_ge_one L hlL; unfold IsStop0 at h0; omega
            have hsing : T.IsNondiagSingleton L l u :=
              ⟨⟨hml, Or.inl h0, hβm1, fun r hrl hru => by
                have : r = s := by omega
                subst this; exact hβs0⟩, hp_ne⟩
            exact hnos_m ⟨l, hord_l, by rcases hL with rfl | rfl; exact Or.inl hsing; exact Or.inr hsing⟩
          obtain ⟨pt, hptL, hptx, hptt, hpts, hptm⟩ := T.transfer_20_of_beta_pos L hsl h0 hβs
          exact ⟨pt, hptL, hptx, hptt, hpts, hptm m hml hms⟩
        · have hge2 : 2 ≤ T.xLen L l := by have := T.xLen_pos L l; unfold IsStop0 at h0; omega
          exact ⟨T.purePtR L l 2 0, T.purePtR_mem_xAxis L l (by norm_num) (by exact_mod_cast hge2),
            T.DR_xRay_purePtR L l 2 0, T.DR_tRay_purePtR L l 2 0,
            by rw [T.DR_yRay_purePtR_ne L hsl]; norm_num, T.DR_yRay_purePtR_ne L hml 2 0⟩
      · -- `(2, 1)` at `l`:
        by_cases h1 : T.IsStop1 L l
        · have hβnn := T.primary_beta_nonneg hb hc hzero hL hord_l (Or.inr h1)
          have hβs : 1 ≤ T.β l s := by
            by_contra hlt
            have hβs0 : T.β l s = 0 := by have := hβnn s; omega
            obtain ⟨u, hul, hβu⟩ := T.primary_beta_not_both_zero L (hmax L hL) (hno2t L hL) (hN L hL) (Or.inr h1)
            have hum : u = m := by
              by_contra hne; have : u = s := by omega
              subst this; exact hβu hβs0
            subst hum
            have hβm1 : 1 ≤ T.β l u := by have := hβnn u; omega
            by_cases hpm1 : T.p l = -1
            · have hx2 : T.xLen L l = 2 := by unfold IsStop1 at h1; omega
              have hdiag_m : T.IsDiagonal L u (T.primRay l) (T.β l u) := ⟨hβm1, fun p => by
                rw [T.D_primRay_eq, hx2, hpm1, fin3_sum_three hsl hml hms.symm, T.β_self, hβs0]; ring⟩
              exact hnod_m L hL ⟨T.primRay l, T.β l u, hdiag_m⟩
            · have hsing : T.IsNondiagSingleton L l u :=
                ⟨⟨hml, Or.inr h1, hβm1, fun r hrl hru => by
                  have : r = s := by omega
                  subst this; exact hβs0⟩, hpm1⟩
              exact hnos_m ⟨l, hord_l, by rcases hL with rfl | rfl; exact Or.inl hsing; exact Or.inr hsing⟩
          by_cases hs_col : T.CollapsesAt L l s hsl
          · have hβs2 := hcol_ge2 L hL h1 hs_col
            obtain ⟨_, _, _, _, _, hq1, hc_col, _, _⟩ :=
              T.collapse_geometry L (by omega) hc hsl hlL h1 hs_col
            let C : Fin 3 → ℤ := fun u => if u = s then 1 else 0
            have hcap := (T.collapse_capacity L hb hc hsl hlL h1 hs_col hβnn C
              (fun u _ => by dsimp only [C]; split_ifs <;> omega)).mpr
            have herase : Finset.univ.erase l = {s, m} := by
              ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hul; omega
              · rintro (rfl | rfl); exact hsl; exact hml
            have hηs : T.ηSec l s = T.qSec l * T.β l s - 1 := by
              unfold ηSec; rw [hc_col s hsl hs_col]; ring
            obtain ⟨pt, hptL, hptx, hptt, hpty⟩ := hcap ⟨by
              rw [herase, Finset.sum_pair hms.symm]; simp [C, hms]; omega, by
              rw [herase, Finset.sum_pair hms.symm]; simp [C, hms, hηs]; nlinarith⟩
            have hptm0 : DR L (T.yRay m) pt = 0 :=
              le_antisymm (by simpa [C, hms] using hpty m hml) (mem_toSet_iff_DR.mp hptL (T.yRay m))
            exact ⟨pt, hptL, hptx, hptt, by simpa [C] using hpty s hsl, hptm0⟩
          · obtain ⟨pt, hptL, hptx, hptt, hpts, hptm⟩ :=
              T.transfer_21_of_noncollapsed L hsl h1 hβs hs_col
            exact ⟨pt, hptL, hptx, hptt, hpts, hptm m hml hms⟩
        · have hge2 : 2 ≤ T.xLen L l + T.p l := by
            have := T.pure_end1_ge_one L hlL; unfold IsStop1 at h1; omega
          exact ⟨T.purePtR L l 2 1, T.pure_interval_t1 L hlL (by norm_num) (by exact_mod_cast hge2),
            T.DR_xRay_purePtR L l 2 1, T.DR_tRay_purePtR L l 2 1,
            by rw [T.DR_yRay_purePtR_ne L hsl]; norm_num, T.DR_yRay_purePtR_ne L hml 2 1⟩
    -- Branch 1: Some diagonal on `P` or `Q` specifies a label `s ≠ l`.
    by_cases hdiag_ex : ∃ (s : Fin 3), s ≠ l ∧ (T.HasDiagonal P s ∨ T.HasDiagonal Q s)
    · obtain ⟨s, hsl, hs_diag⟩ := hdiag_ex
      obtain ⟨m, hml, hms, _⟩ := fin3_third hsl
      have hL0_ex : ∃ L₀ : SmoothPolytopeD F, (L₀ = P ∨ L₀ = Q) ∧ T.HasDiagonal L₀ s := by
        rcases hs_diag with hP | hQ; exact ⟨P, Or.inl rfl, hP⟩; exact ⟨Q, Or.inr rfl, hQ⟩
      obtain ⟨L₀, hL₀, g₀, γ₀, hdiag0⟩ := hL0_ex
      have hnod_m : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ T.HasDiagonal L m := by
        intro L hL ⟨g', γ', hd'⟩
        have := (T.match_receivers_2 hL₀ hL hord_l hsl hml hdiag0 hd').2.1
        exact hms this.symm
      have hnos_m : ¬ T.HasNondiagSingleton P Q m := by
        intro hs_m
        obtain ⟨M, hM, hsing_l⟩ := hsing_at_l m hml hs_m
        have hcus := (T.match_receivers_3 hb hc hzero hL₀ hM hord_l hsl hml hms hdiag0).2 hsing_l
        exact hno_cus_L L₀ hL₀ m hml l hord_l hml hcus
      refine ⟨s, m, hsl, hml, hms, hnod_m, hnos_m, fun L hL => ?_⟩
      -- Show `s` costs `1` at `l` on `L`: use `hcost1_at_l`! Wait: check `hcol_ge2` when `s` collapses on `L`!
      refine hcost1_at_l s m hsl hml hms hnod_m hnos_m (fun M hM hMstop1 hs_colM => ?_) L hL
      -- If `s` collapses at `l` on `M`: either `β l m = 0` (`IsNondiagSingleton M l s`, so `hno_cus` forces `2 ≤ β l s`)
      -- or `1 ≤ β l m` (then `diagonal_char_at_ordinary` on `L₀` gives `q = 1, β l s = 1 + γ₀ ≥ 2`!).
      have hβnn := T.primary_beta_nonneg hb hc hzero hM hord_l (Or.inr hMstop1)
      have hlM := hord_in M hM l hord_l
      obtain ⟨_, _, _, hxM1, hpM0, _, _, _, hβ_η⟩ :=
        T.collapse_geometry M (by omega) hc hsl hlM hMstop1 hs_colM
      have hβs1 : 1 ≤ T.β l s := (hβ_η hb hβnn).1 s hsl hs_colM
      by_cases hβm0 : T.β l m = 0
      · by_contra hlt
        have hβs_eq1 : T.β l s = 1 := by omega
        have hcus : T.IsCollapsedUnitSingleton M l s hsl :=
          ⟨⟨⟨hsl, Or.inr hMstop1, hβs1, fun r hrl hrs => by
            have : r = m := by omega
            subst this; exact hβm0⟩, by omega⟩, hMstop1, hs_colM, hβs_eq1⟩
        exact hno_cus_L M hM s hsl l hord_l hsl hcus
      · have hβm1 : 1 ≤ T.β l m := by have := hβnn m; omega
        -- Use `match_receivers_3`? Even simpler: `diagonal_char_at_ordinary` on `L₀` directly gives `β l s = 1 + γ₀ ≥ 2`!
        have hlL0 := hord_in L₀ hL₀ l hord_l
        rcases T.diagonal_char_at_ordinary L₀ hsl hlL0 hdiag0 with ⟨_, hp_m1, _, _, _⟩ | ⟨hx0_1, _, hlen0_1, hg_sec⟩
        · omega
        · have hray_s := ((T.collapsesAt_iff_fan M hsl).mp hs_colM).2
          have hcs_m1 : T.cSec0 l s = -1 := (T.collapse_ray_edgeLength_eq hsl hray_s).1
          have hq1 : T.qSec l = 1 := by
            have h1 := hdiag0.2 (L₀.vertex (T.baseCone l))
            rw [hg_sec, T.D_secRay_eq, hlen0_1, T.D_primRay_eq, hx0_1, hpM0] at h1
            have hbx : D L₀ T.xRay (L₀.vertex (T.baseCone l)) = 0 := by rw [← T.coneRays_xIdx l, D_tight]
            have hbt : D L₀ T.tRay (L₀.vertex (T.baseCone l)) = 0 := by rw [← T.coneRays_tIdx l, D_tight]
            have hbs : D L₀ (T.yRay s) (L₀.vertex (T.baseCone l)) = 0 := by
              rw [← T.coneRays_yIdx l s hsl, D_tight]
            have hbm : D L₀ (T.yRay m) (L₀.vertex (T.baseCone l)) = 0 := by
              rw [← T.coneRays_yIdx l m hml, D_tight]
            rw [hbx, hbt, hbs, fin3_sum_three hsl hml hms.symm, fin3_sum_three hsl hml hms.symm,
              T.β_self, T.cSec0_self, hbs, hbm] at h1; omega
          let p := L₀.vertex (T.baseCone l) + F.edgeStep (T.baseCone l) (T.yIdx l s hsl)
          have hsl_p : ∀ k : Fin 4, D L₀ (F.coneRays (T.baseCone l) k) p = if k = T.yIdx l s hsl then 1 else 0 := by
            intro k; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
            rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
          have hpx : D L₀ T.xRay p = 0 := by rw [← T.coneRays_xIdx l, hsl_p]; simp [T.xIdx_ne_yIdx hsl]
          have hpt : D L₀ T.tRay p = 0 := by rw [← T.coneRays_tIdx l, hsl_p]; simp [T.tIdx_ne_yIdx hsl]
          have hps : D L₀ (T.yRay s) p = 1 := by rw [← T.coneRays_yIdx l s hsl, hsl_p]; simp
          have hpm : D L₀ (T.yRay m) p = 0 := by
            rw [← T.coneRays_yIdx l m hml, hsl_p]; simp [T.yIdx_ne_yIdx hml hsl hms]
          have h1 := hdiag0.2 p
          rw [hg_sec, T.D_secRay_eq, hlen0_1, hq1, T.D_primRay_eq, hx0_1, hpM0, hpx, hpt,
            fin3_sum_three hsl hml hms.symm, fin3_sum_three hsl hml hms.symm,
            T.β_self, T.cSec0_self, hps, hpm, hcs_m1] at h1
          have hγ1 := hdiag0.1; omega
    -- Branch 2: No diagonal omits `l`; suppose a nondiagonal singleton specifies `s ≠ l`.
    push Not at hdiag_ex
    by_cases hsing_ex : ∃ (s : Fin 3), s ≠ l ∧ T.HasNondiagSingleton P Q s
    · obtain ⟨s, hsl, hs_sing⟩ := hsing_ex
      obtain ⟨m, hml, hms, _⟩ := fin3_third hsl
      have hnod_m : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ T.HasDiagonal L m := by
        rintro L (rfl | rfl); exact (hdiag_ex m hml).1; exact (hdiag_ex m hml).2
      have hnos_m : ¬ T.HasNondiagSingleton P Q m := fun hm_s =>
        hms ((T.match_receivers_1_unique hb hc).1 m s hm_s hs_sing)
      refine ⟨s, m, hsl, hml, hms, hnod_m, hnos_m,
        hcost1_at_l s m hsl hml hms hnod_m hnos_m (fun M hM hMstop1 hs_colM => ?_)⟩
      -- By `hsing_at_l`, `primRay l` is a nondiagonal singleton specifying `s`, so `hno_cus` forces `2 ≤ β l s`!
      obtain ⟨M₀, _, hsing_l⟩ := hsing_at_l s hsl hs_sing
      have hβm0 : T.β l m = 0 := hsing_l.1.2.2.2 m hml hms
      have hβs1 : 1 ≤ T.β l s := hsing_l.1.2.2.1
      by_contra hlt
      have hβs_eq1 : T.β l s = 1 := by omega
      have hcus : T.IsCollapsedUnitSingleton M l s hsl :=
        ⟨⟨⟨hsl, Or.inr hMstop1, hβs1, hsing_l.1.2.2.2⟩, hsing_l.2⟩, hMstop1, hs_colM, hβs_eq1⟩
      exact hno_cus_L M hM s hsl l hord_l hsl hcus
    -- Branch 3: Neither a diagonal omitting `l` nor a nondiagonal singleton specifying `≠ l` exists.
    push Not at hsing_ex
    obtain ⟨i, k, hil, hkl, hik, _⟩ := fin3_other_two l
    have hnod_all : ∀ r : Fin 3, r ≠ l → ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ T.HasDiagonal L r := by
      intro r hrl L hL; rcases hL with rfl | rfl; exact (hdiag_ex r hrl).1; exact (hdiag_ex r hrl).2
    have hnos_all : ∀ r : Fin 3, r ≠ l → ¬ T.HasNondiagSingleton P Q r := hsing_ex
    -- One of `i, k` never has `IsStop1 L l ∧ CollapsesAt L l r ∧ β l r = 1` on either `P` or `Q` (else `hno_dc`!).
    by_cases hi_bad : ∃ L : SmoothPolytopeD F, (L = P ∨ L = Q) ∧
        T.IsStop1 L l ∧ T.CollapsesAt L l i hil ∧ T.β l i = 1
    · -- Then `k` CANNOT be bad on either `P` or `Q`!
      obtain ⟨L₁, hL₁, h1_stop, hi_col1, hβi1⟩ := hi_bad
      have hk_good : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → T.IsStop1 L l →
          T.CollapsesAt L l k hkl → 2 ≤ T.β l k := by
        intro L₂ hL₂ h2_stop hk_col2
        have hβnn2 := T.primary_beta_nonneg hb hc hzero hL₂ hord_l (Or.inr h2_stop)
        have hβk1 : 1 ≤ T.β l k :=
          ((T.collapse_geometry L₂ (by omega) hc hkl (hord_in L₂ hL₂ l hord_l) h2_stop hk_col2).2.2.2.2.2.2.2.2 hb hβnn2).1 k hkl hk_col2
        by_contra hlt
        have hβk_eq1 : T.β l k = 1 := by omega
        have hk_col1 : T.CollapsesAt L₁ l k hkl :=
          (T.collapse_common_fan_both hil hkl hi_col1 hk_col2).1
        have hdc1 : T.IsUnitDoubleContraction L₁ l := ⟨h1_stop, fun r hrl => by
          rcases (show r = i ∨ r = k by omega) with rfl | rfl
          · exact ⟨hi_col1, hβi1⟩
          · exact ⟨hk_col1, hβk_eq1⟩⟩
        rcases hL₁ with rfl | rfl
        · exact hno_dc.1 hdc1
        · exact hno_dc.2 hdc1
      exact ⟨k, i, hkl, hil, hik, hnod_all i hil, hnos_all i hil,
        hcost1_at_l k i hkl hil hik (hnod_all i hil) (hnos_all i hil) hk_good⟩
    · -- `i` is never bad on `P` or `Q`!
      push Not at hi_bad
      have hi_good : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → T.IsStop1 L l →
          T.CollapsesAt L l i hil → 2 ≤ T.β l i := by
        intro L hL hstop1 hi_col
        have hβnn := T.primary_beta_nonneg hb hc hzero hL hord_l (Or.inr hstop1)
        have hβi1 : 1 ≤ T.β l i :=
          ((T.collapse_geometry L (by omega) hc hil (hord_in L hL l hord_l) hstop1 hi_col).2.2.2.2.2.2.2.2 hb hβnn).1 i hil hi_col
        have hne1 := hi_bad L hL hstop1 hi_col
        omega
      exact ⟨i, k, hil, hkl, hik.symm, hnod_all k hkl, hnos_all k hkl,
        hcost1_at_l i k hil hkl hik.symm (hnod_all k hkl) (hnos_all k hkl) hi_good⟩
  -- Step 2: Unpack `s, m` and verify both `(2, 0)` and `(2, 1)` at every ordinary label `j ∈ {l, s, m}`!
  obtain ⟨s, m, hsl, hml, hms, hnod_m, hnos_m, hl_cost1⟩ := hchoose
  refine ⟨s, m, hsl, hml, hms, hnod_m, fun L hL j hord_j => ⟨?_, ?_⟩⟩
  · -- Part (1): `(2, 0)` with `Y l ≥ 1, Y s ≥ 1`.
    intro Y hY0 hYl hYs
    by_cases hjl : j = l
    · subst hjl
      obtain ⟨pt, hptL, hptx, hptt, hpts, hptm⟩ := (hl_cost1 L hL).1
      refine ⟨pt, hptL, hptx, hptt, fun r hrj => ?_⟩
      rcases (show r = s ∨ r = m by omega) with rfl | rfl
      · have hYs' : (1 : ℝ) ≤ (Y r : ℝ) := by exact_mod_cast hYs
        linarith
      · rw [hptm]; exact_mod_cast hY0 r
    · by_cases h0 : T.IsStop0 L j
      · have hβnn := T.primary_beta_nonneg hb hc hzero hL hord_j (Or.inl h0)
        by_cases hjs : j = s
        · subst hjs
          -- At level-0 stop of `s`, `β s l ≥ 1` (else nondiagonal singleton specifying `m`, contradicting `hnos_m`!).
          have hβsl : 1 ≤ T.β j l := by
            by_contra hlt
            have hβsl0 : T.β j l = 0 := by have := hβnn l; omega
            obtain ⟨u, huj, hβu⟩ := T.primary_beta_not_both_zero L (hmax L hL) (hno2t L hL) (hN L hL) (Or.inl h0)
            have hum : u = m := by
              by_contra hne; have : u = l := by omega
              subst this; exact hβu hβsl0
            subst hum
            have hβm1 : 1 ≤ T.β j u := by have := hβnn u; omega
            have hp_ne : T.p j ≠ -1 := by
              have := T.pure_end1_ge_one L (hord_in L hL j hord_j); unfold IsStop0 at h0; omega
            have hsing : T.IsNondiagSingleton L j u :=
              ⟨⟨hms, Or.inl h0, hβm1, fun r hrj hru => by
                have : r = l := by omega
                subst this; exact hβsl0⟩, hp_ne⟩
            exact hnos_m ⟨j, hord_j, by rcases hL with rfl | rfl; exact Or.inl hsing; exact Or.inr hsing⟩
          obtain ⟨pt, hptL, hptx, hptt, hptl, hptm⟩ := T.transfer_20_of_beta_pos L hsl.symm h0 hβsl
          refine ⟨pt, hptL, hptx, hptt, fun r hrj => ?_⟩
          rcases (show r = l ∨ r = m by omega) with rfl | rfl
          · have hYl' : (1 : ℝ) ≤ (Y r : ℝ) := by exact_mod_cast hYl
            linarith
          · rw [hptm r hrj hml]; exact_mod_cast hY0 r
        · -- `j = m`: at least one of `l, s` has `β m r ≥ 1`, and both `Y l, Y s ≥ 1`!
          have hjm : j = m := by omega
          subst hjm
          obtain ⟨u, huj, hβu⟩ := T.primary_beta_not_both_zero L (hmax L hL) (hno2t L hL) (hN L hL) (Or.inl h0)
          have hβu1 : 1 ≤ T.β j u := by have := hβnn u; omega
          obtain ⟨pt, hptL, hptx, hptt, hptu, hptv⟩ := T.transfer_20_of_beta_pos L huj h0 hβu1
          refine ⟨pt, hptL, hptx, hptt, fun r hrj => ?_⟩
          by_cases hru : r = u
          · subst hru
            have hYr1 : 1 ≤ Y r := by rcases (show r = l ∨ r = s by omega) with rfl | rfl; exact hYl; exact hYs
            have hYr' : (1 : ℝ) ≤ (Y r : ℝ) := by exact_mod_cast hYr1
            linarith
          · rw [hptv r hrj hru]; exact_mod_cast hY0 r
      · have hge2 : 2 ≤ T.xLen L j := by have := T.xLen_pos L j; unfold IsStop0 at h0; omega
        exact ⟨T.purePtR L j 2 0, T.purePtR_mem_xAxis L j (by norm_num) (by exact_mod_cast hge2),
          T.DR_xRay_purePtR L j 2 0, T.DR_tRay_purePtR L j 2 0, fun r hrj => by
            rw [T.DR_yRay_purePtR_ne L hrj]; exact_mod_cast hY0 r⟩
  · -- Part (2): `(2, 1)` with `Y s = 1`, `Y m ∈ {0, 1}`, `Y l ≥ 3 - Y m`, `Y j ≥ 1`.
    intro Y hY0 hYs hYm hYl hYj
    have hYl2 : 2 ≤ Y l := by omega
    by_cases hjl : j = l
    · subst hjl
      obtain ⟨pt, hptL, hptx, hptt, hpts, hptm⟩ := (hl_cost1 L hL).2
      refine ⟨pt, hptL, hptx, hptt, fun r hrj => ?_⟩
      rcases (show r = s ∨ r = m by omega) with rfl | rfl
      · rw [hYs]; simpa using hpts
      · rw [hptm]; exact_mod_cast hY0 r
    · by_cases h1 : T.IsStop1 L j
      · have hβnn := T.primary_beta_nonneg hb hc hzero hL hord_j (Or.inr h1)
        have hjL := hord_in L hL j hord_j
        by_cases hjs : j = s
        · subst hjs
          -- At level-1 stop of `s`: `1 ≤ β s l` (else singleton or diagonal specifying `m`, contradicting `hnos_m`/`hnod_m`).
          have hβsl : 1 ≤ T.β j l := by
            by_contra hlt
            have hβsl0 : T.β j l = 0 := by have := hβnn l; omega
            obtain ⟨u, huj, hβu⟩ := T.primary_beta_not_both_zero L (hmax L hL) (hno2t L hL) (hN L hL) (Or.inr h1)
            have hum : u = m := by
              by_contra hne; have : u = l := by omega
              subst this; exact hβu hβsl0
            subst hum
            have hβm1 : 1 ≤ T.β j u := by have := hβnn u; omega
            by_cases hpm1 : T.p j = -1
            · have hx2 : T.xLen L j = 2 := by unfold IsStop1 at h1; omega
              have hdiag_m : T.IsDiagonal L u (T.primRay j) (T.β j u) := ⟨hβm1, fun p => by
                rw [T.D_primRay_eq, hx2, hpm1, fin3_sum_three hsl.symm hms hml.symm, T.β_self, hβsl0]; ring⟩
              exact hnod_m L hL ⟨T.primRay j, T.β j u, hdiag_m⟩
            · have hsing : T.IsNondiagSingleton L j u :=
                ⟨⟨hms, Or.inr h1, hβm1, fun r hrj hru => by
                  have : r = l := by omega
                  subst this; exact hβsl0⟩, hpm1⟩
              exact hnos_m ⟨j, hord_j, by rcases hL with rfl | rfl; exact Or.inl hsing; exact Or.inr hsing⟩
          by_cases hcol_l : T.CollapsesAt L j l hsl.symm
          · -- `l` collapses at `s`: check `collapse_capacity` with `C := Y`!
            obtain ⟨_, _, _, _, _, hq1, hc_col, _, hβ_η⟩ :=
              T.collapse_geometry L (by omega) hc hsl.symm hjL h1 hcol_l
            obtain ⟨_, hηnn⟩ := hβ_η hb hβnn
            have herase : Finset.univ.erase j = {l, m} := by
              ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro huj; omega
              · rintro (rfl | rfl); exact hsl.symm; exact hms
            have hsumβ : 1 ≤ ∑ u ∈ Finset.univ.erase j, T.β j u * Y u := by
              rw [herase, Finset.sum_pair hml.symm]
              have := hβnn m; have := hY0 m; nlinarith
            have hsumη : T.qSec j ≤ ∑ u ∈ Finset.univ.erase j, T.ηSec j u * Y u := by
              rw [herase, Finset.sum_pair hml.symm]
              have hηl_eq : T.ηSec j l = T.qSec j * T.β j l - 1 := by
                unfold ηSec; rw [hc_col l hsl.symm hcol_l]; ring
              by_cases hcase_q1 : T.qSec j = 1 ∧ T.β j l = 1
              · -- Impossible: `collapse_diagonal_of_q1_beta1` gives `HasDiagonal L m`, contradicting `hnod_m`!
                exfalso
                have hd := (T.collapse_diagonal_of_q1_beta1 L hb hc (hN L hL) hsl.symm hms hml.symm
                  hjL h1 hcol_l hβnn hcase_q1.1 hcase_q1.2).1
                exact hnod_m L hL ⟨T.secRay j, T.ηSec j m, hd⟩
              · have hηm_nn : 0 ≤ T.ηSec j m * Y m := mul_nonneg (hηnn m) (hY0 m)
                have h2q : T.qSec j ≤ (T.qSec j * T.β j l - 1) * 2 := by
                  by_cases hβ2 : 2 ≤ T.β j l
                  · nlinarith
                  · have hβ1 : T.β j l = 1 := by omega
                    have hq2 : 2 ≤ T.qSec j := by omega
                    nlinarith
                have hηl_nn : 0 ≤ T.qSec j * T.β j l - 1 := by nlinarith
                nlinarith
            exact (T.collapse_capacity L hb hc hsl.symm hjL h1 hcol_l hβnn Y (fun u _ => hY0 u)).mpr
              ⟨hsumβ, hsumη⟩
          · -- `l` does not collapse at `s`: `transfer_21_of_noncollapsed` gives `y_l ≤ 1 ≤ Y l, y_m = 0 ≤ Y m`!
            obtain ⟨pt, hptL, hptx, hptt, hptl, hptm⟩ :=
              T.transfer_21_of_noncollapsed L hsl.symm h1 hβsl hcol_l
            refine ⟨pt, hptL, hptx, hptt, fun r hrj => ?_⟩
            rcases (show r = l ∨ r = m by omega) with rfl | rfl
            · have hYl' : (2 : ℝ) ≤ (Y r : ℝ) := by exact_mod_cast hYl2
              linarith
            · rw [hptm r hrj hml]; exact_mod_cast hY0 r
        · -- `j = m` (so `Y m = 1`, `Y s = 1`, `Y l ≥ 2`)!
          have hjm : j = m := by omega
          subst hjm
          have hYm1 : Y j = 1 := by omega
          by_cases hcol_ex : ∃ (r : Fin 3) (hrj : r ≠ j), T.CollapsesAt L j r hrj
          · obtain ⟨r₀, hr₀, hcol0⟩ := hcol_ex
            obtain ⟨_, _, _, _, hpj0, hq1, hc_col, hc_nc, hβ_η⟩ :=
              T.collapse_geometry L (by omega) hc hr₀ hjL h1 hcol0
            obtain ⟨_, hηnn⟩ := hβ_η hb hβnn
            have herase : Finset.univ.erase j = {l, s} := by
              ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro huj; omega
              · rintro (rfl | rfl); exact hml.symm; exact hms.symm
            obtain ⟨u0, hu0j, hβu0⟩ := T.primary_beta_not_both_zero L (hmax L hL) (hno2t L hL) (hN L hL) (Or.inr h1)
            have hβu0_pos : 1 ≤ T.β j u0 := by have := hβnn u0; omega
            have hsumβ : 1 ≤ ∑ u ∈ Finset.univ.erase j, T.β j u * Y u := by
              rw [herase, Finset.sum_pair hsl.symm]
              have h1' := hβnn l; have h2' := hβnn s
              rcases (show u0 = l ∨ u0 = s by omega) with hu0 | hu0 <;>
                (rw [hu0] at hβu0_pos; nlinarith)
            have hsumη : T.qSec j ≤ ∑ u ∈ Finset.univ.erase j, T.ηSec j u * Y u := by
              rw [herase, Finset.sum_pair hsl.symm, hYs, mul_one]
              by_cases hβl1 : 1 ≤ T.β j l
              · by_cases hl_col : T.CollapsesAt L j l hml.symm
                · have hηl_eq : T.ηSec j l = T.qSec j * T.β j l - 1 := by
                    unfold ηSec; rw [hc_col l hml.symm hl_col]; ring
                  by_cases hq1_β1 : T.qSec j = 1 ∧ T.β j l = 1
                  · -- Joint transfer with `Y s = 1` via Eq. `(diagonal)` (`1 ≤ ηSec j s`)!
                    have hd := (T.collapse_diagonal_of_q1_beta1 L hb hc (hN L hL) hml.symm hms.symm hsl.symm
                      hjL h1 hl_col hβnn hq1_β1.1 hq1_β1.2).1
                    have hηs1 : 1 ≤ T.ηSec j s := hd.1
                    have hηl_nn : 0 ≤ T.ηSec j l * Y l := mul_nonneg (hηnn l) (hY0 l)
                    omega
                  · have hηs_nn : 0 ≤ T.ηSec j s := hηnn s
                    have h2q : T.qSec j ≤ (T.qSec j * T.β j l - 1) * 2 := by
                      by_cases hβ2 : 2 ≤ T.β j l
                      · nlinarith
                      · have hβ_eq1 : T.β j l = 1 := by omega
                        have hq2 : 2 ≤ T.qSec j := by omega
                        nlinarith
                    have hηl_nn : 0 ≤ T.qSec j * T.β j l - 1 := by nlinarith
                    nlinarith
                · -- `l` does not collapse: `η_l = q * β_l + h_l ≥ q`!
                  have hηl_ge : T.qSec j ≤ T.ηSec j l := by
                    unfold ηSec; have := hc_nc l hml.symm hl_col; nlinarith
                  have hηs_nn : 0 ≤ T.ηSec j s := hηnn s
                  nlinarith
              · -- `β j l = 0`, so `1 ≤ β j s` (nondiagonal singleton specifying `s ≠ l` at `j = m`).
                have hβl0 : T.β j l = 0 := by have := hβnn l; omega
                have hβs1 : 1 ≤ T.β j s := by
                  have := hβnn s; rcases (show u0 = l ∨ u0 = s by omega) with rfl | rfl <;> omega
                have hηl_nn : 0 ≤ T.ηSec j l * Y l := mul_nonneg (hηnn l) (hY0 l)
                by_cases hs_col : T.CollapsesAt L j s hms.symm
                · -- `hno_cus_L` rules out `β j s = 1`! So `2 ≤ β j s`, hence `η_s = q * β_s - 1 ≥ q`!
                  have hβs2 : 2 ≤ T.β j s := by
                    by_contra hlt
                    have hβs_eq1 : T.β j s = 1 := by omega
                    have hcus : T.IsCollapsedUnitSingleton L j s hms.symm :=
                      ⟨⟨⟨hms.symm, Or.inr h1, hβs1, fun r hrj hrs => by
                        have : r = l := by omega
                        subst this; exact hβl0⟩, by omega⟩, h1, hs_col, hβs_eq1⟩
                    exact hno_cus_L L hL s hsl j hord_j hms.symm hcus
                  have hηs_eq : T.ηSec j s = T.qSec j * T.β j s - 1 := by
                    unfold ηSec; rw [hc_col s hms.symm hs_col]; ring
                  nlinarith
                · -- `s` does not collapse: `η_s = q * β_s + h_s ≥ q`!
                  have hηs_ge : T.qSec j ≤ T.ηSec j s := by
                    unfold ηSec; have := hc_nc s hms.symm hs_col; nlinarith
                  linarith
            exact (T.collapse_capacity L hb hc hr₀ hjL h1 hcol0 hβnn Y (fun u _ => hY0 u)).mpr
              ⟨hsumβ, hsumη⟩
          · -- No collapse at `m`: pick whichever of `l, s` has `β m u ≥ 1` (`Y l ≥ 2, Y s = 1`).
            push Not at hcol_ex
            obtain ⟨u, huj, hβu⟩ := T.primary_beta_not_both_zero L (hmax L hL) (hno2t L hL) (hN L hL) (Or.inr h1)
            have hβu1 : 1 ≤ T.β j u := by have := hβnn u; omega
            obtain ⟨pt, hptL, hptx, hptt, hptu, hptv⟩ :=
              T.transfer_21_of_noncollapsed L huj h1 hβu1 (hcol_ex u huj)
            refine ⟨pt, hptL, hptx, hptt, fun r hrj => ?_⟩
            by_cases hru : r = u
            · subst hru
              have hYr1 : 1 ≤ Y r := by rcases (show r = l ∨ r = s by omega) with rfl | rfl <;> omega
              have hYr' : (1 : ℝ) ≤ (Y r : ℝ) := by exact_mod_cast hYr1
              linarith
            · rw [hptv r hrj hru]; exact_mod_cast hY0 r
      · -- Not a level-1 stop at `j`: pure `(2, 1)` lies in `D_j(L)`.
        have hjL := hord_in L hL j hord_j
        have hge2 : 2 ≤ T.xLen L j + T.p j := by
          have := T.pure_end1_ge_one L hjL; unfold IsStop1 at h1; omega
        exact ⟨T.purePtR L j 2 1, T.pure_interval_t1 L hjL (by norm_num) (by exact_mod_cast hge2),
          T.DR_xRay_purePtR L j 2 1, T.DR_tRay_purePtR L j 2 1, fun r hrj => by
            rw [T.DR_yRay_purePtR_ne L hrj]; exact_mod_cast hY0 r⟩

/-! ### 6. Section 10.3 — Unified Proposition `extras-prop` (`double_contraction_box`) -/

/-- Helper for `double_contraction_box`: when `H_{i₀} + H_{k₀} ≤ 2`, split `z` directly via
    Eq. `(outside)` on the marked tetrahedron `X = 0` (`primRay l = 0`). -/
private theorem double_contraction_split_small (T : TriConfig F) (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hz : InP (P.add Q) z)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    {l i₀ k₀ : Fin 3} (hi₀l : i₀ ≠ l) (hk₀l : k₀ ≠ l) (hi₀k₀ : i₀ ≠ k₀)
    (hord_l : T.IsOrdinary P Q l) (hPstop1 : T.IsStop1 P l)
    (hcol_i₀ : T.CollapsesAt P l i₀ hi₀l) (hcol_k₀ : T.CollapsesAt P l k₀ hk₀l)
    (hβi₀ : T.β l i₀ = 1) (hβk₀ : T.β l k₀ = 1)
    (hH_small : D (P.add Q) (T.yRay i₀) z + D (P.add Q) (T.yRay k₀) z ≤ 2) :
    Split P Q z := by
  obtain ⟨hPm1, hrP_eq, _, hPD1, hpl0, hq1, hc_col, _, _⟩ :=
    T.collapse_geometry P (by omega) hc hi₀l hord_l.1 hPstop1 hcol_i₀
  have hci₀ : T.cSec0 l i₀ = -1 := hc_col i₀ hi₀l hcol_i₀
  have hck₀ : T.cSec0 l k₀ = -1 := hc_col k₀ hk₀l hcol_k₀
  have hray_i₀ : oppRay F (T.wCone l) (T.wYIdx l i₀ hi₀l) = T.secRay l :=
    ((T.collapsesAt_iff_fan P hi₀l).mp hcol_i₀).2
  have hray_k₀ : oppRay F (T.wCone l) (T.wYIdx l k₀ hk₀l) = T.secRay l :=
    ((T.collapsesAt_iff_fan P hk₀l).mp hcol_k₀).2
  have hX_eq : ∀ (L : SmoothPolytopeD F) (p : Fin 4 → ℤ),
      D L (T.primRay l) p = T.xLen L l - D L T.xRay p + D L (T.yRay i₀) p + D L (T.yRay k₀) p := by
    intro L p; rw [T.D_primRay_eq, hpl0, fin3_sum_three hi₀l hk₀l hi₀k₀, T.β_self, hβi₀, hβk₀]; ring
  have hXR_eq : ∀ (L : SmoothPolytopeD F) (pt : Fin 4 → ℝ),
      DR L (T.primRay l) pt = (T.xLen L l : ℝ) - DR L T.xRay pt +
        DR L (T.yRay i₀) pt + DR L (T.yRay k₀) pt := by
    intro L pt; rw [T.DR_primRay_eq, hpl0, fin3_sum_three hi₀l hk₀l hi₀k₀, T.β_self, hβi₀, hβk₀]
    push_cast; ring
  have hS_eq : ∀ (L : SmoothPolytopeD F) (p : Fin 4 → ℤ),
      D L (T.secRay l) p = L.edgeLength (T.wCone l) (T.wTIdx l) - D L T.tRay p -
        D L (T.yRay i₀) p - D L (T.yRay k₀) p + T.qSec l * D L (T.primRay l) p := by
    intro L p; rw [T.D_secRay_eq, fin3_sum_three hi₀l hk₀l hi₀k₀, T.cSec0_self, hci₀, hck₀]; ring
  have hSR_eq : ∀ (L : SmoothPolytopeD F) (pt : Fin 4 → ℝ),
      DR L (T.secRay l) pt = (L.edgeLength (T.wCone l) (T.wTIdx l) : ℝ) - DR L T.tRay pt -
        DR L (T.yRay i₀) pt - DR L (T.yRay k₀) pt + (T.qSec l : ℝ) * DR L (T.primRay l) pt := by
    intro L pt; rw [T.DR_secRay_eq, fin3_sum_three hi₀l hk₀l hi₀k₀, T.cSec0_self, hci₀, hck₀]
    push_cast; ring
  have hHi1 : D (P.add Q) (T.yRay i₀) z = 1 := by
    have := hpos (T.yRay i₀); have := hpos (T.yRay k₀); omega
  have hHk1 : D (P.add Q) (T.yRay k₀) z = 1 := by
    have := hpos (T.yRay i₀); have := hpos (T.yRay k₀); omega
  obtain ⟨m_X, hm_X⟩ := F.adj_shares (T.wCone l) (T.wTIdx l) (T.wXIdx l) (T.wXIdx_ne_wTIdx l)
  rw [T.coneRays_wXIdx l] at hm_X
  have hopp_rX : oppRay F (T.rCone l) m_X = T.xRay := by
    have hrx1 : D P T.xRay (P.vertex (T.rCone l)) = 1 := by
      rw [hrP_eq, T.D_xRay_purePt]
    have hrx_pos : 0 < D P T.xRay (P.vertex (T.rCone l)) := by omega
    let p1 : Fin 4 → ℤ := P.vertex (T.rCone l) + F.edgeStep (T.rCone l) m_X
    have hp1_sl : ∀ m : Fin 4, D P (F.coneRays (T.rCone l) m) p1 = if m = m_X then 1 else 0 := by
      intro m; dsimp only [p1]; rw [D_add, D_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hp1_X : D P (T.primRay l) p1 = 1 := by
      have h1 := hp1_sl m_X; rw [show F.coneRays (T.rCone l) m_X = T.primRay l from hm_X] at h1
      simpa using h1
    have hp1_y : ∀ r : Fin 3, r ≠ l → D P (T.yRay r) p1 = 0 := by
      intro r hrl
      obtain ⟨m, hm⟩ := F.adj_shares (T.wCone l) (T.wTIdx l) (T.wYIdx l r hrl) (T.wTIdx_ne_wYIdx hrl).symm
      rw [T.coneRays_wYIdx l r hrl] at hm
      have h1 := hp1_sl m; rw [show F.coneRays (T.rCone l) m = T.yRay r from hm] at h1
      have hne : m ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.baseCone l) (T.xIdx l) (T.yIdx l r hrl)
          (by rw [T.coneRays_yIdx l r hrl, ← hm, e]; exact hm_X)
      simpa [hne] using h1
    have hp1_x0 : D P T.xRay p1 = 0 := by
      have h := hX_eq P p1; rw [hp1_X, hPD1, hp1_y i₀ hi₀l, hp1_y k₀ hk₀l] at h; omega
    have hEx : E F T.xRay (F.edgeStep (T.rCone l) m_X) = 1 := by
      dsimp only [p1] at hp1_x0; rw [D_add] at hp1_x0; omega
    have hadj_x : D P T.xRay (P.vertex (F.adj (T.rCone l) m_X)) = 1 - P.edgeLength (T.rCone l) m_X := by
      rw [P.vertex_adj_eq, D_add, E_smul, hEx, hrx1]; ring
    have hnn := InP.vert P (F.adj (T.rCone l) m_X) T.xRay
    rw [hadj_x] at hnn
    have hlen1 : P.edgeLength (T.rCone l) m_X = 1 := by have := P.edgeLength_pos (T.rCone l) m_X; omega
    have hzero_adj : D P T.xRay (P.vertex (F.adj (T.rCone l) m_X)) = 0 := by rw [hadj_x, hlen1]; ring
    exact (eq_oppRay_of_tight_adj hrx_pos hzero_adj).symm
  have htrap : ∀ (L : SmoothPolytopeD F) (u v : Fin 3) (hul : u ≠ l) (hvl : v ≠ l) (huv : u ≠ v),
      oppRay F (T.wCone l) (T.wYIdx l u hul) = T.secRay l →
      ∀ (X_val t_val : ℤ), 0 ≤ X_val → X_val ≤ T.xLen L l + 1 →
        0 ≤ t_val → t_val ≤ L.edgeLength (T.wCone l) (T.wTIdx l) + T.qSec l * X_val - 1 →
        ∃ p : Fin 4 → ℤ, InP L p ∧ D L (T.primRay l) p = X_val ∧ D L T.tRay p = t_val ∧
          D L (T.yRay u) p = 1 ∧ D L (T.yRay v) p = 0 := by
    intro L u v hul hvl huv hray_u X_val t_val hX0 hXle ht0 htle
    set D_L := T.xLen L l
    set m_L := L.edgeLength (T.wCone l) (T.wTIdx l)
    have hDL1 : 1 ≤ D_L := T.xLen_pos L l
    have hmL1 : 1 ≤ m_L := L.edgeLength_pos (T.wCone l) (T.wTIdx l)
    have hX_uv : ∀ pt : Fin 4 → ℝ,
        DR L (T.primRay l) pt = (D_L : ℝ) - DR L T.xRay pt + DR L (T.yRay u) pt + DR L (T.yRay v) pt := by
      intro pt
      have h := hXR_eq L pt
      rcases (show (u = i₀ ∧ v = k₀) ∨ (u = k₀ ∧ v = i₀) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · linarith
    have hS_uv : ∀ pt : Fin 4 → ℝ,
        DR L (T.secRay l) pt = (m_L : ℝ) - DR L T.tRay pt - DR L (T.yRay u) pt -
          DR L (T.yRay v) pt + (T.qSec l : ℝ) * DR L (T.primRay l) pt := by
      intro pt
      have h := hSR_eq L pt
      rcases (show (u = i₀ ∧ v = k₀) ∨ (u = k₀ ∧ v = i₀) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · linarith
    let c1 : Fin 4 → ℝ := toReal (L.vertex (T.wCone l) + F.edgeStep (T.wCone l) (T.wYIdx l u hul))
    have hc1_L : c1 ∈ L.toSet := L.first_step_mem (T.wCone l) (T.wYIdx l u hul)
    have hc1_sl : ∀ m : Fin 4, DR L (F.coneRays (T.wCone l) m) c1 = if m = T.wYIdx l u hul then 1 else 0 := by
      intro m; dsimp only [c1]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep (T.wCone l) (T.wYIdx l u hul))), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hc1_X : DR L (T.primRay l) c1 = 0 := by rw [← T.coneRays_wXIdx l, hc1_sl]; simp [T.wXIdx_ne_wYIdx hul]
    have hc1_t : DR L T.tRay c1 = 0 := by rw [← T.coneRays_wTIdx l, hc1_sl]; simp [T.wTIdx_ne_wYIdx hul]
    have hc1_u : DR L (T.yRay u) c1 = 1 := by rw [← T.coneRays_wYIdx l u hul, hc1_sl]; simp
    have hc1_v : DR L (T.yRay v) c1 = 0 := by
      rw [← T.coneRays_wYIdx l v hvl, hc1_sl]; simp [T.wYIdx_ne_wYIdx hvl hul huv.symm]
    have hm_u_eq : L.edgeLength (T.wCone l) (T.wYIdx l u hul) = m_L :=
      (T.collapse_ray_edgeLength_eq hul hray_u).2 L
    have hmL_pos : (0 : ℝ) < (m_L : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m_L)
    have hmL_ne : (m_L : ℝ) ≠ 0 := ne_of_gt hmL_pos
    have hmL_ge1 : (1 : ℝ) ≤ (m_L : ℝ) := by exact_mod_cast hmL1
    let wt2 : ℝ := ((m_L : ℝ) - 1) / (m_L : ℝ)
    let wu2 : ℝ := 1 / (m_L : ℝ)
    have hwu2_sum : wt2 + wu2 = 1 := by dsimp only [wt2, wu2]; field_simp [hmL_ne]; ring
    let c2 : Fin 4 → ℝ := wt2 • toReal (L.vertex (T.rCone l)) + wu2 • toReal (L.vertex (T.wYAdj l u hul))
    have hc2_L : c2 ∈ L.toSet := L.convex_toSet (L.vertex_mem (T.rCone l)) (L.vertex_mem (T.wYAdj l u hul))
      (div_nonneg (by linarith) (le_of_lt hmL_pos))
      (div_nonneg zero_le_one (le_of_lt hmL_pos)) hwu2_sum
    have hrc_sl : DR L (T.primRay l) (toReal (L.vertex (T.rCone l))) = 0 ∧
        DR L T.tRay (toReal (L.vertex (T.rCone l))) = (m_L : ℝ) ∧
        DR L (T.yRay u) (toReal (L.vertex (T.rCone l))) = 0 ∧
        DR L (T.yRay v) (toReal (L.vertex (T.rCone l))) = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hm_X]; exact DR_tight L (T.rCone l) m_X
      · rw [DR_toReal]; unfold rCone; rw [← T.coneRays_wTIdx l]; exact_mod_cast rfl
      · obtain ⟨m, hm⟩ := F.adj_shares (T.wCone l) (T.wTIdx l) (T.wYIdx l u hul) (T.wTIdx_ne_wYIdx hul).symm
        rw [T.coneRays_wYIdx l u hul] at hm; rw [← hm]; exact DR_tight L (T.rCone l) m
      · obtain ⟨m, hm⟩ := F.adj_shares (T.wCone l) (T.wTIdx l) (T.wYIdx l v hvl) (T.wTIdx_ne_wYIdx hvl).symm
        rw [T.coneRays_wYIdx l v hvl] at hm; rw [← hm]; exact DR_tight L (T.rCone l) m
    have hwu_sl : DR L (T.primRay l) (toReal (L.vertex (T.wYAdj l u hul))) = 0 ∧
        DR L T.tRay (toReal (L.vertex (T.wYAdj l u hul))) = 0 ∧
        DR L (T.yRay u) (toReal (L.vertex (T.wYAdj l u hul))) = (m_L : ℝ) ∧
        DR L (T.yRay v) (toReal (L.vertex (T.wYAdj l u hul))) = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := F.adj_shares (T.wCone l) (T.wYIdx l u hul) (T.wXIdx l) (T.wXIdx_ne_wYIdx hul)
        rw [T.coneRays_wXIdx l] at hm; rw [← hm]; exact DR_tight L (T.wYAdj l u hul) m
      · rw [← T.coneRays_wYAdjTIdx l u hul]; exact DR_tight L (T.wYAdj l u hul) (T.wYAdjTIdx l u hul)
      · rw [DR_toReal]; unfold wYAdj; rw [← T.coneRays_wYIdx l u hul]
        exact_mod_cast hm_u_eq
      · obtain ⟨m, hm⟩ := F.adj_shares (T.wCone l) (T.wYIdx l u hul) (T.wYIdx l v hvl) (T.wYIdx_ne_wYIdx hvl hul huv.symm)
        rw [T.coneRays_wYIdx l v hvl] at hm; rw [← hm]; exact DR_tight L (T.wYAdj l u hul) m
    have hc2_X : DR L (T.primRay l) c2 = 0 := by
      dsimp only [c2]; rw [DR_convex_comb L _ hwu2_sum, hrc_sl.1, hwu_sl.1]; ring
    have hc2_t : DR L T.tRay c2 = (m_L : ℝ) - 1 := by
      dsimp only [c2]; rw [DR_convex_comb L _ hwu2_sum, hrc_sl.2.1, hwu_sl.2.1]
      dsimp only [wt2]; field_simp [hmL_ne]; ring
    have hc2_u : DR L (T.yRay u) c2 = 1 := by
      dsimp only [c2]; rw [DR_convex_comb L _ hwu2_sum, hrc_sl.2.2.1, hwu_sl.2.2.1]
      dsimp only [wu2]; field_simp [hmL_ne]; ring
    have hc2_v : DR L (T.yRay v) c2 = 0 := by
      dsimp only [c2]; rw [DR_convex_comb L _ hwu2_sum, hrc_sl.2.2.2, hwu_sl.2.2.2]; ring
    let c3 : Fin 4 → ℝ := toReal (L.vertex (T.baseCone l) + F.edgeStep (T.baseCone l) (T.yIdx l u hul))
    have hc3_L : c3 ∈ L.toSet := L.first_step_mem (T.baseCone l) (T.yIdx l u hul)
    have hc3_sl : ∀ m : Fin 4, DR L (F.coneRays (T.baseCone l) m) c3 = if m = T.yIdx l u hul then 1 else 0 := by
      intro m; dsimp only [c3]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep (T.baseCone l) (T.yIdx l u hul))), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hc3_x : DR L T.xRay c3 = 0 := by rw [← T.coneRays_xIdx l, hc3_sl]; simp [T.xIdx_ne_yIdx hul]
    have hc3_t : DR L T.tRay c3 = 0 := by rw [← T.coneRays_tIdx l, hc3_sl]; simp [T.tIdx_ne_yIdx hul]
    have hc3_u : DR L (T.yRay u) c3 = 1 := by rw [← T.coneRays_yIdx l u hul, hc3_sl]; simp
    have hc3_v : DR L (T.yRay v) c3 = 0 := by
      rw [← T.coneRays_yIdx l v hvl, hc3_sl]; simp [T.yIdx_ne_yIdx hvl hul huv.symm]
    have hc3_X : DR L (T.primRay l) c3 = (D_L : ℝ) + 1 := by
      rw [hX_uv c3, hc3_x, hc3_u, hc3_v]; ring
    let σ_t := F.adj (T.rCone l) m_X
    obtain ⟨m_ur, hm_ur⟩ := F.adj_shares (T.wCone l) (T.wTIdx l) (T.wYIdx l u hul) (T.wTIdx_ne_wYIdx hul).symm
    rw [T.coneRays_wYIdx l u hul] at hm_ur
    have hmur_ne : m_ur ≠ m_X := fun e =>
      oppRay_ne_coneRays F (T.baseCone l) (T.xIdx l) (T.yIdx l u hul)
        (by rw [T.coneRays_yIdx l u hul, ← hm_ur, e]; exact hm_X)
    obtain ⟨m_ut, hm_ut⟩ := F.adj_shares (T.rCone l) m_X m_ur hmur_ne
    rw [show F.coneRays (T.rCone l) m_ur = T.yRay u from hm_ur] at hm_ut
    let c4 : Fin 4 → ℝ := toReal (L.vertex σ_t + F.edgeStep σ_t m_ut)
    have hc4_L : c4 ∈ L.toSet := L.first_step_mem σ_t m_ut
    have hc4_sl : ∀ m : Fin 4, DR L (F.coneRays σ_t m) c4 = if m = m_ut then 1 else 0 := by
      intro m; dsimp only [c4]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_t m_ut)), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hc4_u : DR L (T.yRay u) c4 = 1 := by
      have h1 := hc4_sl m_ut; rw [show F.coneRays σ_t m_ut = T.yRay u from hm_ut] at h1
      simpa using h1
    have hc4_x : DR L T.xRay c4 = 0 := by
      rw [← hopp_rX]
      change DR L (F.coneRays σ_t (oppIdx F (T.rCone l) m_X)) c4 = 0
      rw [hc4_sl]
      have hne : oppIdx F (T.rCone l) m_X ≠ m_ut := fun e =>
        T.yRay_ne_xRay u (hm_ut.symm.trans (e ▸ hopp_rX))
      simp [hne]
    have hc4_v : DR L (T.yRay v) c4 = 0 := by
      obtain ⟨m_vr, hm_vr⟩ := F.adj_shares (T.wCone l) (T.wTIdx l) (T.wYIdx l v hvl) (T.wTIdx_ne_wYIdx hvl).symm
      rw [T.coneRays_wYIdx l v hvl] at hm_vr
      have hmvr_ne : m_vr ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.baseCone l) (T.xIdx l) (T.yIdx l v hvl)
          (by rw [T.coneRays_yIdx l v hvl, ← hm_vr, e]; exact hm_X)
      obtain ⟨m, hm⟩ := F.adj_shares (T.rCone l) m_X m_vr hmvr_ne
      rw [show F.coneRays (T.rCone l) m_vr = T.yRay v from hm_vr] at hm
      have h1 := hc4_sl m; rw [show F.coneRays σ_t m = T.yRay v from hm] at h1
      have hne : m ≠ m_ut := fun e => huv.symm (T.yRay_injective (hm.symm.trans (e ▸ hm_ut)))
      simpa [hne] using h1
    have hc4_S : DR L (T.secRay l) c4 = 0 := by
      have hsr_ne : oppIdx F (T.wCone l) (T.wTIdx l) ≠ m_X := fun e =>
        oppRay_ne_coneRays F (T.wCone l) (T.wTIdx l) (T.wXIdx l)
          (by rw [T.coneRays_wXIdx l, ← hm_X, ← e]; rfl)
      obtain ⟨m, hm⟩ := F.adj_shares (T.rCone l) m_X (oppIdx F (T.wCone l) (T.wTIdx l)) hsr_ne
      change F.coneRays σ_t m = T.secRay l at hm
      have h1 := hc4_sl m; rw [hm] at h1
      have hne : m ≠ m_ut := fun e =>
        oppRay_ne_coneRays F (T.wCone l) (T.wTIdx l) (T.wYIdx l u hul)
          (by rw [T.coneRays_wYIdx l u hul, ← hm_ut, ← e]; exact hm)
      simpa [hne] using h1
    have hc4_X : DR L (T.primRay l) c4 = (D_L : ℝ) + 1 := by
      rw [hX_uv c4, hc4_x, hc4_u, hc4_v]; ring
    have hc4_t : DR L T.tRay c4 = (m_L : ℝ) + (T.qSec l : ℝ) * ((D_L : ℝ) + 1) - 1 := by
      have h := hS_uv c4; rw [hc4_S, hc4_u, hc4_v, hc4_X] at h; linarith
    have hDL_ge1 : (1 : ℝ) ≤ (D_L : ℝ) := by exact_mod_cast hDL1
    have hD1_pos : (0 : ℝ) < (D_L : ℝ) + 1 := by linarith
    have hD1_ne : (D_L : ℝ) + 1 ≠ 0 := ne_of_gt hD1_pos
    let lx : ℝ := (X_val : ℝ) / ((D_L : ℝ) + 1)
    have hlx0 : 0 ≤ lx := div_nonneg (by exact_mod_cast hX0) (le_of_lt hD1_pos)
    have hlx1 : lx ≤ 1 := (div_le_one hD1_pos).mpr (by exact_mod_cast hXle)
    let p_bot : Fin 4 → ℝ := (1 - lx) • c1 + lx • c3
    let p_top : Fin 4 → ℝ := (1 - lx) • c2 + lx • c4
    have hpbot_L : p_bot ∈ L.toSet := L.convex_toSet hc1_L hc3_L (by linarith) hlx0 (by ring)
    have hptop_L : p_top ∈ L.toSet := L.convex_toSet hc2_L hc4_L (by linarith) hlx0 (by ring)
    have hpbot_X : DR L (T.primRay l) p_bot = (X_val : ℝ) := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_X, hc3_X]
      dsimp only [lx]; field_simp [hD1_ne]; ring
    have hpbot_t : DR L T.tRay p_bot = 0 := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_t, hc3_t]; ring
    have hpbot_u : DR L (T.yRay u) p_bot = 1 := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_u, hc3_u]; ring
    have hpbot_v : DR L (T.yRay v) p_bot = 0 := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_v, hc3_v]; ring
    have hptop_X : DR L (T.primRay l) p_top = (X_val : ℝ) := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc2_X, hc4_X]
      dsimp only [lx]; field_simp [hD1_ne]; ring
    have hptop_t : DR L T.tRay p_top = (m_L : ℝ) + (T.qSec l : ℝ) * (X_val : ℝ) - 1 := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc2_t, hc4_t]
      dsimp only [lx]; field_simp [hD1_ne]; ring
    have hptop_u : DR L (T.yRay u) p_top = 1 := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc2_u, hc4_u]; ring
    have hptop_v : DR L (T.yRay v) p_top = 0 := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc2_v, hc4_v]; ring
    have hptR_ex : ∃ pt ∈ L.toSet, DR L (T.primRay l) pt = (X_val : ℝ) ∧
        DR L T.tRay pt = (t_val : ℝ) ∧ DR L (T.yRay u) pt = 1 ∧ DR L (T.yRay v) pt = 0 := by
      by_cases ht0' : t_val = 0
      · subst ht0'; exact ⟨p_bot, hpbot_L, hpbot_X, by simpa using hpbot_t, hpbot_u, hpbot_v⟩
      · set T_top : ℝ := (m_L : ℝ) + (T.qSec l : ℝ) * (X_val : ℝ) - 1
        have ht_pos : (0 : ℝ) < (t_val : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < t_val)
        have hT_ge : (t_val : ℝ) ≤ T_top := by
          have h : (t_val : ℝ) ≤ ((m_L + T.qSec l * X_val - 1 : ℤ) : ℝ) := by exact_mod_cast htle
          push_cast at h; exact h
        have hT_pos : 0 < T_top := by linarith
        have hT_ne : T_top ≠ 0 := ne_of_gt hT_pos
        let lt : ℝ := (t_val : ℝ) / T_top
        have hlt0 : 0 ≤ lt := div_nonneg (le_of_lt ht_pos) (le_of_lt hT_pos)
        have hlt1 : lt ≤ 1 := (div_le_one hT_pos).mpr hT_ge
        let pt : Fin 4 → ℝ := (1 - lt) • p_bot + lt • p_top
        refine ⟨pt, L.convex_toSet hpbot_L hptop_L (by linarith) hlt0 (by ring), ?_, ?_, ?_, ?_⟩
        · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpbot_X, hptop_X]; ring
        · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpbot_t, hptop_t]
          change (1 - (t_val : ℝ) / T_top) * 0 + (t_val : ℝ) / T_top * T_top = (t_val : ℝ)
          rw [mul_zero, zero_add, div_mul_cancel₀ _ hT_ne]
        · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpbot_u, hptop_u]; ring
        · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpbot_v, hptop_v]; ring
    obtain ⟨pt, hptL, hptX, hptt, hptu, hptv⟩ := hptR_ex
    let coords : Fin 4 → ℤ := fun idx =>
      if idx = T.wXIdx l then X_val else if idx = T.wTIdx l then t_val
      else if idx = T.wYIdx l u hul then 1 else 0
    have hcoords : ∀ idx : Fin 4, DR L (F.coneRays (T.wCone l) idx) pt = (coords idx : ℝ) := by
      intro idx
      let π := equivOfFour (T.wXIdx l) (T.wTIdx l) (T.wYIdx l u hul) (T.wYIdx l v hvl)
        (T.wXIdx_ne_wTIdx l) (T.wXIdx_ne_wYIdx hul) (T.wXIdx_ne_wYIdx hvl)
        (T.wTIdx_ne_wYIdx hul) (T.wTIdx_ne_wYIdx hvl) (T.wYIdx_ne_wYIdx hul hvl huv)
      obtain ⟨k, rfl⟩ := π.surjective idx
      fin_cases k
      · change DR L (F.coneRays (T.wCone l) (T.wXIdx l)) pt = (coords (T.wXIdx l) : ℝ)
        simp only [T.coneRays_wXIdx, coords, ↓reduceIte]; exact hptX
      · change DR L (F.coneRays (T.wCone l) (T.wTIdx l)) pt = (coords (T.wTIdx l) : ℝ)
        simp only [T.coneRays_wTIdx, coords, (T.wXIdx_ne_wTIdx l).symm, ↓reduceIte]; exact hptt
      · change DR L (F.coneRays (T.wCone l) (T.wYIdx l u hul)) pt = (coords (T.wYIdx l u hul) : ℝ)
        simp only [T.coneRays_wYIdx, coords, (T.wXIdx_ne_wYIdx hul).symm,
          (T.wTIdx_ne_wYIdx hul).symm, ↓reduceIte, Int.cast_one]; exact hptu
      · change DR L (F.coneRays (T.wCone l) (T.wYIdx l v hvl)) pt = (coords (T.wYIdx l v hvl) : ℝ)
        simp only [T.coneRays_wYIdx, coords, (T.wXIdx_ne_wYIdx hvl).symm,
          (T.wTIdx_ne_wYIdx hvl).symm, T.wYIdx_ne_wYIdx hvl hul huv.symm, ↓reduceIte, Int.cast_zero]
        exact hptv
    obtain ⟨heq, hin⟩ := inP_of_mem_toSet_int_slacks hptL coords hcoords
    refine ⟨chartPt L (T.wCone l) coords, hin, ?_, ?_, ?_, ?_⟩
    · have h : (D L (T.primRay l) (chartPt L (T.wCone l) coords) : ℝ) = (X_val : ℝ) := by
        rw [← DR_toReal, heq, hptX]
      exact_mod_cast h
    · have h : (D L T.tRay (chartPt L (T.wCone l) coords) : ℝ) = (t_val : ℝ) := by
        rw [← DR_toReal, heq, hptt]
      exact_mod_cast h
    · have h : (D L (T.yRay u) (chartPt L (T.wCone l) coords) : ℝ) = 1 := by
        rw [← DR_toReal, heq, hptu]
      exact_mod_cast h
    · have h : (D L (T.yRay v) (chartPt L (T.wCone l) coords) : ℝ) = 0 := by
        rw [← DR_toReal, heq, hptv]
      exact_mod_cast h
  set HX := D (P.add Q) (T.primRay l) z
  set Ht := D (P.add Q) T.tRay z
  have hHX0 : 0 ≤ HX := hz (T.primRay l)
  have hHt0 : 0 ≤ Ht := hz T.tRay
  have hHX_le : HX ≤ (T.xLen P l + 1) + (T.xLen Q l + 1) := by
    have h := hX_eq (P.add Q) z
    have hadd_D : T.xLen (P.add Q) l = T.xLen P l + T.xLen Q l := by
      simp only [xLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hadd_D, hHi1, hHk1] at h
    have hHx0 := hz T.xRay; dsimp only [HX]; omega
  let XP : ℤ := min HX (T.xLen P l + 1)
  let XQ : ℤ := HX - XP
  have hXP0 : 0 ≤ XP := le_min hHX0 (by have := T.xLen_pos P l; omega)
  have hXPle : XP ≤ T.xLen P l + 1 := min_le_right _ _
  have hXQ0 : 0 ≤ XQ := by dsimp only [XQ, XP]; omega
  have hXQle : XQ ≤ T.xLen Q l + 1 := by have := T.xLen_pos Q l; dsimp only [XQ, XP]; omega
  have hX_sum : XP + XQ = HX := by dsimp only [XQ]; ring
  set mP := P.edgeLength (T.wCone l) (T.wTIdx l)
  set mQ := Q.edgeLength (T.wCone l) (T.wTIdx l)
  have hcapP : 0 ≤ mP + T.qSec l * XP - 1 := by have := P.edgeLength_pos (T.wCone l) (T.wTIdx l); nlinarith
  have hcapQ : 0 ≤ mQ + T.qSec l * XQ - 1 := by have := Q.edgeLength_pos (T.wCone l) (T.wTIdx l); nlinarith
  have hHt_le : Ht ≤ (mP + T.qSec l * XP - 1) + (mQ + T.qSec l * XQ - 1) := by
    have h := hS_eq (P.add Q) z
    have hadd_m : (P.add Q).edgeLength (T.wCone l) (T.wTIdx l) = mP + mQ := by
      simp only [mP, mQ, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hadd_m, hHi1, hHk1] at h
    have hHS0 := hz (T.secRay l)
    have hq_sum : T.qSec l * XP + T.qSec l * XQ = T.qSec l * HX := by rw [← hX_sum]; ring
    dsimp only [Ht, HX] at h hq_sum ⊢; omega
  let tP : ℤ := min Ht (mP + T.qSec l * XP - 1)
  let tQ : ℤ := Ht - tP
  have htP0 : 0 ≤ tP := le_min hHt0 hcapP
  have htPle : tP ≤ mP + T.qSec l * XP - 1 := min_le_right _ _
  have htQ0 : 0 ≤ tQ := by dsimp only [tQ, tP]; omega
  have htQle : tQ ≤ mQ + T.qSec l * XQ - 1 := by dsimp only [tQ, tP]; omega
  have ht_sum : tP + tQ = Ht := by dsimp only [tQ]; ring
  obtain ⟨p, hpP, hpX, hpt, hpi, hpk⟩ := htrap P i₀ k₀ hi₀l hk₀l hi₀k₀ hray_i₀ XP tP hXP0 hXPle htP0 htPle
  obtain ⟨q, hqQ, hqX, hqt, hqk, hqi⟩ := htrap Q k₀ i₀ hk₀l hi₀l hi₀k₀.symm hray_k₀ XQ tQ hXQ0 hXQle htQ0 htQle
  refine ⟨p, q, hpP, hqQ, ?_⟩
  rw [← chartPt_coords (P.add Q) (T.wCone l) (p + q),
      ← chartPt_coords (P.add Q) (T.wCone l) z]
  congr 1; funext idx
  let π := equivOfFour (T.wXIdx l) (T.wTIdx l) (T.wYIdx l i₀ hi₀l) (T.wYIdx l k₀ hk₀l)
    (T.wXIdx_ne_wTIdx l) (T.wXIdx_ne_wYIdx hi₀l) (T.wXIdx_ne_wYIdx hk₀l)
    (T.wTIdx_ne_wYIdx hi₀l) (T.wTIdx_ne_wYIdx hk₀l) (T.wYIdx_ne_wYIdx hi₀l hk₀l hi₀k₀)
  obtain ⟨k, rfl⟩ := π.surjective idx
  fin_cases k
  · change D (P.add Q) (F.coneRays (T.wCone l) (T.wXIdx l)) (p + q) =
      D (P.add Q) (F.coneRays (T.wCone l) (T.wXIdx l)) z
    rw [T.coneRays_wXIdx, D_add_pt_tri, hpX, hqX]; exact hX_sum
  · change D (P.add Q) (F.coneRays (T.wCone l) (T.wTIdx l)) (p + q) =
      D (P.add Q) (F.coneRays (T.wCone l) (T.wTIdx l)) z
    rw [T.coneRays_wTIdx, D_add_pt_tri, hpt, hqt]; exact ht_sum
  · change D (P.add Q) (F.coneRays (T.wCone l) (T.wYIdx l i₀ hi₀l)) (p + q) =
      D (P.add Q) (F.coneRays (T.wCone l) (T.wYIdx l i₀ hi₀l)) z
    rw [T.coneRays_wYIdx, D_add_pt_tri, hpi, hqi, hHi1]; ring
  · change D (P.add Q) (F.coneRays (T.wCone l) (T.wYIdx l k₀ hk₀l)) (p + q) =
      D (P.add Q) (F.coneRays (T.wCone l) (T.wYIdx l k₀ hk₀l)) z
    rw [T.coneRays_wYIdx, D_add_pt_tri, hpk, hqk, hHk1]; ring

/-- Helper for `double_contraction_box`: when `2 ≤ H_i` (`i ≠ l`) and `2 ≤ T.qSec l`,
    place `tetBox` on both `P` and `Q` using the `X = 1` simplex lift and convex interpolation! -/
private theorem double_contraction_tetBox (T : TriConfig F) (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hb : 1 ≤ T.b) (hc : 0 ≤ T.c)
    (hzero : T.c = 0 → ∀ r : Fin 3, T.IsOrdinary P Q r)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (hHx3 : 3 ≤ D (P.add Q) T.xRay z)
    {l i k : Fin 3} (hil : i ≠ l) (hkl : k ≠ l) (hik : i ≠ k)
    (hord_l : T.IsOrdinary P Q l) (hpl0 : T.p l = 0)
    (hβi : T.β l i = 1) (hβk : T.β l k = 1) (hq2 : 2 ≤ T.qSec l)
    (hray_i : oppRay F (T.wCone l) (T.wYIdx l i hil) = T.secRay l)
    (hray_k : oppRay F (T.wCone l) (T.wYIdx l k hkl) = T.secRay l)
    (hHi2 : 2 ≤ D (P.add Q) (T.yRay i) z) :
    HasBoxAt P Q z (T.baseCone l) := by
  let π := T.chartPerm l i k hil hkl hik
  have hX_ik : ∀ (L : SmoothPolytopeD F) (pt : Fin 4 → ℝ),
      DR L (T.primRay l) pt = (T.xLen L l : ℝ) - DR L T.xRay pt +
        DR L (T.yRay i) pt + DR L (T.yRay k) pt := by
    intro L pt; rw [T.DR_primRay_eq, hpl0, fin3_sum_three hil hkl hik, T.β_self, hβi, hβk]
    push_cast; ring
  have hbox_L : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ∀ S : Finset (Fin 4),
      InP L (chartPt L (T.baseCone l) (fun j => tetBox.pCorner S (π.symm j))) := by
    intro L hL S
    have htc := tetBox_corners S
    dsimp only at htc
    change InP L (chartPt L (T.baseCone l) (fun j => corner tetBox.p_sh tetBox.steps S (π.symm j)))
    generalize corner tetBox.p_sh tetBox.steps S = c at htc ⊢
    obtain ⟨hx0, hx2, ht01, hyi0, hyi2, hyk01, hsum1, hsum2, hc_x0, hc_x1, hc_x2⟩ := htc
    have hlift_c : (∃ pt ∈ L.toSet, DR L T.xRay pt = (c 0 : ℝ) ∧ DR L T.tRay pt = (c 1 : ℝ) ∧
        DR L (T.yRay i) pt = (c 2 : ℝ) ∧ DR L (T.yRay k) pt = (c 3 : ℝ)) →
        InP L (chartPt L (T.baseCone l) (fun j => c (π.symm j))) := by
      rintro ⟨pt, hptL, hpx, hpt, hpi, hpk⟩
      have hcoords : ∀ idx : Fin 4, DR L (F.coneRays (T.baseCone l) idx) pt = (c (π.symm idx) : ℝ) := by
        intro idx
        obtain ⟨u, rfl⟩ := π.surjective idx
        rw [Equiv.symm_apply_apply]
        fin_cases u
        · change DR L (F.coneRays (T.baseCone l) (T.xIdx l)) pt = (c 0 : ℝ)
          rw [T.coneRays_xIdx]; exact hpx
        · change DR L (F.coneRays (T.baseCone l) (T.tIdx l)) pt = (c 1 : ℝ)
          rw [T.coneRays_tIdx]; exact hpt
        · change DR L (F.coneRays (T.baseCone l) (T.yIdx l i hil)) pt = (c 2 : ℝ)
          rw [T.coneRays_yIdx]; exact hpi
        · change DR L (F.coneRays (T.baseCone l) (T.yIdx l k hkl)) pt = (c 3 : ℝ)
          rw [T.coneRays_yIdx]; exact hpk
      exact (inP_of_mem_toSet_int_slacks hptL (fun j => c (π.symm j)) hcoords).2
    have hmem_x1 : ∀ (t yi yk : ℤ), (t = 0 ∨ t = 1) → 0 ≤ yi → 0 ≤ yk → yi + yk ≤ 2 →
        ∃ pt ∈ L.toSet, DR L T.xRay pt = 1 ∧ DR L T.tRay pt = (t : ℝ) ∧
          DR L (T.yRay i) pt = (yi : ℝ) ∧ DR L (T.yRay k) pt = (yk : ℝ) := by
      intro t yi yk ht_01 hyi0' hyk0' hysum_le
      let Y : Fin 3 → ℝ := fun r =>
        if r = i then (yi : ℝ) else if r = k then (yk : ℝ)
        else (T.a L : ℝ) + (T.b : ℝ) + (T.c : ℝ) * (t : ℝ) - (yi : ℝ) - (yk : ℝ)
      have hY_i : Y i = (yi : ℝ) := by simp [Y]
      have hY_k : Y k = (yk : ℝ) := by simp [Y, hik.symm]
      have hY_l : Y l = (T.a L : ℝ) + (T.b : ℝ) + (T.c : ℝ) * (t : ℝ) - (yi : ℝ) - (yk : ℝ) := by
        simp [Y, hil.symm, hkl.symm]
      have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
        rcases (show r = l ∨ r = i ∨ r = k by omega) with rfl | rfl | rfl
        · rw [hY_l]
          have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
          have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
          have hc' : (0 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
          have ht' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t)
          have hle' : (yi : ℝ) + (yk : ℝ) ≤ 2 := by exact_mod_cast hysum_le
          nlinarith
        · rw [hY_i]; exact_mod_cast hyi0'
        · rw [hY_k]; exact_mod_cast hyk0'
      have hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.b : ℝ) + (T.c : ℝ) * (t : ℝ) := by
        rw [fin3_sum_three hil hkl hik, hY_l, hY_i, hY_k]; ring
      rcases ht_01 with rfl | rfl
      · obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_10 L (by omega) Y hY0 (by simpa using hYsum)
        exact ⟨pt, hptL, hpx, by simpa using hpt, by rw [hpy i, hY_i], by rw [hpy k, hY_k]⟩
      · have hcond : (∀ r : Fin 3, T.IsOrdinary P Q r) ∨ (∃ o : Fin 3, T.IsOrdinary P Q o ∧ 1 ≤ Y o) := by
          by_cases hc0 : T.c = 0
          · exact Or.inl (hzero hc0)
          · refine Or.inr ⟨l, hord_l, ?_⟩
            rw [hY_l]
            have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
            have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
            have hc1 : (1 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast (by omega : 1 ≤ T.c)
            have hle' : (yi : ℝ) + (yk : ℝ) ≤ 2 := by exact_mod_cast hysum_le
            push_cast; linarith
        obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.section_11_mem (by omega) hc hL Y hY0 (by simpa using hYsum) hcond
        exact ⟨pt, hptL, hpx, by simpa using hpt, by rw [hpy i, hY_i], by rw [hpy k, hY_k]⟩
    apply hlift_c
    rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with hcx | hcx | hcx
    · have hsum_eq1 : c 2 + c 3 = 1 := by rcases hc_x0 hcx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      let Y : Fin 3 → ℝ := fun r =>
        if r = i then (c 2 : ℝ) else if r = k then (c 3 : ℝ)
        else (T.a L : ℝ) + (T.c : ℝ) * (c 1 : ℝ) - 1
      have hY_i : Y i = (c 2 : ℝ) := by simp [Y]
      have hY_k : Y k = (c 3 : ℝ) := by simp [Y, hik.symm]
      have hY_l : Y l = (T.a L : ℝ) + (T.c : ℝ) * (c 1 : ℝ) - 1 := by simp [Y, hil.symm, hkl.symm]
      have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
        rcases (show r = l ∨ r = i ∨ r = k by omega) with rfl | rfl | rfl
        · rw [hY_l]
          have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
          have hc' : (0 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
          have ht' : (0 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ c 1)
          nlinarith
        · rw [hY_i]; exact_mod_cast hyi0
        · rw [hY_k]; exact_mod_cast (by omega : (0 : ℤ) ≤ c 3)
      have hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.c : ℝ) * (c 1 : ℝ) := by
        rw [fin3_sum_three hil hkl hik, hY_l, hY_i, hY_k]
        have h1 : (c 2 : ℝ) + (c 3 : ℝ) = 1 := by exact_mod_cast hsum_eq1
        linarith
      rcases ht01 with hct | hct
      · obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_00 L Y hY0 (by simpa [hct] using hYsum)
        exact ⟨pt, hptL, by simpa [hcx] using hpx, by simpa [hct] using hpt,
          by rw [hpy i, hY_i], by rw [hpy k, hY_k]⟩
      · obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_01 L hc Y hY0 (by simpa [hct] using hYsum)
        exact ⟨pt, hptL, by simpa [hcx] using hpx, by simpa [hct] using hpt,
          by rw [hpy i, hY_i], by rw [hpy k, hY_k]⟩
    · rw [hcx]; simpa using hmem_x1 (c 1) (c 2) (c 3) ht01 hyi0 (by omega) hsum2
    · have hsum_eq2 : c 2 + c 3 = 2 := by rcases hc_x2 hcx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      set m_L := L.edgeLength (T.wCone l) (T.wTIdx l)
      set M : ℝ := (m_L : ℝ) + (T.qSec l : ℝ)
      have hM_ge3 : (3 : ℝ) ≤ M := by
        have hm1 : (1 : ℝ) ≤ (m_L : ℝ) := by exact_mod_cast L.edgeLength_pos (T.wCone l) (T.wTIdx l)
        have hq2r : (2 : ℝ) ≤ (T.qSec l : ℝ) := by exact_mod_cast hq2
        dsimp only [M]; linarith
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let pt_0 : Fin 4 → ℝ := toReal (L.vertex (T.wCone l) + F.edgeStep (T.wCone l) (T.wXIdx l))
      have hpt0_L : pt_0 ∈ L.toSet := L.first_step_mem (T.wCone l) (T.wXIdx l)
      have hpt0_sl : ∀ m : Fin 4, DR L (F.coneRays (T.wCone l) m) pt_0 = if m = T.wXIdx l then 1 else 0 := by
        intro m; dsimp only [pt_0]
        rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep (T.wCone l) (T.wXIdx l))), DR_add_smul_int, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hpt0_X : DR L (T.primRay l) pt_0 = 1 := by rw [← T.coneRays_wXIdx l, hpt0_sl]; simp
      have hpt0_t : DR L T.tRay pt_0 = 0 := by rw [← T.coneRays_wTIdx l, hpt0_sl]; simp [(T.wXIdx_ne_wTIdx l).symm]
      have hpt0_i : DR L (T.yRay i) pt_0 = 0 := by rw [← T.coneRays_wYIdx l i hil, hpt0_sl]; simp [(T.wXIdx_ne_wYIdx hil).symm]
      have hpt0_k : DR L (T.yRay k) pt_0 = 0 := by rw [← T.coneRays_wYIdx l k hkl, hpt0_sl]; simp [(T.wXIdx_ne_wYIdx hkl).symm]
      obtain ⟨⟨pt_t, hptt_L, hptt_X, hptt_t, hptt_i, hptt_k⟩,
              ⟨pt_i, hpti_L, hpti_X, hpti_t, hpti_i, hpti_k⟩⟩ := T.collapse_X1_corner_lifts L hil hray_i
      obtain ⟨_, ⟨pt_k, hptk_L, hptk_X, hptk_t, hptk_k, hptk_i⟩⟩ := T.collapse_X1_corner_lifts L hkl hray_k
      let w : Fin 4 → ℝ := ![(M - (c 1 : ℝ) - (c 2 : ℝ) - (c 3 : ℝ)) / M, (c 1 : ℝ) / M,
        (c 2 : ℝ) / M, (c 3 : ℝ) / M]
      let pts : Fin 4 → Fin 4 → ℝ := ![pt_0, pt_t, pt_i, pt_k]
      have hw0 : ∀ idx ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w idx := fun idx _ => by
        fin_cases idx
        · refine div_nonneg ?_ (le_of_lt hM_pos)
          have hle3 : (c 1 : ℝ) + (c 2 : ℝ) + (c 3 : ℝ) ≤ 3 := by exact_mod_cast (by omega : c 1 + c 2 + c 3 ≤ 3)
          linarith
        · exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ c 1)) (le_of_lt hM_pos)
        · exact div_nonneg (by exact_mod_cast hyi0) (le_of_lt hM_pos)
        · exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ c 3)) (le_of_lt hM_pos)
      have hw1 : ∑ idx : Fin 4, w idx = 1 := by
        rw [Fin.sum_univ_four]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hM_ne]; ring
      have hpts_L : ∀ idx ∈ (Finset.univ : Finset (Fin 4)), pts idx ∈ L.toSet := fun idx _ => by
        fin_cases idx; exact hpt0_L; exact hptt_L; exact hpti_L; exact hptk_L
      let pt_hi : Fin 4 → ℝ := ∑ idx : Fin 4, w idx • pts idx
      have hpthi_L : pt_hi ∈ L.toSet := L.convex_toSet.sum_mem hw0 hw1 hpts_L
      have hpthi_X : DR L (T.primRay l) pt_hi = 1 := by
        dsimp only [pt_hi]; rw [DR_sum_convex Finset.univ L _ w hw1, Fin.sum_univ_four]
        simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hpt0_X, hptt_X, hpti_X, hptk_X]
        field_simp [hM_ne]; ring
      have hpthi_t : DR L T.tRay pt_hi = (c 1 : ℝ) := by
        dsimp only [pt_hi]; rw [DR_sum_convex Finset.univ L _ w hw1, Fin.sum_univ_four]
        simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hpt0_t, hptt_t, hpti_t, hptk_t]
        change (M - ↑(c 1) - ↑(c 2) - ↑(c 3)) / M * 0 + ↑(c 1) / M * M + ↑(c 2) / M * 0 + ↑(c 3) / M * 0 = ↑(c 1)
        field_simp [hM_ne]; ring
      have hpthi_i : DR L (T.yRay i) pt_hi = (c 2 : ℝ) := by
        dsimp only [pt_hi]; rw [DR_sum_convex Finset.univ L _ w hw1, Fin.sum_univ_four]
        simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hpt0_i, hptt_i, hpti_i, hptk_i i hil hik]
        change (M - ↑(c 1) - ↑(c 2) - ↑(c 3)) / M * 0 + ↑(c 1) / M * 0 + ↑(c 2) / M * M + ↑(c 3) / M * 0 = ↑(c 2)
        field_simp [hM_ne]; ring
      have hpthi_k : DR L (T.yRay k) pt_hi = (c 3 : ℝ) := by
        dsimp only [pt_hi]; rw [DR_sum_convex Finset.univ L _ w hw1, Fin.sum_univ_four]
        simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hpt0_k, hptt_k k hkl hik.symm, hpti_k k hkl hik.symm, hptk_k]
        change (M - ↑(c 1) - ↑(c 2) - ↑(c 3)) / M * 0 + ↑(c 1) / M * 0 + ↑(c 2) / M * 0 + ↑(c 3) / M * M = ↑(c 3)
        field_simp [hM_ne]; ring
      have hpthi_x : DR L T.xRay pt_hi = (T.xLen L l : ℝ) + 1 := by
        have h := hX_ik L pt_hi; rw [hpthi_X, hpthi_i, hpthi_k] at h
        have h2 : (c 2 : ℝ) + (c 3 : ℝ) = 2 := by exact_mod_cast hsum_eq2
        linarith
      obtain ⟨pt_lo, hptlo_L, hptlo_x, hptlo_t, hptlo_i, hptlo_k⟩ :=
        hmem_x1 (c 1) (c 2) (c 3) ht01 hyi0 (by omega) hsum2
      have hDL1 : (1 : ℝ) ≤ (T.xLen L l : ℝ) := by exact_mod_cast T.xLen_pos L l
      have hDL_pos : (0 : ℝ) < (T.xLen L l : ℝ) := by linarith
      have hDL_ne : (T.xLen L l : ℝ) ≠ 0 := ne_of_gt hDL_pos
      let lam : ℝ := 1 / (T.xLen L l : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hDL_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hDL_pos).mpr hDL1
      let pt : Fin 4 → ℝ := (1 - lam) • pt_lo + lam • pt_hi
      refine ⟨pt, L.convex_toSet hptlo_L hpthi_L (by linarith) hlam0 (by ring), ?_, ?_, ?_, ?_⟩
      · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptlo_x, hpthi_x, hcx]
        dsimp only [lam]; push_cast; field_simp [hDL_ne]; ring
      · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptlo_t, hpthi_t]; ring
      · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptlo_i, hpthi_i]; ring
      · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hptlo_k, hpthi_k]; ring
  refine ⟨tetBox, π, hbox_L P (Or.inl rfl), hbox_L Q (Or.inr rfl), fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z
    rw [T.coneRays_xIdx]; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z
    rw [T.coneRays_tIdx]; exact hpos T.tRay
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l i hil)) z
    rw [T.coneRays_yIdx]; exact hHi2
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l k hkl)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay k)

/-- **Section 10.3 — Unified Proposition `extras-prop` (`double_contraction_box`):**
    Works for BOTH `c > 0` AND `c = 0` (when all labels are ordinary), and for ALL `D_Q ≥ 1`!
    Given `b ≥ 1`, `c ≥ 0` (`c = 0 → ∀ r, IsOrdinary P Q r`), `H_x ≥ 3`, `hpos`, `¬ SumTwoNarrow P`,
    and a unit-coefficient double contraction at the ordinary starting label `l` on `P`,
    either `Split P Q z` (when `H_i + H_k ≤ 2`, via Eq. `(outside)` on the marked tetrahedron `X = 0`)
    or `HasBoxAt P Q z (T.baseCone l)` (via `tetBox` from `Oda4D.BoxTemplates`). -/
theorem double_contraction_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hzero : T.c = 0 → ∀ r : Fin 3, T.IsOrdinary P Q r)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHx3 : 3 ≤ D (P.add Q) T.xRay z) (hNP : ¬ SumTwoNarrow P)
    {l : Fin 3} (hord_l : T.IsOrdinary P Q l) (hdc : T.IsUnitDoubleContraction P l) :
    Split P Q z ∨ HasBoxAt P Q z (T.baseCone l) := by
  obtain ⟨i₀, k₀, hi₀l, hk₀l, hi₀k₀, _⟩ := fin3_other_two l
  obtain ⟨hPstop1, hPcol_all⟩ := hdc
  have hcol_i₀ : T.CollapsesAt P l i₀ hi₀l := (hPcol_all i₀ hi₀l).1
  have hcol_k₀ : T.CollapsesAt P l k₀ hk₀l := (hPcol_all k₀ hk₀l).1
  have hβi₀ : T.β l i₀ = 1 := (hPcol_all i₀ hi₀l).2
  have hβk₀ : T.β l k₀ = 1 := (hPcol_all k₀ hk₀l).2
  obtain ⟨hPm1, _, _, hPD1, hpl0, hq1, hc_col, _, _⟩ :=
    T.collapse_geometry P (by omega) hc hi₀l hord_l.1 hPstop1 hcol_i₀
  have hci₀ : T.cSec0 l i₀ = -1 := hc_col i₀ hi₀l hcol_i₀
  have hck₀ : T.cSec0 l k₀ = -1 := hc_col k₀ hk₀l hcol_k₀
  have hray_i₀ : oppRay F (T.wCone l) (T.wYIdx l i₀ hi₀l) = T.secRay l :=
    ((T.collapsesAt_iff_fan P hi₀l).mp hcol_i₀).2
  have hray_k₀ : oppRay F (T.wCone l) (T.wYIdx l k₀ hk₀l) = T.secRay l :=
    ((T.collapsesAt_iff_fan P hk₀l).mp hcol_k₀).2
  have hq2 : 2 ≤ T.qSec l := by
    by_contra hlt
    have hq_eq1 : T.qSec l = 1 := by omega
    apply hNP
    have hsum : ∀ p : Fin 4 → ℤ, D P (T.secRay l) p + D P T.xRay p + D P T.tRay p = 2 := by
      intro p
      rw [T.D_secRay_eq, T.D_primRay_eq, hpl0, hPm1, hPD1, hq_eq1,
        fin3_sum_three hi₀l hk₀l hi₀k₀, fin3_sum_three hi₀l hk₀l hi₀k₀,
        T.cSec0_self, T.β_self, hci₀, hck₀, hβi₀, hβk₀]
      ring
    have hne_x : T.secRay l ≠ T.xRay := fun e => by
      have h := hsum (P.vertex (T.baseCone l))
      rw [e, ← T.coneRays_xIdx l, D_tight, ← T.coneRays_tIdx l, D_tight] at h; omega
    have hne_t : T.secRay l ≠ T.tRay := fun e => by
      have h := hsum (P.vertex (T.baseCone l))
      rw [e, ← T.coneRays_xIdx l, D_tight, ← T.coneRays_tIdx l, D_tight] at h; omega
    exact sumTwoNarrow_of_three hne_x hne_t T.xRay_ne_tRay hsum
  by_cases hH_small : D (P.add Q) (T.yRay i₀) z + D (P.add Q) (T.yRay k₀) z ≤ 2
  · exact Or.inl (T.double_contraction_split_small P Q z hb hc hz hpos hi₀l hk₀l hi₀k₀
      hord_l hPstop1 hcol_i₀ hcol_k₀ hβi₀ hβk₀ hH_small)
  · right
    by_cases hi2 : 2 ≤ D (P.add Q) (T.yRay i₀) z
    · exact T.double_contraction_tetBox P Q z hb hc hzero hpos hHx3
        hi₀l hk₀l hi₀k₀ hord_l hpl0 hβi₀ hβk₀ hq2 hray_i₀ hray_k₀ hi2
    · exact T.double_contraction_tetBox P Q z hb hc hzero hpos hHx3
        hk₀l hi₀l hi₀k₀.symm hord_l hpl0 hβk₀ hβi₀ hq2 hray_k₀ hray_i₀ (by omega)

/-- Symmetric wrapper of `double_contraction_box` handling a unit-coefficient double contraction
    on EITHER `P` or `Q`. -/
theorem double_contraction_box_symm (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 0 ≤ T.c) (hzero : T.c = 0 → ∀ r : Fin 3, T.IsOrdinary P Q r)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHx3 : 3 ≤ D (P.add Q) T.xRay z) (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    {l : Fin 3} (hord_l : T.IsOrdinary P Q l)
    (hdc : T.IsUnitDoubleContraction P l ∨ T.IsUnitDoubleContraction Q l) :
    Split P Q z ∨ HasBoxAt P Q z (T.baseCone l) := by
  rcases hdc with hdcP | hdcQ
  · exact T.double_contraction_box P Q z hb hc hzero hz hpos hHx3 hNP hord_l hdcP
  · have hres := T.double_contraction_box Q P z hb hc
      (fun hc0 r => T.isOrdinary_symm (hzero hc0 r))
      (fun r => by rw [D_add_comm_tri]; exact hz r)
      (fun r => by rw [D_add_comm_tri]; exact hpos r)
      (by rw [D_add_comm_tri]; exact hHx3)
      hNQ (T.isOrdinary_symm hord_l) hdcQ
    rcases hres with hsp | hbox
    · exact Or.inl hsp.flip
    · exact Or.inr hbox.symm

/-! ### 7. Sections 10.1–10.2 — `dirred`, Shifted/Plain Bases, and Two-Positive-Slopes Main Theorem -/

/-- A direction (`x`) is *short* for `(P, Q, z)` if on `P` or `Q` an ordinary label `j`
    admits a collapsed unit nondiagonal singleton `x ≤ 1 + y_i` with `H_i = 1`. -/
def IsShortDir (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) : Prop :=
  ∃ (L : SmoothPolytopeD F), (L = P ∨ L = Q) ∧
    ∃ (j i : Fin 3) (hij : i ≠ j), T.IsOrdinary P Q j ∧
      T.IsCollapsedUnitSingleton L j i hij ∧ D (P.add Q) (T.yRay i) z = 1

lemma isShortDir_symm (T : TriConfig F) {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (h : T.IsShortDir P Q z) : T.IsShortDir Q P z := by
  obtain ⟨L, hL, j, i, hij, hord, hcus, hHi⟩ := h
  exact ⟨L, hL.symm, j, i, hij, T.isOrdinary_symm hord, hcus, by rw [D_add_comm_tri]; exact hHi⟩

/-- **Section 10.1 Helper 1:** If BOTH `x` and `t` have `max = 1` on some side (with no two-level
    facet) and `H_x, H_t ≥ 3`, then every pure polygon contains `[1, 2]^2` by `polysq`, and
    `zeroMax1Other` (cost `(2, 2, 1, 1)`) gives a box at `T.baseCone l`. -/
theorem dirred_both_smallmax_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHx3 : 3 ≤ D (P.add Q) T.xRay z) (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hmax_x : (T.MaxXAtT0EqOne P ∧ ¬ TwoPlanes4D P T.xRay) ∨
              (T.MaxXAtT0EqOne Q ∧ ¬ TwoPlanes4D Q T.xRay))
    (hmax_t : (T.swap.MaxXAtT0EqOne P ∧ ¬ TwoPlanes4D P T.tRay) ∨
              (T.swap.MaxXAtT0EqOne Q ∧ ¬ TwoPlanes4D Q T.tRay))
    (l : Fin 3) :
    HasBoxAt P Q z (T.baseCone l) := by
  have hpr_x := match hmax_x with
    | Or.inl ⟨hm, h2⟩ => T.smallmax_prism P hb (by omega) hm h2
    | Or.inr ⟨hm, h2⟩ => T.smallmax_prism Q hb (by omega) hm h2
  have hpr_t := match hmax_t with
    | Or.inl ⟨hm, h2⟩ => T.swap.smallmax_prism P hc (show 0 ≤ T.swap.c by change 0 ≤ T.b; omega) hm h2
    | Or.inr ⟨hm, h2⟩ => T.swap.smallmax_prism Q hc (show 0 ≤ T.swap.c by change 0 ≤ T.b; omega) hm h2
  obtain ⟨_, _, hpx_all, hpx0, _, _, _, hfull_x, _⟩ := hpr_x
  obtain ⟨_, _, hpt_all, hpt0, _, _, _, _, _⟩ := hpr_t
  obtain ⟨s, m, hsl, hml, hsm, _⟩ := fin3_other_two l
  let π := T.chartPerm l s m hsl hml hsm
  have hbox_L : ∀ L : SmoothPolytopeD F, ∀ S : Finset (Fin 4),
      InP L (chartPt L (T.baseCone l) (fun j => zeroMax1Other.pCorner S (π.symm j))) := by
    intro L S
    have hzc := zeroMax1Other_corners S
    dsimp only at hzc
    change InP L (chartPt L (T.baseCone l) (fun j => corner zeroMax1Other.p_sh zeroMax1Other.steps S (π.symm j)))
    generalize corner zeroMax1Other.p_sh zeroMax1Other.steps S = c at hzc ⊢
    obtain ⟨hx0, hx2, ht0, ht2, hs01, hm01, hcx_lo, hcx_hi, hct_lo, hct_hi⟩ := hzc
    apply T.inP_baseCone_of_slice L l s m hsl hml hsm c
    let Y : Fin 3 → ℝ := fun r =>
      if r = s then (c 2 : ℝ) else if r = m then (c 3 : ℝ)
      else (T.a L : ℝ) + (T.b : ℝ) * (c 0 : ℝ) + (T.c : ℝ) * (c 1 : ℝ) - (c 2 : ℝ) - (c 3 : ℝ)
    have hYs : Y s = (c 2 : ℝ) := by simp [Y]
    have hYm : Y m = (c 3 : ℝ) := by simp [Y, hsm.symm]
    have hYl : Y l = (T.a L : ℝ) + (T.b : ℝ) * (c 0 : ℝ) + (T.c : ℝ) * (c 1 : ℝ) - (c 2 : ℝ) - (c 3 : ℝ) := by
      simp [Y, hsl.symm, hml.symm]
    have hYsum : ∑ r : Fin 3, Y r = (T.a L : ℝ) + (T.b : ℝ) * (c 0 : ℝ) + (T.c : ℝ) * (c 1 : ℝ) := by
      rw [fin3_sum_three hsl hml hsm, hYl, hYs, hYm]; ring
    have ha : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
    have hb' : (1 : ℝ) ≤ (T.b : ℝ) := by exact_mod_cast hb
    have hc' : (1 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = s ∨ r = m by omega) with rfl | rfl | rfl
      · rw [hYl]
        rcases hs01 with hs0 | hs1
        · have hx0' : (0 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast hx0
          have ht0' : (0 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast ht0
          have hm1 : (c 3 : ℝ) ≤ 1 := by exact_mod_cast (by omega : c 3 ≤ 1)
          rw [hs0]; push_cast; nlinarith
        · have hx1' : (1 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ c 0)
          have ht1' : (1 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ c 1)
          have hm1 : (c 3 : ℝ) ≤ 1 := by exact_mod_cast (by omega : c 3 ≤ 1)
          rw [hs1]; push_cast; nlinarith
      · rw [hYs]; exact_mod_cast (by omega : (0 : ℤ) ≤ c 2)
      · rw [hYm]; exact_mod_cast (by omega : (0 : ℤ) ≤ c 3)
    rcases hs01 with hs0 | hs1
    · have ht1 : (c 1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : c 1 ≤ 1)
      have hx1 : (c 0 : ℝ) ≤ 1 := by exact_mod_cast (by omega : c 0 ≤ 1)
      have hD1 : (1 : ℝ) ≤ (T.xLen L 0 : ℝ) := by exact_mod_cast T.xLen_pos L 0
      have hp1 : (1 : ℝ) ≤ (T.p 0 : ℝ) := by exact_mod_cast hpx0
      have ht0' : (0 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast ht0
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := hfull_x L (c 0 : ℝ) (c 1 : ℝ) Y ht0' ht1
        (by exact_mod_cast hx0) (by nlinarith) hY0 hYsum
      exact ⟨pt, hptL, hpx, hpt, by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
    · have hx1 : 1 ≤ c 0 := by omega
      have ht1 : 1 ≤ c 1 := by omega
      have htot_pos : (0 : ℝ) < (T.a L : ℝ) + (T.b : ℝ) * (c 0 : ℝ) + (T.c : ℝ) * (c 1 : ℝ) := by
        have hx1' : (1 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast hx1
        have ht1' : (1 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast ht1
        nlinarith
      have hpure_all : ∀ j : Fin 3, T.purePtR L j (c 0 : ℝ) (c 1 : ℝ) ∈ L.toSet := fun j => by
        have hin := T.pure_polysq_of_pos_slopes L j (by rw [hpx_all j]; exact hpx0)
          (by rw [hpt_all j]; exact hpt0) (c 0) (c 1) hx1 hx2 ht1 ht2
        rw [inP_iff, T.toReal_purePt] at hin; exact hin
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ :=
        T.full_section_of_pure_pts L (c 0 : ℝ) (c 1 : ℝ) htot_pos hpure_all Y hY0 hYsum
      exact ⟨pt, hptL, hpx, hpt, by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
  refine ⟨zeroMax1Other, π, hbox_L P, hbox_L Q, fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z
    rw [T.coneRays_xIdx]; omega
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z
    rw [T.coneRays_tIdx]; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l s hsl)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay s)
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l m hml)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay m)

/-- **Section 10.1 Helper 2:** If `x` is short on `P` (`x ≤ 1 + y_i` with `H_i = 1`) and `H_t ≤ 2`,
    assign `(1, 1, y_i = 1)` to `P` and `(H_x - 1, H_t - 1, y_i = 0)` to `Q` to split `z`. -/
private theorem dirred_short_Ht_le_2_split_P (T : TriConfig F) (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (hz : InP (P.add Q) z)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (hHt2 : D (P.add Q) T.tRay z ≤ 2)
    {j i : Fin 3} (hij : i ≠ j) (hord_j : T.IsOrdinary P Q j)
    (hcus : T.IsCollapsedUnitSingleton P j i hij) (hHi1 : D (P.add Q) (T.yRay i) z = 1) :
    Split P Q z := by
  obtain ⟨m, hmj, hmi, _⟩ := fin3_third hij
  obtain ⟨hord_m, _, hpm_eq, hβm_eq, hxLen_m⟩ :=
    T.match_receivers_1 hb (by omega) (Or.inl rfl) hord_j hmj hmi hcus.1
  obtain ⟨_, _, _, hAP1, hpj0, _, _, _, _⟩ :=
    T.collapse_geometry P (by omega) (by omega) hij hord_j.1 hcus.2.1 hcus.2.2.1
  have hβji1 : T.β j i = 1 := hcus.2.2.2
  have hβjm0 : T.β j m = 0 := hcus.1.1.2.2.2 m hmj hmi
  have hprim_eq : ∀ (M : SmoothPolytopeD F) (p : Fin 4 → ℤ),
      D M (T.primRay j) p = T.xLen M j - D M T.xRay p + D M (T.yRay i) p := by
    intro M p
    rw [T.D_primRay_eq, hpj0, fin3_sum_three hij hmj hmi.symm, T.β_self, hβji1, hβjm0]; ring
  set Hx := D (P.add Q) T.xRay z
  set Ht := D (P.add Q) T.tRay z
  set AQ := T.xLen Q j
  have hHx_ge1 : 1 ≤ Hx := hpos T.xRay
  have hHt_ge1 : 1 ≤ Ht := hpos T.tRay
  have hHx_le : Hx ≤ 1 + AQ := by
    have h1 := hpos (T.primRay j)
    rw [hprim_eq (P.add Q) z] at h1
    have hadd_x : T.xLen (P.add Q) j = T.xLen P j + T.xLen Q j := by
      simp only [xLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hadd_x, hAP1, hHi1] at h1
    dsimp only [Hx, AQ] at h1 ⊢; omega
  set xQ := Hx - 1
  set tQ := Ht - 1
  have hxQ0 : 0 ≤ xQ := by omega
  have hxQle : xQ ≤ AQ := by omega
  have htQ01 : tQ = 0 ∨ tQ = 1 := by omega
  set Hyj := D (P.add Q) (T.yRay j) z
  set Hym := D (P.add Q) (T.yRay m) z
  have hHyj0 : 0 ≤ Hyj := hz (T.yRay j)
  have hHym0 : 0 ≤ Hym := hz (T.yRay m)
  set remP := T.a P + T.b + T.c - 1
  set remQ := T.a Q + T.b * xQ + T.c * tQ
  have hremP2 : 2 ≤ remP := by have := T.a_pos P; omega
  have hremQ1 : 1 ≤ remQ := by have := T.a_pos Q; nlinarith
  have hrem_sum : remP + remQ = Hyj + Hym := by
    have hm := T.mass_sum (P.add Q) z
    rw [fin3_sum_three hij hmj hmi.symm, T.a_add P Q, hHi1] at hm
    dsimp only [remP, remQ, xQ, tQ, Hx, Ht, Hyj, Hym] at hm ⊢; linarith
  let yPj : ℤ := min Hyj remP
  let yPm : ℤ := remP - yPj
  let yQj : ℤ := Hyj - yPj
  let yQm : ℤ := Hym - yPm
  have hyPj0 : 0 ≤ yPj := le_min hHyj0 (by omega)
  have hyPm0 : 0 ≤ yPm := by dsimp only [yPm, yPj]; omega
  have hyQj0 : 0 ≤ yQj := by dsimp only [yQj, yPj]; omega
  have hyQm0 : 0 ≤ yQm := by dsimp only [yQm, yPm, yPj]; omega
  have hyP_sum : yPj + yPm = remP := by dsimp only [yPm]; ring
  have hyQ_sum : yQj + yQm = remQ := by dsimp only [yQj, yQm, yPm]; linarith
  -- Construct `p ∈ P ∩ ℤ^4` at `(1, 1, y_i = 1, y_j = yPj, y_m = yPm)`.
  let YP : Fin 3 → ℝ := fun r =>
    if r = i then 1 else if r = j then (yPj : ℝ) else (yPm : ℝ)
  have hYP_i : YP i = 1 := by simp [YP]
  have hYP_j : YP j = (yPj : ℝ) := by simp [YP, hij.symm]
  have hYP_m : YP m = (yPm : ℝ) := by simp [YP, hmi, hmj]
  have hYP0 : ∀ r, 0 ≤ YP r := fun r => by
    rcases (show r = i ∨ r = j ∨ r = m by omega) with rfl | rfl | rfl
    · rw [hYP_i]; exact zero_le_one
    · rw [hYP_j]; exact_mod_cast hyPj0
    · rw [hYP_m]; exact_mod_cast hyPm0
  have hYP_sumR : ∑ r : Fin 3, YP r = (T.a P : ℝ) + (T.b : ℝ) + (T.c : ℝ) := by
    rw [fin3_sum_three hij hmj hmi.symm, hYP_i, hYP_j, hYP_m]
    have h : (yPj : ℝ) + (yPm : ℝ) = (T.a P : ℝ) + (T.b : ℝ) + (T.c : ℝ) - 1 := by
      have h' : ((yPj + yPm : ℤ) : ℝ) = ((T.a P + T.b + T.c - 1 : ℤ) : ℝ) := by exact_mod_cast hyP_sum
      push_cast at h'; exact h'
    linarith
  have hYP_cond : (∀ r : Fin 3, T.IsOrdinary P Q r) ∨ (∃ o : Fin 3, T.IsOrdinary P Q o ∧ 1 ≤ YP o) := by
    right
    by_cases hj1 : 1 ≤ yPj
    · exact ⟨j, hord_j, by rw [hYP_j]; exact_mod_cast hj1⟩
    · exact ⟨m, hord_m, by rw [hYP_m]; exact_mod_cast (by omega : 1 ≤ yPm)⟩
  obtain ⟨ptP, hptPL, hptPx, hptPt, hptPy⟩ :=
    T.section_11_mem (by omega) (by omega) (Or.inl rfl) YP hYP0 hYP_sumR hYP_cond
  let π := T.chartPerm j i m hij hmj hmi.symm
  let cP : Fin 4 → ℤ := ![1, 1, 1, yPm]
  have hp_in : InP P (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) :=
    T.inP_baseCone_of_slice P j i m hij hmj hmi.symm cP
      ⟨ptP, hptPL, by simpa [cP] using hptPx, by simpa [cP] using hptPt,
        by rw [hptPy i, hYP_i]; simp [cP], by rw [hptPy m, hYP_m]; simp [cP]⟩
  -- Construct `q ∈ Q ∩ ℤ^4` at `(xQ, tQ, y_i = 0, y_j = yQj, y_m = yQm)` via pure `j` and pure `m`.
  have hpure_Q : ∀ r : Fin 3, (r = j ∨ r = m) → T.purePtR Q r (xQ : ℝ) (tQ : ℝ) ∈ Q.toSet := by
    intro r hr
    have hAQ_r : T.xLen Q r = AQ := by rcases hr with rfl | rfl; rfl; exact hxLen_m Q
    have hpr0 : T.p r = 0 := by rcases hr with rfl | rfl; exact hpj0; rw [hpm_eq, hpj0]
    have hord_r : InP Q (T.purePt Q r 1 1) := by rcases hr with rfl | rfl; exact hord_j.2; exact hord_m.2
    rcases htQ01 with ht0 | ht1
    · rw [ht0, Int.cast_zero]
      exact T.purePtR_mem_xAxis Q r (by exact_mod_cast hxQ0) (by rw [hAQ_r]; exact_mod_cast hxQle)
    · rw [ht1, Int.cast_one]
      exact T.pure_interval_t1 Q hord_r (by exact_mod_cast hxQ0) (by rw [hAQ_r, hpr0]; push_cast; exact_mod_cast (by omega : xQ ≤ AQ + 0))
  have hremQ_pos : (0 : ℝ) < (remQ : ℝ) := by exact_mod_cast (by omega : 0 < remQ)
  have hremQ_ne : (remQ : ℝ) ≠ 0 := ne_of_gt hremQ_pos
  let wj : ℝ := (yQj : ℝ) / (remQ : ℝ)
  let wm : ℝ := (yQm : ℝ) / (remQ : ℝ)
  have hw_sum : wj + wm = 1 := by
    dsimp only [wj, wm]
    have h : (yQj : ℝ) + (yQm : ℝ) = (remQ : ℝ) := by exact_mod_cast hyQ_sum
    field_simp [hremQ_ne]; linarith
  let ptQ : Fin 4 → ℝ := wj • T.purePtR Q j (xQ : ℝ) (tQ : ℝ) + wm • T.purePtR Q m (xQ : ℝ) (tQ : ℝ)
  have hptQL : ptQ ∈ Q.toSet := Q.convex_toSet (hpure_Q j (Or.inl rfl)) (hpure_Q m (Or.inr rfl))
    (div_nonneg (by exact_mod_cast hyQj0) (le_of_lt hremQ_pos))
    (div_nonneg (by exact_mod_cast hyQm0) (le_of_lt hremQ_pos)) hw_sum
  have hptQx : DR Q T.xRay ptQ = (xQ : ℝ) := by
    dsimp only [ptQ]; rw [DR_convex_comb Q _ hw_sum, T.DR_xRay_purePtR, T.DR_xRay_purePtR]
    rw [← add_mul, hw_sum, one_mul]
  have hptQt : DR Q T.tRay ptQ = (tQ : ℝ) := by
    dsimp only [ptQ]; rw [DR_convex_comb Q _ hw_sum, T.DR_tRay_purePtR, T.DR_tRay_purePtR]
    rw [← add_mul, hw_sum, one_mul]
  have hptQi : DR Q (T.yRay i) ptQ = 0 := by
    dsimp only [ptQ]; rw [DR_convex_comb Q _ hw_sum, T.DR_yRay_purePtR_ne Q hij,
      T.DR_yRay_purePtR_ne Q hmi.symm]; ring
  have hptQm : DR Q (T.yRay m) ptQ = (yQm : ℝ) := by
    dsimp only [ptQ]; rw [DR_convex_comb Q _ hw_sum, T.DR_yRay_purePtR_ne Q hmj,
      T.DR_yRay_purePtR_self]
    have hremQ_eq : (T.a Q : ℝ) + (T.b : ℝ) * (xQ : ℝ) + (T.c : ℝ) * (tQ : ℝ) = (remQ : ℝ) := by
      dsimp only [remQ]; push_cast; ring
    rw [hremQ_eq]; dsimp only [wm]; field_simp [hremQ_ne]; ring
  let cQ : Fin 4 → ℤ := ![xQ, tQ, 0, yQm]
  have hq_in : InP Q (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) :=
    T.inP_baseCone_of_slice Q j i m hij hmj hmi.symm cQ
      ⟨ptQ, hptQL, by simpa [cQ] using hptQx, by simpa [cQ] using hptQt,
        by simpa [cQ] using hptQi, by simpa [cQ] using hptQm⟩
  refine ⟨chartPt P (T.baseCone j) (fun idx => cP (π.symm idx)),
          chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx)), hp_in, hq_in, ?_⟩
  have hπ := T.coneRays_chartPerm j i m hij hmj hmi.symm
  dsimp only at hπ
  refine T.eq_of_D_tri_eq (P.add Q) j ?_ ?_ ?_
  · rw [D_add_pt_tri,
      show D P T.xRay (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 0 from by rw [← hπ.1, D_chartPt_permuted],
      show D Q T.xRay (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 0 from by rw [← hπ.1, D_chartPt_permuted]]
    change 1 + (Hx - 1) = Hx; ring
  · rw [D_add_pt_tri,
      show D P T.tRay (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 1 from by rw [← hπ.2.1, D_chartPt_permuted],
      show D Q T.tRay (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 1 from by rw [← hπ.2.1, D_chartPt_permuted]]
    change 1 + (Ht - 1) = Ht; ring
  · intro r hrj
    rcases (show r = i ∨ r = m by omega) with hr | hr
    · subst r
      rw [D_add_pt_tri,
        show D P (T.yRay i) (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 2 from by rw [← hπ.2.2.1, D_chartPt_permuted],
        show D Q (T.yRay i) (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 2 from by rw [← hπ.2.2.1, D_chartPt_permuted], hHi1]
      rfl
    · subst r
      rw [D_add_pt_tri,
        show D P (T.yRay m) (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 3 from by rw [← hπ.2.2.2, D_chartPt_permuted],
        show D Q (T.yRay m) (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 3 from by rw [← hπ.2.2.2, D_chartPt_permuted]]
      change yPm + (Hym - yPm) = Hym; ring

/-- Symmetric wrapper of `dirred_short_Ht_le_2_split_P` when `IsShortDir T P Q z` and `H_t ≤ 2`. -/
theorem dirred_short_Ht_le_2_split (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (hz : InP (P.add Q) z)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (hHt2 : D (P.add Q) T.tRay z ≤ 2)
    (hshort : T.IsShortDir P Q z) :
    Split P Q z := by
  obtain ⟨L, hL, j, i, hij, hord, hcus, hHi⟩ := hshort
  rcases hL with hLP | hLQ
  · subst L; exact T.dirred_short_Ht_le_2_split_P P Q z hb hc hz hpos hHt2 hij hord hcus hHi
  · subst L; exact (T.dirred_short_Ht_le_2_split_P Q P z hb hc
      (fun r => by rw [D_add_comm_tri]; exact hz r)
      (fun r => by rw [D_add_comm_tri]; exact hpos r)
      (by rw [D_add_comm_tri]; exact hHt2)
      hij (T.isOrdinary_symm hord) hcus (by rw [D_add_comm_tri]; exact hHi)).flip

/-- **Section 10.1 Helper 3:** If BOTH `x` and `t` are short (`IsShortDir T` and `IsShortDir T.swap`),
    then the receivers `i ≠ k` are distinct, all 3 labels are ordinary, the third label `j` has full
    pure rectangle `[0, A_L] × [0, C_L]` on both sides, and releasing `y_i` on `P` and `y_k` on `Q`
    splits `z` directly! -/
private theorem dirred_both_short_split_P (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (hz : InP (P.add Q) z)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    {jx i : Fin 3} (hix : i ≠ jx) (hord_jx : T.IsOrdinary P Q jx)
    (hcus_x : T.IsCollapsedUnitSingleton P jx i hix) (hHi1 : D (P.add Q) (T.yRay i) z = 1)
    (hshort_t : T.swap.IsShortDir P Q z) :
    Split P Q z := by
  obtain ⟨Lt, hLt, jt, k, hkt, hord_jt_s, hcus_t, hHk1⟩ := hshort_t
  change D (P.add Q) (T.yRay k) z = 1 at hHk1
  have hord_jt : T.IsOrdinary P Q jt := (T.isOrdinary_swap P Q jt).mp hord_jt_s
  obtain ⟨_, _, htx_ge2, hAP_jx, hp_jx, _, _, _, _⟩ :=
    T.collapse_geometry P (by omega) (by omega) hix hord_jx.1 hcus_x.2.1 hcus_x.2.2.1
  have hLt_in : InP Lt (T.swap.purePt Lt jt 1 1) := by
    rcases hLt with rfl | rfl; exact hord_jt_s.1; exact hord_jt_s.2
  have hsw_b0 : 0 ≤ T.swap.b := by change 0 ≤ T.c; omega
  have hsw_c0 : 0 ≤ T.swap.c := by change 0 ≤ T.b; omega
  obtain ⟨_, _, _, hCL_jt, hp_jt, _, _, _, _⟩ :=
    T.swap.collapse_geometry Lt hsw_b0 hsw_c0 hkt hLt_in hcus_t.2.1 hcus_t.2.2.1
  -- Step 1: Show `k ≠ i` (else `T.swap.p jx = 0` places `(1, tLen P jx)` in `P`, violating `secRay jx ≥ 0`).
  have hki : k ≠ i := by
    intro hki_eq; subst hki_eq
    have hp_swap_jx : T.swap.p jx = 0 := by
      by_cases hjxt : jx = jt
      · subst hjxt; exact hp_jt
      · have h1 := T.swap.match_receivers_1 hc hsw_c0 hLt hord_jt_s hjxt hix.symm hcus_t.1
        rw [h1.2.2.1, hp_jt]
    obtain ⟨hwl_eq, hwl_in⟩ := T.swap.wLift_eq_purePt P jx
    rw [hp_swap_jx, add_zero, T.purePt_swap] at hwl_eq
    have hnn := hwl_in (T.secRay jx)
    rw [hwl_eq, T.D_secRay_eq, T.D_primRay_eq, hAP_jx, hp_jx,
      (T.collapse_geometry P (by omega) (by omega) hix hord_jx.1 hcus_x.2.1 hcus_x.2.2.1).1,
      T.D_xRay_purePt, T.D_tRay_purePt] at hnn
    have hsum1 : ∑ r : Fin 3, T.β jx r * D P (T.yRay r) (T.purePt P jx 1 (T.swap.xLen P jx)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hr : r = jx
        · subst hr; simp
        · rw [T.D_yRay_purePt_ne P hr, mul_zero]
    have hsum2 : ∑ r : Fin 3, T.cSec0 jx r * D P (T.yRay r) (T.purePt P jx 1 (T.swap.xLen P jx)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hr : r = jx
        · subst hr; simp
        · rw [T.D_yRay_purePt_ne P hr, mul_zero]
    rw [hsum1, hsum2] at hnn
    have ht_eq : T.swap.xLen P jx = T.tLen P jx := rfl
    rw [ht_eq] at hnn; omega
  -- Step 2: Let `j` be the third label (`j ≠ i`, `j ≠ k`). Transfer both singletons to `j`.
  obtain ⟨j, hji, hjk, _⟩ := fin3_third hki
  have hX_j : T.xLen P j = 1 ∧ T.p j = 0 ∧ T.β j i = 1 ∧ T.β j k = 0 := by
    by_cases hjjx : j = jx
    · subst hjjx; exact ⟨hAP_jx, hp_jx, hcus_x.2.2.2, hcus_x.1.1.2.2.2 k hjk.symm hki⟩
    · obtain ⟨_, _, hp_eq, hβ_eq, hx_all⟩ :=
        T.match_receivers_1 hb (by omega) (Or.inl rfl) hord_jx hjjx hji hcus_x.1
      refine ⟨by rw [hx_all P, hAP_jx], by rw [hp_eq, hp_jx], by rw [hβ_eq, hcus_x.2.2.2], ?_⟩
      rw [hβ_eq]
      by_cases hkx : k = jx
      · subst hkx; simp
      · exact hcus_x.1.1.2.2.2 k hkx hki
  have hT_j : T.swap.p j = 0 ∧ T.swap.β j k = 1 ∧ T.swap.β j i = 0 := by
    by_cases hjjt : j = jt
    · subst hjjt; exact ⟨hp_jt, hcus_t.2.2.2, hcus_t.1.1.2.2.2 i hji.symm hki.symm⟩
    · obtain ⟨_, _, hp_eq, hβ_eq, _⟩ :=
        T.swap.match_receivers_1 hc hsw_c0 hLt hord_jt_s hjjt hjk hcus_t.1
      refine ⟨by rw [hp_eq, hp_jt], by rw [hβ_eq, hcus_t.2.2.2], ?_⟩
      rw [hβ_eq]
      by_cases hit : i = jt
      · subst hit; simp
      · exact hcus_t.1.1.2.2.2 i hit hki.symm
  have hX_eq : ∀ (L : SmoothPolytopeD F) (p : Fin 4 → ℤ),
      D L (T.primRay j) p = T.xLen L j - D L T.xRay p + D L (T.yRay i) p := by
    intro L p
    rw [T.D_primRay_eq, hX_j.2.1, fin3_sum_three hji.symm hjk.symm hki.symm, T.β_self, hX_j.2.2.1, hX_j.2.2.2]; ring
  have hXR_eq : ∀ (L : SmoothPolytopeD F) (pt : Fin 4 → ℝ),
      DR L (T.primRay j) pt = (T.xLen L j : ℝ) - DR L T.xRay pt + DR L (T.yRay i) pt := by
    intro L pt
    rw [T.DR_primRay_eq, hX_j.2.1, fin3_sum_three hji.symm hjk.symm hki.symm, T.β_self, hX_j.2.2.1, hX_j.2.2.2]
    push_cast; ring
  have hT_eq : ∀ (L : SmoothPolytopeD F) (p : Fin 4 → ℤ),
      D L (T.swap.primRay j) p = T.tLen L j - D L T.tRay p + D L (T.yRay k) p := by
    intro L p
    have h := T.swap.D_primRay_eq L j p
    rw [hT_j.1, fin3_sum_three hji.symm hjk.symm hki.symm, T.swap.β_self, hT_j.2.1, hT_j.2.2] at h
    exact by simpa [swap, xLen, tLen] using h
  have hTR_eq : ∀ (L : SmoothPolytopeD F) (pt : Fin 4 → ℝ),
      DR L (T.swap.primRay j) pt = (T.tLen L j : ℝ) - DR L T.tRay pt + DR L (T.yRay k) pt := by
    intro L pt
    have h := T.swap.DR_primRay_eq L j pt
    rw [hT_j.1, fin3_sum_three hji.symm hjk.symm hki.symm, T.swap.β_self, hT_j.2.1, hT_j.2.2] at h
    have hlen : T.swap.xLen L j = T.tLen L j := rfl
    rw [hlen] at h
    change DR L (T.swap.primRay j) pt =
      (T.tLen L j : ℝ) - DR L T.tRay pt + (0 : ℤ) * DR L T.xRay pt +
        ((0 : ℤ) * DR L (T.yRay j) pt + (0 : ℤ) * DR L (T.yRay i) pt + (1 : ℤ) * DR L (T.yRay k) pt) at h
    push_cast at h; linarith
  -- Step 3: Show `oppRay F (T.swap.wCone j) (T.swap.wTIdx j) = T.primRay j` using `A_P = 1`.
  let σ_t := T.swap.wCone j
  let m_x := T.swap.wTIdx j
  let τ := F.adj σ_t m_x
  have hopp_τ : oppRay F σ_t m_x = T.primRay j := by
    have hX_v : D P (T.primRay j) (P.vertex σ_t) = 1 := by
      rw [hX_eq P, hX_j.1]
      have hx0 : D P T.xRay (P.vertex σ_t) = 0 := by
        change D P T.swap.tRay (P.vertex (T.swap.wCone j)) = 0
        rw [← T.swap.coneRays_wTIdx j, D_tight]
      have hyi0 : D P (T.yRay i) (P.vertex σ_t) = 0 := by
        change D P (T.swap.yRay i) (P.vertex (T.swap.wCone j)) = 0
        rw [← T.swap.coneRays_wYIdx j i hji.symm, D_tight]
      omega
    have hpos_X : 0 < D P (T.primRay j) (P.vertex σ_t) := by omega
    obtain ⟨hwl_eq, _⟩ := T.swap.wLift_eq_purePt P j
    rw [hT_j.1, add_zero, T.purePt_swap] at hwl_eq
    have hX_step0 : D P (T.primRay j) (T.swap.wLift P j) = 0 := by
      rw [hwl_eq, hX_eq P, hX_j.1, T.D_xRay_purePt, T.D_yRay_purePt_ne P hji.symm]; ring
    have hEX : E F (T.primRay j) (F.edgeStep σ_t m_x) = 1 := by
      unfold wLift at hX_step0; rw [D_add] at hX_step0
      change D P (T.primRay j) (P.vertex σ_t) - E F (T.primRay j) (F.edgeStep σ_t m_x) = 0 at hX_step0
      omega
    have hX_τ : D P (T.primRay j) (P.vertex τ) = 1 - P.edgeLength σ_t m_x := by
      dsimp only [τ]; rw [P.vertex_adj_eq, D_add, hX_v, E_smul, hEX]; ring
    have hnn := InP.vert P τ (T.primRay j)
    rw [hX_τ] at hnn
    have hlen1 : P.edgeLength σ_t m_x = 1 := by have := P.edgeLength_pos σ_t m_x; omega
    have hzero : D P (T.primRay j) (P.vertex τ) = 0 := by rw [hX_τ, hlen1]; ring
    exact (eq_oppRay_of_tight_adj hpos_X hzero).symm
  -- Step 4: Rectangular slice lemma on ANY `L`: for `u ∈ {i, k}` (`v` the other),
  -- any integer `0 ≤ x ≤ A_L`, `0 ≤ t ≤ C_L` occurs in `L ∩ ℤ^4` with `(y_u, y_v) = (1, 0)`!
  have hrect : ∀ (L : SmoothPolytopeD F) (u v : Fin 3) (huj : u ≠ j) (hvj : v ≠ j) (huv : u ≠ v),
      ∀ (x_val t_val : ℤ), 0 ≤ x_val → x_val ≤ T.xLen L j → 0 ≤ t_val → t_val ≤ T.tLen L j →
        ∃ pt ∈ L.toSet, DR L T.xRay pt = (x_val : ℝ) ∧ DR L T.tRay pt = (t_val : ℝ) ∧
          DR L (T.yRay u) pt = 1 ∧ DR L (T.yRay v) pt = 0 := by
    intro L u v huj hvj huv x_val t_val hx0 hxle ht0 htle
    set A_L := T.xLen L j
    set C_L := T.tLen L j
    have hAL_pos : (0 : ℝ) < (A_L : ℝ) := by exact_mod_cast (by have := T.xLen_pos L j; omega : (0 : ℤ) < A_L)
    have hCL_pos : (0 : ℝ) < (C_L : ℝ) := by exact_mod_cast (by have := T.tLen_pos L j; omega : (0 : ℤ) < C_L)
    -- Release `y_u` at the 4 vertices `baseCone j`, `wCone j`, `σ_t`, `τ`!
    -- Corner 1: `baseCone j` → `(0, 0, y_u = 1, y_v = 0)`.
    let c1 : Fin 4 → ℝ := toReal (L.vertex (T.baseCone j) + F.edgeStep (T.baseCone j) (T.yIdx j u huj))
    have hc1_L : c1 ∈ L.toSet := L.first_step_mem (T.baseCone j) (T.yIdx j u huj)
    have hc1_sl : ∀ m : Fin 4, DR L (F.coneRays (T.baseCone j) m) c1 = if m = T.yIdx j u huj then 1 else 0 := by
      intro m; dsimp only [c1]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep (T.baseCone j) (T.yIdx j u huj))), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hc1_x : DR L T.xRay c1 = 0 := by rw [← T.coneRays_xIdx j, hc1_sl]; simp [T.xIdx_ne_yIdx huj]
    have hc1_t : DR L T.tRay c1 = 0 := by rw [← T.coneRays_tIdx j, hc1_sl]; simp [T.tIdx_ne_yIdx huj]
    have hc1_u : DR L (T.yRay u) c1 = 1 := by rw [← T.coneRays_yIdx j u huj, hc1_sl]; simp
    have hc1_v : DR L (T.yRay v) c1 = 0 := by rw [← T.coneRays_yIdx j v hvj, hc1_sl]; simp [T.yIdx_ne_yIdx hvj huj huv.symm]
    -- Corner 2: `wCone j` → `(A_L + δ_{u=i}, 0, y_u = 1, y_v = 0)`.
    let c2 : Fin 4 → ℝ := toReal (L.vertex (T.wCone j) + F.edgeStep (T.wCone j) (T.wYIdx j u huj))
    have hc2_L : c2 ∈ L.toSet := L.first_step_mem (T.wCone j) (T.wYIdx j u huj)
    have hc2_sl : ∀ m : Fin 4, DR L (F.coneRays (T.wCone j) m) c2 = if m = T.wYIdx j u huj then 1 else 0 := by
      intro m; dsimp only [c2]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep (T.wCone j) (T.wYIdx j u huj))), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hc2_X : DR L (T.primRay j) c2 = 0 := by rw [← T.coneRays_wXIdx j, hc2_sl]; simp [T.wXIdx_ne_wYIdx huj]
    have hc2_t : DR L T.tRay c2 = 0 := by rw [← T.coneRays_wTIdx j, hc2_sl]; simp [T.wTIdx_ne_wYIdx huj]
    have hc2_u : DR L (T.yRay u) c2 = 1 := by rw [← T.coneRays_wYIdx j u huj, hc2_sl]; simp
    have hc2_v : DR L (T.yRay v) c2 = 0 := by rw [← T.coneRays_wYIdx j v hvj, hc2_sl]; simp [T.wYIdx_ne_wYIdx hvj huj huv.symm]
    have hc2_x : DR L T.xRay c2 = (A_L : ℝ) + (if u = i then 1 else 0) := by
      have h := hXR_eq L c2; rw [hc2_X] at h
      rcases (show (u = i ∧ v = k) ∨ (u = k ∧ v = i) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hc2_u] at h ⊢; linarith
      · simp [hki, hc2_v] at h ⊢; linarith
    -- Corner 3: `σ_t = T.swap.wCone j` → `(0, C_L + δ_{u=k}, y_u = 1, y_v = 0)`.
    let c3 : Fin 4 → ℝ := toReal (L.vertex σ_t + F.edgeStep σ_t (T.swap.wYIdx j u huj))
    have hc3_L : c3 ∈ L.toSet := L.first_step_mem σ_t (T.swap.wYIdx j u huj)
    have hc3_sl : ∀ m : Fin 4, DR L (F.coneRays σ_t m) c3 = if m = T.swap.wYIdx j u huj then 1 else 0 := by
      intro m; dsimp only [c3]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_t (T.swap.wYIdx j u huj))), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hc3_T : DR L (T.swap.primRay j) c3 = 0 := by
      rw [← T.swap.coneRays_wXIdx j, hc3_sl]; simp [T.swap.wXIdx_ne_wYIdx huj]
    have hc3_x : DR L T.xRay c3 = 0 := by
      change DR L T.swap.tRay c3 = 0
      rw [← T.swap.coneRays_wTIdx j, hc3_sl]; simp [T.swap.wTIdx_ne_wYIdx huj]
    have hc3_u : DR L (T.yRay u) c3 = 1 := by
      change DR L (T.swap.yRay u) c3 = 1
      rw [← T.swap.coneRays_wYIdx j u huj, hc3_sl]; simp
    have hc3_v : DR L (T.yRay v) c3 = 0 := by
      change DR L (T.swap.yRay v) c3 = 0
      rw [← T.swap.coneRays_wYIdx j v hvj, hc3_sl]; simp [T.swap.wYIdx_ne_wYIdx hvj huj huv.symm]
    have hc3_t : DR L T.tRay c3 = (C_L : ℝ) + (if u = k then 1 else 0) := by
      have h := hTR_eq L c3; rw [hc3_T] at h
      rcases (show (u = i ∧ v = k) ∨ (u = k ∧ v = i) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hki.symm, hc3_v] at h ⊢; linarith
      · simp [hc3_u] at h ⊢; linarith
    -- Corner 4: `τ = F.adj σ_t m_x` → `(A_L + δ_{u=i}, C_L + δ_{u=k}, y_u = 1, y_v = 0)`.
    obtain ⟨m_uτ, hm_uτ⟩ := F.adj_shares σ_t m_x (T.swap.wYIdx j u huj) (T.swap.wTIdx_ne_wYIdx huj).symm
    rw [T.swap.coneRays_wYIdx j u huj] at hm_uτ
    change F.coneRays τ m_uτ = T.yRay u at hm_uτ
    let c4 : Fin 4 → ℝ := toReal (L.vertex τ + F.edgeStep τ m_uτ)
    have hc4_L : c4 ∈ L.toSet := L.first_step_mem τ m_uτ
    have hc4_sl : ∀ m : Fin 4, DR L (F.coneRays τ m) c4 = if m = m_uτ then 1 else 0 := by
      intro m; dsimp only [c4]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep τ m_uτ)), DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hc4_u : DR L (T.yRay u) c4 = 1 := by
      have h1 := hc4_sl m_uτ; rw [hm_uτ] at h1; simpa using h1
    have hc4_v : DR L (T.yRay v) c4 = 0 := by
      obtain ⟨m_vτ, hm_vτ⟩ := F.adj_shares σ_t m_x (T.swap.wYIdx j v hvj) (T.swap.wTIdx_ne_wYIdx hvj).symm
      rw [T.swap.coneRays_wYIdx j v hvj] at hm_vτ
      change F.coneRays τ m_vτ = T.yRay v at hm_vτ
      have hne : m_vτ ≠ m_uτ := fun e => huv.symm (T.yRay_injective (hm_vτ.symm.trans (e ▸ hm_uτ)))
      have h1 := hc4_sl m_vτ; rw [hm_vτ] at h1; simpa [hne] using h1
    have hc4_X : DR L (T.primRay j) c4 = 0 := by
      rw [← hopp_τ]; change DR L (F.coneRays τ (oppIdx F σ_t m_x)) c4 = 0
      rw [hc4_sl]
      have hne : oppIdx F σ_t m_x ≠ m_uτ := fun e =>
        oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j u huj)
          (by rw [T.coneRays_yIdx j u huj, ← hm_uτ, ← e]; exact hopp_τ)
      simp [hne]
    have hc4_T : DR L (T.swap.primRay j) c4 = 0 := by
      obtain ⟨m_Tτ, hm_Tτ⟩ := F.adj_shares σ_t m_x (T.swap.wXIdx j) (T.swap.wXIdx_ne_wTIdx j)
      rw [T.swap.coneRays_wXIdx j] at hm_Tτ
      change F.coneRays τ m_Tτ = T.swap.primRay j at hm_Tτ
      have hne : m_Tτ ≠ m_uτ := fun e =>
        oppRay_ne_coneRays F (T.baseCone j) (T.tIdx j) (T.yIdx j u huj)
          (by rw [T.coneRays_yIdx j u huj, ← hm_uτ, ← e]; exact hm_Tτ)
      have h1 := hc4_sl m_Tτ; rw [hm_Tτ] at h1; simpa [hne] using h1
    have hc4_x : DR L T.xRay c4 = (A_L : ℝ) + (if u = i then 1 else 0) := by
      have h := hXR_eq L c4; rw [hc4_X] at h
      rcases (show (u = i ∧ v = k) ∨ (u = k ∧ v = i) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hc4_u] at h ⊢; linarith
      · simp [hki, hc4_v] at h ⊢; linarith
    have hc4_t : DR L T.tRay c4 = (C_L : ℝ) + (if u = k then 1 else 0) := by
      have h := hTR_eq L c4; rw [hc4_T] at h
      rcases (show (u = i ∧ v = k) ∨ (u = k ∧ v = i) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hki.symm, hc4_v] at h ⊢; linarith
      · simp [hc4_u] at h ⊢; linarith
    -- Bilinear interpolation inside `[0, X_top] × [0, T_top]` containing `[0, A_L] × [0, C_L]`.
    set X_top : ℝ := (A_L : ℝ) + (if u = i then 1 else 0)
    set T_top : ℝ := (C_L : ℝ) + (if u = k then 1 else 0)
    have hXtop_ge : (A_L : ℝ) ≤ X_top := by dsimp only [X_top]; split_ifs <;> linarith
    have hTtop_ge : (C_L : ℝ) ≤ T_top := by dsimp only [T_top]; split_ifs <;> linarith
    have hXtop_pos : 0 < X_top := by linarith
    have hTtop_pos : 0 < T_top := by linarith
    have hXtop_ne : X_top ≠ 0 := ne_of_gt hXtop_pos
    have hTtop_ne : T_top ≠ 0 := ne_of_gt hTtop_pos
    let lx : ℝ := (x_val : ℝ) / X_top
    let lt : ℝ := (t_val : ℝ) / T_top
    have hlx0 : 0 ≤ lx := div_nonneg (by exact_mod_cast hx0) (le_of_lt hXtop_pos)
    have hlx1 : lx ≤ 1 := (div_le_one hXtop_pos).mpr (le_trans (by exact_mod_cast hxle) hXtop_ge)
    have hlt0 : 0 ≤ lt := div_nonneg (by exact_mod_cast ht0) (le_of_lt hTtop_pos)
    have hlt1 : lt ≤ 1 := (div_le_one hTtop_pos).mpr (le_trans (by exact_mod_cast htle) hTtop_ge)
    let p_bot : Fin 4 → ℝ := (1 - lx) • c1 + lx • c2
    let p_top : Fin 4 → ℝ := (1 - lx) • c3 + lx • c4
    let pt : Fin 4 → ℝ := (1 - lt) • p_bot + lt • p_top
    have hpbot_L : p_bot ∈ L.toSet := L.convex_toSet hc1_L hc2_L (by linarith) hlx0 (by ring)
    have hptop_L : p_top ∈ L.toSet := L.convex_toSet hc3_L hc4_L (by linarith) hlx0 (by ring)
    have hpt_L : pt ∈ L.toSet := L.convex_toSet hpbot_L hptop_L (by linarith) hlt0 (by ring)
    have hpb_x : DR L T.xRay p_bot = (x_val : ℝ) := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_x, hc2_x]
      change (1 - (x_val : ℝ) / X_top) * 0 + (x_val : ℝ) / X_top * X_top = (x_val : ℝ)
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hXtop_ne]
    have hpt_x' : DR L T.xRay p_top = (x_val : ℝ) := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc3_x, hc4_x]
      change (1 - (x_val : ℝ) / X_top) * 0 + (x_val : ℝ) / X_top * X_top = (x_val : ℝ)
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hXtop_ne]
    have hpb_t : DR L T.tRay p_bot = 0 := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_t, hc2_t]; ring
    have hpt_t' : DR L T.tRay p_top = T_top := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc3_t, hc4_t]; ring
    have hpb_u : DR L (T.yRay u) p_bot = 1 := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_u, hc2_u]; ring
    have hpt_u' : DR L (T.yRay u) p_top = 1 := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc3_u, hc4_u]; ring
    have hpb_v : DR L (T.yRay v) p_bot = 0 := by
      dsimp only [p_bot]; rw [DR_convex_comb L _ (by ring), hc1_v, hc2_v]; ring
    have hpt_v' : DR L (T.yRay v) p_top = 0 := by
      dsimp only [p_top]; rw [DR_convex_comb L _ (by ring), hc3_v, hc4_v]; ring
    refine ⟨pt, hpt_L, ?_, ?_, ?_, ?_⟩
    · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpb_x, hpt_x']; ring
    · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpb_t, hpt_t']
      change (1 - (t_val : ℝ) / T_top) * 0 + (t_val : ℝ) / T_top * T_top = (t_val : ℝ)
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hTtop_ne]
    · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpb_u, hpt_u']; ring
    · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hpb_v, hpt_v']; ring
  -- Step 5: Split `(H_x, H_t)` within `[0, A_P] × [0, C_P]` and `[0, A_Q] × [0, C_Q]`!
  set Hx := D (P.add Q) T.xRay z
  set Ht := D (P.add Q) T.tRay z
  have hHx_le : Hx ≤ T.xLen P j + T.xLen Q j := by
    have h1 := hpos (T.primRay j)
    rw [hX_eq (P.add Q) z, hHi1] at h1
    have hadd_x : T.xLen (P.add Q) j = T.xLen P j + T.xLen Q j := by
      simp only [xLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hadd_x] at h1; dsimp only [Hx] at h1 ⊢; omega
  have hHt_le : Ht ≤ T.tLen P j + T.tLen Q j := by
    have h1 := hpos (T.swap.primRay j)
    rw [hT_eq (P.add Q) z, hHk1] at h1
    have hadd_t : T.tLen (P.add Q) j = T.tLen P j + T.tLen Q j := by
      simp only [tLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hadd_t] at h1; dsimp only [Ht] at h1 ⊢; omega
  let xP : ℤ := min Hx (T.xLen P j)
  let xQ : ℤ := Hx - xP
  let tP : ℤ := min Ht (T.tLen P j)
  let tQ : ℤ := Ht - tP
  have hxP0 : 0 ≤ xP := le_min (hz T.xRay) (by have := T.xLen_pos P j; omega)
  have hxPle : xP ≤ T.xLen P j := min_le_right _ _
  have hxQ0 : 0 ≤ xQ := by dsimp only [xQ, xP]; omega
  have hxQle : xQ ≤ T.xLen Q j := by have := T.xLen_pos Q j; dsimp only [xQ, xP]; omega
  have htP0 : 0 ≤ tP := le_min (hz T.tRay) (by have := T.tLen_pos P j; omega)
  have htPle : tP ≤ T.tLen P j := min_le_right _ _
  have htQ0 : 0 ≤ tQ := by dsimp only [tQ, tP]; omega
  have htQle : tQ ≤ T.tLen Q j := by have := T.tLen_pos Q j; dsimp only [tQ, tP]; omega
  let π := T.chartPerm j i k hji.symm hjk.symm hki.symm
  let cP : Fin 4 → ℤ := ![xP, tP, 1, 0]
  let cQ : Fin 4 → ℤ := ![xQ, tQ, 0, 1]
  have hp_in : InP P (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) := by
    obtain ⟨pt, hptL, hpx, hpt, hpi, hpk⟩ := hrect P i k hji.symm hjk.symm hki.symm xP tP hxP0 hxPle htP0 htPle
    exact T.inP_baseCone_of_slice P j i k hji.symm hjk.symm hki.symm cP
      ⟨pt, hptL, by simpa [cP] using hpx, by simpa [cP] using hpt, by simpa [cP] using hpi, by simpa [cP] using hpk⟩
  have hq_in : InP Q (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) := by
    obtain ⟨pt, hptL, hpx, hpt, hpk, hpi⟩ := hrect Q k i hjk.symm hji.symm hki xQ tQ hxQ0 hxQle htQ0 htQle
    exact T.inP_baseCone_of_slice Q j i k hji.symm hjk.symm hki.symm cQ
      ⟨pt, hptL, by simpa [cQ] using hpx, by simpa [cQ] using hpt, by simpa [cQ] using hpi, by simpa [cQ] using hpk⟩
  refine ⟨chartPt P (T.baseCone j) (fun idx => cP (π.symm idx)),
          chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx)), hp_in, hq_in, ?_⟩
  have hπ := T.coneRays_chartPerm j i k hji.symm hjk.symm hki.symm
  dsimp only at hπ
  refine T.eq_of_D_tri_eq (P.add Q) j ?_ ?_ ?_
  · rw [D_add_pt_tri,
      show D P T.xRay (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 0 from by rw [← hπ.1, D_chartPt_permuted],
      show D Q T.xRay (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 0 from by rw [← hπ.1, D_chartPt_permuted]]
    change xP + (Hx - xP) = Hx; ring
  · rw [D_add_pt_tri,
      show D P T.tRay (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 1 from by rw [← hπ.2.1, D_chartPt_permuted],
      show D Q T.tRay (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 1 from by rw [← hπ.2.1, D_chartPt_permuted]]
    change tP + (Ht - tP) = Ht; ring
  · intro r hrj
    rcases (show r = i ∨ r = k by omega) with hr | hr
    · subst r
      rw [D_add_pt_tri,
        show D P (T.yRay i) (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 2 from by rw [← hπ.2.2.1, D_chartPt_permuted],
        show D Q (T.yRay i) (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 2 from by rw [← hπ.2.2.1, D_chartPt_permuted], hHi1]
      rfl
    · subst r
      rw [D_add_pt_tri,
        show D P (T.yRay k) (chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))) = cP 3 from by rw [← hπ.2.2.2, D_chartPt_permuted],
        show D Q (T.yRay k) (chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))) = cQ 3 from by rw [← hπ.2.2.2, D_chartPt_permuted], hHk1]
      rfl

/-- Symmetric wrapper of `dirred_both_short_split_P`. -/
theorem dirred_both_short_split (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (hz : InP (P.add Q) z)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hshort_x : T.IsShortDir P Q z) (hshort_t : T.swap.IsShortDir P Q z) :
    Split P Q z := by
  obtain ⟨Lx, hLx, jx, i, hix, hord_jx, hcus_x, hHi1⟩ := hshort_x
  rcases hLx with hLP | hLQ
  · subst Lx; exact T.dirred_both_short_split_P P Q z hb hc hz hpos hix hord_jx hcus_x hHi1 hshort_t
  · subst Lx; exact (T.dirred_both_short_split_P Q P z hb hc
      (fun r => by rw [D_add_comm_tri]; exact hz r)
      (fun r => by rw [D_add_comm_tri]; exact hpos r)
      hix (T.isOrdinary_symm hord_jx) hcus_x
      (by rw [D_add_comm_tri]; exact hHi1) (T.swap.isShortDir_symm hshort_t)).flip

/-- **Section 10.1 Helper 4 (Non-looping):** If `x` is short (`IsShortDir T P Q z`) and neither
    `P` nor `Q` is two-level in `tRay`, then `T.swap.MaxXAtT0GeTwo` holds on BOTH `P` and `Q`! -/
lemma swap_maxXAtT0GeTwo_of_short (T : TriConfig F) {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c)
    (hno2tP : ¬ TwoPlanes4D P T.tRay) (hno2tQ : ¬ TwoPlanes4D Q T.tRay)
    (hshort : T.IsShortDir P Q z) :
    T.swap.MaxXAtT0GeTwo P ∧ T.swap.MaxXAtT0GeTwo Q := by
  have hside : ∀ (L M : SmoothPolytopeD F) (j i : Fin 3) (hij : i ≠ j),
      InP L (T.purePt L j 1 1) → T.IsCollapsedUnitSingleton L j i hij →
      ¬ TwoPlanes4D M T.tRay → T.swap.MaxXAtT0GeTwo L ∧ T.swap.MaxXAtT0GeTwo M := by
    intro L M j i hij hjL hcus hno2tM
    obtain ⟨hmL1, _, ht2, hAL1, hpj0, _, _, _, _⟩ :=
      T.collapse_geometry L (by omega) (by omega) hij hjL hcus.2.1 hcus.2.2.1
    have hge2_L : T.swap.MaxXAtT0GeTwo L := by
      refine ⟨F.adj (T.baseCone j) (T.tIdx j), ?_, ?_⟩
      · obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
        rw [T.coneRays_xIdx j] at hm; change D L T.xRay _ = 0; rw [← hm, D_tight]
      · change 2 ≤ D L T.tRay (L.vertex (F.adj (T.baseCone j) (T.tIdx j)))
        have : D L T.tRay (L.vertex (F.adj (T.baseCone j) (T.tIdx j))) = T.tLen L j := by
          unfold tLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_tIdx j]
        rw [this]; exact ht2
    have hge2_M : T.swap.MaxXAtT0GeTwo M := by
      rcases T.swap.maxXAtT0_dichotomy M with hmax1M | hge2M
      · exfalso
        have h12 := (T.swap.smallmax_prism M hc (show 0 ≤ T.swap.c by change 0 ≤ T.b; omega) hmax1M hno2tM).2.2.2.2.2.2.2.2 L j
        have hin12 : InP L (T.purePt L j 1 2) := by
          have := h12.2; rwa [T.purePt_swap] at this
        have hnn := hin12 (T.secRay j)
        rw [T.D_secRay_eq, T.D_primRay_eq, hmL1, hAL1, hpj0, T.D_xRay_purePt, T.D_tRay_purePt] at hnn
        have hsum1 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L j 1 2) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            by_cases hr : r = j
            · subst hr; simp
            · rw [T.D_yRay_purePt_ne L hr, mul_zero]
        have hsum2 : ∑ r : Fin 3, T.cSec0 j r * D L (T.yRay r) (T.purePt L j 1 2) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            by_cases hr : r = j
            · subst hr; simp
            · rw [T.D_yRay_purePt_ne L hr, mul_zero]
        rw [hsum1, hsum2] at hnn; omega
      · exact hge2M
    exact ⟨hge2_L, hge2_M⟩
  obtain ⟨L, hL, j, i, hij, hord, hcus, _⟩ := hshort
  rcases hL with hLP | hLQ
  · subst L; exact hside P Q j i hij hord.1 hcus hno2tQ
  · subst L; exact (hside Q P j i hij hord.2 hcus hno2tP).symm

/-- **Section 10.1 — Lemma `dirred` (`direction_reduction`):**
    Given `b, c ≥ 1`, `H_x ≥ 3`, `hz`, `hpos`, and no two-level facet in `xRay` or `tRay` on `P, Q`,
    either `Split P Q z`, or `HasBoxAt P Q z (T.baseCone l)`, or one of `T` or `T.swap` has
    `H_dir ≥ 3`, `MaxXAtT0GeTwo` on both `P` and `Q`, and is NOT short! -/
theorem direction_reduction (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (hz : InP (P.add Q) z)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (hHx3 : 3 ≤ D (P.add Q) T.xRay z)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hno2tP : ¬ TwoPlanes4D P T.tRay) (hno2tQ : ¬ TwoPlanes4D Q T.tRay)
    (l : Fin 3) :
    Split P Q z ∨ HasBoxAt P Q z (T.baseCone l) ∨
      (3 ≤ D (P.add Q) T.xRay z ∧ T.MaxXAtT0GeTwo P ∧ T.MaxXAtT0GeTwo Q ∧ ¬ T.IsShortDir P Q z) ∨
      (3 ≤ D (P.add Q) T.tRay z ∧ T.swap.MaxXAtT0GeTwo P ∧ T.swap.MaxXAtT0GeTwo Q ∧ ¬ T.swap.IsShortDir P Q z) := by
  -- Helper: once we have a direction `S` (`T` or `T.swap`) with `H_x ≥ 3` and `MaxXAtT0GeTwo` on both sides,
  -- handle short vs. nonshort.
  have hfrom_ge2 : ∀ (S : TriConfig F), 1 ≤ S.b → 1 ≤ S.c →
      3 ≤ D (P.add Q) S.xRay z →
      ¬ TwoPlanes4D P S.tRay → ¬ TwoPlanes4D Q S.tRay →
      S.MaxXAtT0GeTwo P → S.MaxXAtT0GeTwo Q →
      Split P Q z ∨
        (3 ≤ D (P.add Q) S.xRay z ∧ S.MaxXAtT0GeTwo P ∧ S.MaxXAtT0GeTwo Q ∧ ¬ S.IsShortDir P Q z) ∨
        (3 ≤ D (P.add Q) S.tRay z ∧ S.swap.MaxXAtT0GeTwo P ∧ S.swap.MaxXAtT0GeTwo Q ∧ ¬ S.swap.IsShortDir P Q z) := by
    intro S hSb hSc hSHx3 hSno2tP hSno2tQ hSge2P hSge2Q
    by_cases hshort : S.IsShortDir P Q z
    · by_cases hHt2 : D (P.add Q) S.tRay z ≤ 2
      · exact Or.inl (S.dirred_short_Ht_le_2_split P Q z hSb hSc hz hpos hHt2 hshort)
      · have hHt3 : 3 ≤ D (P.add Q) S.tRay z := by omega
        obtain ⟨hS_swP, hS_swQ⟩ := S.swap_maxXAtT0GeTwo_of_short hSb hSc hSno2tP hSno2tQ hshort
        by_cases hshort_t : S.swap.IsShortDir P Q z
        · exact Or.inl (S.dirred_both_short_split P Q z hSb hSc hz hpos hshort hshort_t)
        · exact Or.inr (Or.inr ⟨hHt3, hS_swP, hS_swQ, hshort_t⟩)
    · exact Or.inr (Or.inl ⟨hSHx3, hSge2P, hSge2Q, hshort⟩)
  -- Check `MaxXAtT0` in `x`-direction on `P` and `Q`.
  rcases T.maxXAtT0_dichotomy P with hmax1P | hge2P
  · by_cases hHt2 : D (P.add Q) T.tRay z ≤ 2
    · exact Or.inl (T.smallmax_split_of_Ht_le_2 P Q z hb (by omega) hz (Or.inl ⟨hmax1P, hno2xP⟩) hHt2)
    · have hHt3 : 3 ≤ D (P.add Q) T.tRay z := by omega
      rcases T.swap.maxXAtT0_dichotomy P with hsw1P | hsw2P
      · exact Or.inr (Or.inl (T.dirred_both_smallmax_box P Q z hb hc hpos hHx3 hHt3
          (Or.inl ⟨hmax1P, hno2xP⟩) (Or.inl ⟨hsw1P, hno2tP⟩) l))
      · rcases T.swap.maxXAtT0_dichotomy Q with hsw1Q | hsw2Q
        · exact Or.inr (Or.inl (T.dirred_both_smallmax_box P Q z hb hc hpos hHx3 hHt3
            (Or.inl ⟨hmax1P, hno2xP⟩) (Or.inr ⟨hsw1Q, hno2tQ⟩) l))
        · rcases hfrom_ge2 T.swap hc hb hHt3 hno2xP hno2xQ hsw2P hsw2Q with hsp | hsw | hback
          · exact Or.inl hsp
          · exact Or.inr (Or.inr (Or.inr hsw))
          · -- Note `T.swap.swap = T`, so `hback` gives `T.MaxXAtT0GeTwo P` (actually impossible, and valid!).
            rw [T.swap_swap] at hback; exact Or.inr (Or.inr (Or.inl hback))
  · rcases T.maxXAtT0_dichotomy Q with hmax1Q | hge2Q
    · by_cases hHt2 : D (P.add Q) T.tRay z ≤ 2
      · exact Or.inl (T.smallmax_split_of_Ht_le_2 P Q z hb (by omega) hz (Or.inr ⟨hmax1Q, hno2xQ⟩) hHt2)
      · have hHt3 : 3 ≤ D (P.add Q) T.tRay z := by omega
        rcases T.swap.maxXAtT0_dichotomy P with hsw1P | hsw2P
        · exact Or.inr (Or.inl (T.dirred_both_smallmax_box P Q z hb hc hpos hHx3 hHt3
            (Or.inr ⟨hmax1Q, hno2xQ⟩) (Or.inl ⟨hsw1P, hno2tP⟩) l))
        · rcases T.swap.maxXAtT0_dichotomy Q with hsw1Q | hsw2Q
          · exact Or.inr (Or.inl (T.dirred_both_smallmax_box P Q z hb hc hpos hHx3 hHt3
              (Or.inr ⟨hmax1Q, hno2xQ⟩) (Or.inr ⟨hsw1Q, hno2tQ⟩) l))
          · rcases hfrom_ge2 T.swap hc hb hHt3 hno2xP hno2xQ hsw2P hsw2Q with hsp | hsw | hback
            · exact Or.inl hsp
            · exact Or.inr (Or.inr (Or.inr hsw))
            · rw [T.swap_swap] at hback; exact Or.inr (Or.inr (Or.inl hback))
    · rcases hfrom_ge2 T hb hc hHx3 hno2tP hno2tQ hge2P hge2Q with hsp | hdir | hsw
      · exact Or.inl hsp
      · exact Or.inr (Or.inr (Or.inl hdir))
      · exact Or.inr (Or.inr (Or.inr hsw))

/-- **Section 10.2 — Shifted Basis Box (`shiftedTri`):**
    If a nondiagonal singleton specifies `i ≠ l` with `H_i ≥ 2`, `shiftedTri` (cost `(2, 1, 2, 1)`)
    places a box at `T.baseCone l` (avoiding `(2, 1)` completely!). -/
theorem shifted_basis_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c)
    (hmaxP : T.MaxXAtT0GeTwo P) (hmaxQ : T.MaxXAtT0GeTwo Q)
    (hno2tP : ¬ TwoPlanes4D P T.tRay) (hno2tQ : ¬ TwoPlanes4D Q T.tRay)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (hHx3 : 3 ≤ D (P.add Q) T.xRay z)
    {l i : Fin 3} (hord_l : T.IsOrdinary P Q l) (hil : i ≠ l)
    (hHi2 : 2 ≤ D (P.add Q) (T.yRay i) z) (hsing_i : T.HasNondiagSingleton P Q i) :
    HasBoxAt P Q z (T.baseCone l) := by
  obtain ⟨m, hml, hmi, _⟩ := fin3_third hil
  -- Extract from `hsing_i` + `match_receivers_1` that `l, m` are ordinary with `1 ≤ β l i, 1 ≤ β m i`.
  have hlm_props : T.IsOrdinary P Q m ∧ 1 ≤ T.β l i ∧ 1 ≤ T.β m i := by
    obtain ⟨j₀, hj₀_ord, hj₀_sing⟩ := hsing_i
    have hL₀ : ∃ L : SmoothPolytopeD F, (L = P ∨ L = Q) ∧ T.IsNondiagSingleton L j₀ i := by
      rcases hj₀_sing with hP | hQ; exact ⟨P, Or.inl rfl, hP⟩; exact ⟨Q, Or.inr rfl, hQ⟩
    obtain ⟨L₀, hL₀, hs₀⟩ := hL₀
    have hfor : ∀ u : Fin 3, u ≠ i → T.IsOrdinary P Q u ∧ 1 ≤ T.β u i := fun u hui => by
      by_cases huj : u = j₀
      · subst huj; exact ⟨hj₀_ord, hs₀.1.2.2.1⟩
      · obtain ⟨hu_ord, _, _, hβ_eq, _⟩ := T.match_receivers_1 hb (by omega) hL₀ hj₀_ord huj hui hs₀
        exact ⟨hu_ord, by rw [hβ_eq]; exact hs₀.1.2.2.1⟩
    exact ⟨(hfor m hmi).1, (hfor l hil.symm).2, (hfor m hmi).2⟩
  obtain ⟨hord_m, hβli, hβmi⟩ := hlm_props
  -- At any level-0 stop of ordinary `i`, BOTH `1 ≤ β i l` and `1 ≤ β i m` (by `match_receivers_1_unique`).
  have hβi_both : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → T.IsOrdinary P Q i →
      T.IsStop0 L i → 1 ≤ T.β i l ∧ 1 ≤ T.β i m := by
    intro L hL hord_i hstop0
    have hβnn := T.primary_beta_nonneg hb (by omega) (fun hc0 => by omega) hL hord_i (Or.inl hstop0)
    have hpi_ge0 : 0 ≤ T.p i := by
      have hiL : InP L (T.purePt L i 1 1) := by rcases hL with rfl | rfl; exact hord_i.1; exact hord_i.2
      have := T.pure_end1_ge_one L hiL; unfold IsStop0 at hstop0; omega
    have hnot0 : ∀ u v : Fin 3, u ≠ i → v ≠ i → u ≠ v → T.β i u ≠ 0 := by
      intro u v hui hvi huv hβu0
      have hmaxL : T.MaxXAtT0GeTwo L := by rcases hL with rfl | rfl; exact hmaxP; exact hmaxQ
      have hno2tL : ¬ TwoPlanes4D L T.tRay := by rcases hL with rfl | rfl; exact hno2tP; exact hno2tQ
      have hNL : ¬ SumTwoNarrow L := by rcases hL with rfl | rfl; exact hNP; exact hNQ
      obtain ⟨w, hwi, hβw⟩ := T.primary_beta_not_both_zero L hmaxL hno2tL hNL (Or.inl hstop0)
      have hwv : w = v := by
        rcases (show w = u ∨ w = v by omega) with rfl | rfl
        · exact False.elim (hβw hβu0)
        · rfl
      subst hwv
      have hβv1 : 1 ≤ T.β i w := by have := hβnn w; omega
      have hsing_w : T.IsNondiagSingleton L i w :=
        ⟨⟨hwi, Or.inl hstop0, hβv1, fun r hri hrw => by
          have hru : r = u := by omega
          subst hru; exact hβu0⟩, by omega⟩
      have hhas_w : T.HasNondiagSingleton P Q w :=
        ⟨i, hord_i, by rcases hL with rfl | rfl; exact Or.inl hsing_w; exact Or.inr hsing_w⟩
      exact hwi ((T.match_receivers_1_unique hb (by omega)).1 w i hhas_w hsing_i)
    have h1 := hnot0 l m hil.symm hmi hml.symm
    have h2 := hnot0 m l hmi hil.symm hml
    have hnn_l := hβnn l; have hnn_m := hβnn m
    omega
  let π := T.chartPerm l i m hil hml hmi.symm
  have hbox_L : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ∀ S : Finset (Fin 4),
      InP L (chartPt L (T.baseCone l) (fun j => shiftedTri.pCorner S (π.symm j))) := by
    intro L hL S
    have hsc := shiftedTri_corners S
    dsimp only at hsc
    change InP L (chartPt L (T.baseCone l) (fun j => corner shiftedTri.p_sh shiftedTri.steps S (π.symm j)))
    generalize corner shiftedTri.p_sh shiftedTri.steps S = c at hsc ⊢
    obtain ⟨hx0, hx2, ht01, hsum1, hsum2, hyi0, hyi2, hym01, hyi_lo, hyi_hi⟩ := hsc
    apply T.inP_baseCone_of_slice L l i m hil hml hmi.symm c
    let Y : Fin 3 → ℤ := fun r =>
      if r = i then c 2 else if r = m then c 3
      else T.a L + T.b * c 0 + T.c * c 1 - c 2 - c 3
    have hYi : Y i = c 2 := by simp [Y]
    have hYm : Y m = c 3 := by simp [Y, hmi]
    have hYl : Y l = T.a L + T.b * c 0 + T.c * c 1 - c 2 - c 3 := by simp [Y, hil.symm, hml.symm]
    have haL := T.a_pos L
    have hYsum : ∑ r : Fin 3, Y r = T.a L + T.b * c 0 + T.c * c 1 := by
      rw [fin3_sum_three hil hml hmi.symm, hYl, hYi, hYm]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = i ∨ r = m by omega) with rfl | rfl | rfl
      · rw [hYl]
        have ht0 : 0 ≤ c 1 := by omega
        have hm1 : c 3 ≤ 1 := by omega
        nlinarith
      · rw [hYi]; omega
      · rw [hYm]; omega
    -- Split on `(c 0, c 1) ∈ {(1, 0), (0, 1), (1, 1), (2, 0)}`.
    rcases (show (c 0 = 1 ∧ c 1 = 0) ∨ (c 0 = 0 ∧ c 1 = 1) ∨
        (c 0 = 1 ∧ c 1 = 1) ∨ (c 0 = 2 ∧ c 1 = 0) by omega) with
        ⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩
    · -- `(1, 0)`: `full_section_10`.
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_10 L (by omega) (fun r => (Y r : ℝ))
        (fun r => by exact_mod_cast hY0 r) (by
          have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * c 0 + T.c * c 1 : ℤ) : ℝ) := by
            exact_mod_cast hYsum
          rw [hx, ht] at h; push_cast at h; linarith)
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
    · -- `(0, 1)`: `full_section_01`.
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_01 L (by omega) (fun r => (Y r : ℝ))
        (fun r => by exact_mod_cast hY0 r) (by
          have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * c 0 + T.c * c 1 : ℤ) : ℝ) := by
            exact_mod_cast hYsum
          rw [hx, ht] at h; push_cast at h; linarith)
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
    · -- `(1, 1)`: `Y l + Y m ≥ 1`, so either ordinary `l` or ordinary `m` has mass `≥ 1` → `section_11_mem`.
      have hlm1 : 1 ≤ Y l + Y m := by rw [hYl, hYm, hx, ht]; nlinarith
      have hcond : (∀ r : Fin 3, T.IsOrdinary P Q r) ∨
          (∃ o : Fin 3, T.IsOrdinary P Q o ∧ (1 : ℝ) ≤ (Y o : ℝ)) := by
        right
        by_cases hl1 : 1 ≤ Y l
        · exact ⟨l, hord_l, by exact_mod_cast hl1⟩
        · exact ⟨m, hord_m, by exact_mod_cast (by omega : 1 ≤ Y m)⟩
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.section_11_mem (by omega) (by omega) hL (fun r => (Y r : ℝ))
        (fun r => by exact_mod_cast hY0 r) (by
          have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * c 0 + T.c * c 1 : ℤ) : ℝ) := by
            exact_mod_cast hYsum
          rw [hx, ht] at h; push_cast at h; linarith) hcond
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
    · -- `(2, 0)`: `Y i ≥ 1` and `Y l + Y m ≥ 1` → `exists_int_of_transfer_test`.
      have hYi1 : 1 ≤ Y i := by rw [hYi]; omega
      have hlm1 : 1 ≤ Y l + Y m := by rw [hYl, hYm, hx, ht]; nlinarith
      have htot : 0 < T.a L + T.b * 2 + T.c * 0 := by omega
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ :=
        T.exists_int_of_transfer_test L 2 0 Y hY0 (by rwa [hx, ht] at hYsum) htot fun j _ => by
          rcases (show j = l ∨ j = m ∨ j = i by omega) with hj | hj | hj
          · subst j
            by_cases h0 : T.IsStop0 L l
            · obtain ⟨pt, hptL, hpx, hpt, hpti, hpto⟩ := T.transfer_20_of_beta_pos L hil h0 hβli
              refine ⟨pt, hptL, hpx, hpt, fun r hrl => ?_⟩
              by_cases hri : r = i
              · subst hri; exact le_trans hpti (by exact_mod_cast hYi1)
              · rw [hpto r hrl hri]; exact_mod_cast hY0 r
            · have h2 : (2 : ℝ) ≤ (T.xLen L l : ℝ) := by
                have := T.xLen_pos L l; unfold IsStop0 at h0; exact_mod_cast (by omega : 2 ≤ T.xLen L l)
              exact ⟨T.purePtR L l 2 0, T.purePtR_mem_xAxis L l (by norm_num) h2,
                T.DR_xRay_purePtR L l 2 0, T.DR_tRay_purePtR L l 2 0, fun r hrl => by
                  rw [T.DR_yRay_purePtR_ne L hrl]; exact_mod_cast hY0 r⟩
          · subst j
            by_cases h0 : T.IsStop0 L m
            · obtain ⟨pt, hptL, hpx, hpt, hpti, hpto⟩ := T.transfer_20_of_beta_pos L hmi.symm h0 hβmi
              refine ⟨pt, hptL, hpx, hpt, fun r hrm => ?_⟩
              by_cases hri : r = i
              · subst hri; exact le_trans hpti (by exact_mod_cast hYi1)
              · rw [hpto r hrm hri]; exact_mod_cast hY0 r
            · have h2 : (2 : ℝ) ≤ (T.xLen L m : ℝ) := by
                have := T.xLen_pos L m; unfold IsStop0 at h0; exact_mod_cast (by omega : 2 ≤ T.xLen L m)
              exact ⟨T.purePtR L m 2 0, T.purePtR_mem_xAxis L m (by norm_num) h2,
                T.DR_xRay_purePtR L m 2 0, T.DR_tRay_purePtR L m 2 0, fun r hrm => by
                  rw [T.DR_yRay_purePtR_ne L hrm]; exact_mod_cast hY0 r⟩
          · subst j
            have ho_ex : ∃ o : Fin 3, (o = l ∨ o = m) ∧ T.IsOrdinary P Q o ∧ o ≠ i ∧ 1 ≤ Y o := by
              by_cases hl1 : 1 ≤ Y l
              · exact ⟨l, Or.inl rfl, hord_l, hil.symm, hl1⟩
              · exact ⟨m, Or.inr rfl, hord_m, hmi, by omega⟩
            obtain ⟨o, ho_lm, hord_o, hoi, hYo1⟩ := ho_ex
            by_cases hi_ord : T.IsOrdinary P Q i
            · by_cases h0 : T.IsStop0 L i
              · obtain ⟨hβil, hβim⟩ := hβi_both L hL hi_ord h0
                have hβio : 1 ≤ T.β i o := by rcases ho_lm with rfl | rfl; exact hβil; exact hβim
                obtain ⟨pt, hptL, hpx, hpt, hpto, hptv⟩ := T.transfer_20_of_beta_pos L hoi h0 hβio
                refine ⟨pt, hptL, hpx, hpt, fun r hri => ?_⟩
                by_cases hro : r = o
                · subst hro; exact le_trans hpto (by exact_mod_cast hYo1)
                · rw [hptv r hri hro]; exact_mod_cast hY0 r
              · have h2 : (2 : ℝ) ≤ (T.xLen L i : ℝ) := by
                  have := T.xLen_pos L i; unfold IsStop0 at h0; exact_mod_cast (by omega : 2 ≤ T.xLen L i)
                exact ⟨T.purePtR L i 2 0, T.purePtR_mem_xAxis L i (by norm_num) h2,
                  T.DR_xRay_purePtR L i 2 0, T.DR_tRay_purePtR L i 2 0, fun r hri => by
                    rw [T.DR_yRay_purePtR_ne L hri]; exact_mod_cast hY0 r⟩
            · obtain ⟨pt, hptL, hpx, hpt, hpto, hptv⟩ :=
                T.shared_transfer_le_two (by omega) (by omega) L hi_ord hord_o (x := 2) (t := 0) (by norm_num) le_rfl (by norm_num)
              refine ⟨pt, hptL, hpx, hpt, fun r hri => ?_⟩
              by_cases hro : r = o
              · subst hro; exact le_trans hpto (by exact_mod_cast hYo1)
              · rw [hptv r hri hro]; exact_mod_cast hY0 r
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
  refine ⟨shiftedTri, π, hbox_L P (Or.inl rfl), hbox_L Q (Or.inr rfl), fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z
    rw [T.coneRays_xIdx]; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z
    rw [T.coneRays_tIdx]; exact hpos T.tRay
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l i hil)) z
    rw [T.coneRays_yIdx]; exact hHi2
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l m hml)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay m)

/-- Helper for `plain_basis_box`: shared-label transfer at `(2, 1)` on `L` when `Y s = 1`,
    `Y m ∈ {0, 1}`, `Y l ≥ 3 - Y m`, `¬ HasDiagonal L m`, and `¬ SumTwoNarrow L`. -/
private lemma plain_basis_21_shared (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c) (L : SmoothPolytopeD F) (hNL : ¬ SumTwoNarrow L)
    {l s m j : Fin 3} (hsl : s ≠ l) (hml : m ≠ l) (hms : m ≠ s)
    (hord_l : T.IsOrdinary P Q l) (hj : T.IsShared P Q j) (hnod_m : ¬ T.HasDiagonal L m)
    (Y : Fin 3 → ℤ) (hY0 : ∀ r, 0 ≤ Y r) (hYsum : ∑ r : Fin 3, Y r = T.a L + T.b * 2 + T.c * 1)
    (hYs_eq1 : Y s = 1) (hYm_01 : Y m = 0 ∨ Y m = 1) (hYl_ge : 3 - Y m ≤ Y l) (hj_pos : 0 < Y j) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 1 ∧
      ∀ r : Fin 3, r ≠ j → DR L (T.yRay r) pt ≤ (Y r : ℝ) := by
  have hjl : j ≠ l := fun h => hj (h ▸ hord_l)
  obtain ⟨k, hkl, hkj, _⟩ := fin3_third hjl
  have htr := T.shared_label_transfer hb hc L hNL hj hord_l hkj hkl
  by_cases hYk0 : Y k = 0
  · have hjs : j = s := by
      rcases (show j = s ∨ j = m by omega) with rfl | hjm
      · rfl
      · have hks : k = s := by omega
        subst hks; omega
    have hkm : k = m := by omega
    subst j; subst k
    obtain ⟨pt, hptL, hpx, hpt, hptl, hptk⟩ := htr.1 hnod_m
    refine ⟨pt, hptL, hpx, hpt, fun r hrj => ?_⟩
    rcases (show r = l ∨ r = m by omega) with hr | hr
    · subst r; exact le_trans hptl (by exact_mod_cast (by omega : 3 ≤ Y l))
    · subst r; rw [hptk]; exact_mod_cast hY0 m
  · have hYk1 : 1 ≤ Y k := by have := hY0 k; omega
    by_cases hYl3 : 3 ≤ Y l
    · obtain ⟨pt, hptL, hpx, hpt, hptl, hptk⟩ := htr.2.1
      refine ⟨pt, hptL, hpx, hpt, fun r hrj => ?_⟩
      rcases (show r = l ∨ r = k by omega) with hr | hr
      · subst r; exact le_trans hptl (by exact_mod_cast hYl3)
      · subst r; exact le_trans hptk (by exact_mod_cast hYk1)
    · by_cases hβjk : 1 ≤ T.β j k
      · obtain ⟨pt, hptL, hpx, hpt, hptl, hptk⟩ := htr.2.2 hβjk
        refine ⟨pt, hptL, hpx, hpt, fun r hrj => ?_⟩
        rcases (show r = l ∨ r = k by omega) with hr | hr
        · subst r; exact le_trans hptl (by exact_mod_cast (by omega : 2 ≤ Y l))
        · subst r; exact le_trans hptk (by exact_mod_cast hYk1)
      · obtain ⟨_, _, hpj, _, hβnn⟩ := T.shared_props (by omega) (by omega) hj
        have hβjk0 : T.β j k = 0 := by have := hβnn k; omega
        have hβjl1 : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hj hord_l
        have hBj1 : 1 ≤ T.xLen L j := T.xLen_pos L j
        by_cases hsum3 : 3 ≤ T.xLen L j + T.β j l
        · obtain ⟨pt, hptL, hpx, hpt, hptl, hptk⟩ :=
            T.shared_transfer_of_sum_le (by omega) (by omega) L hj hord_l (x := 2) (t := 1)
              (by norm_num) zero_le_one (by
                have h : (3 : ℝ) ≤ (T.xLen L j : ℝ) + (T.β j l : ℝ) := by exact_mod_cast hsum3
                linarith)
          refine ⟨pt, hptL, hpx, hpt, fun r hrj => ?_⟩
          rcases (show r = l ∨ r = k by omega) with hr | hr
          · subst r; exact le_trans hptl (by exact_mod_cast (by omega : 1 ≤ Y l))
          · subst r; rw [hptk k hkj hkl]; exact_mod_cast hY0 k
        · exfalso
          have hBj_eq1 : T.xLen L j = 1 := by omega
          have hβjl_eq1 : T.β j l = 1 := by omega
          have hYm_eq1 : Y m = 1 := by
            rcases (show (j = s ∧ k = m) ∨ (j = m ∧ k = s) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h2] at hYk1; omega
            · rw [h1] at hj_pos; omega
          have hYl_eq2 : Y l = 2 := by omega
          have habc1 : T.a L = 1 ∧ T.b = 1 ∧ T.c = 1 := by
            have haL := T.a_pos L
            have h4 : T.a L + T.b * 2 + T.c * 1 = 4 := by
              rw [← hYsum, fin3_sum_three hsl hml hms.symm, hYl_eq2, hYs_eq1, hYm_eq1]; norm_num
            omega
          apply hNL
          have hsum2 : ∀ p : Fin 4 → ℤ,
              D L (T.primRay j) p + D L (T.yRay j) p + D L (T.yRay k) p = 2 := by
            intro p
            have hW := T.D_primRay_eq L j p
            rw [hBj_eq1, hpj, fin3_sum_three hjl.symm hkj hkl.symm,
              T.β_self, hβjl_eq1, hβjk0] at hW
            have hm := T.mass_sum L p
            rw [fin3_sum_three hjl.symm hkj hkl.symm, habc1.1, habc1.2.1, habc1.2.2] at hm
            linarith
          have hne_jk : T.yRay j ≠ T.yRay k := fun e => hkj (T.yRay_injective e).symm
          have hne_pk : T.primRay j ≠ T.yRay k := fun e => by
            have h1 : D L (T.primRay j) (L.vertex (T.baseCone j)) = 1 := by
              unfold primRay; rw [D_oppRay_eq_edgeLength]; exact hBj_eq1
            have h2 : D L (T.yRay k) (L.vertex (T.baseCone j)) = 0 := by
              rw [← T.coneRays_yIdx j k hkj, D_tight]
            rw [e] at h1; omega
          have hne_pj : T.primRay j ≠ T.yRay j := fun e => by
            have h1 : D L (T.primRay j) (T.purePt L j 1 0) = 0 := by
              rw [T.D_primRay_eq, hBj_eq1, hpj, T.D_xRay_purePt, T.D_tRay_purePt,
                fin3_sum_three hjl.symm hkj hkl.symm, T.β_self,
                T.D_yRay_purePt_ne L hjl.symm, T.D_yRay_purePt_ne L hkj]; ring
            have h2 : D L (T.yRay j) (T.purePt L j 1 0) = 2 := by
              rw [T.D_yRay_purePt_self, habc1.1, habc1.2.1]; ring
            rw [e] at h1; omega
          exact sumTwoNarrow_of_three hne_pj hne_pk hne_jk hsum2

/-- **Section 10.2 — Plain Basis Box (`plainTri`):**
    Under nonshortness, no starting unit-coefficient double contraction, and no nondiagonal
    singleton specifying `i ≠ l` with `H_i ≥ 2`, `plainTri` (cost `(2, 1, 1, 1)`) places a box at
    `T.baseCone l` using Corollary `plaincor` (`plain_basis_ordinary_check`) and Lemma `transfer`
    (`shared_label_transfer`). -/
theorem plain_basis_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb : 1 ≤ T.b) (hc : 1 ≤ T.c)
    (hmaxP : T.MaxXAtT0GeTwo P) (hmaxQ : T.MaxXAtT0GeTwo Q)
    (hno2tP : ¬ TwoPlanes4D P T.tRay) (hno2tQ : ¬ TwoPlanes4D Q T.tRay)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (hHx3 : 3 ≤ D (P.add Q) T.xRay z)
    {l : Fin 3} (hord_l : T.IsOrdinary P Q l)
    (hnot_short : ¬ T.IsShortDir P Q z)
    (hno_dc : ¬ T.IsUnitDoubleContraction P l ∧ ¬ T.IsUnitDoubleContraction Q l)
    (hno_shift : ∀ i : Fin 3, i ≠ l → T.HasNondiagSingleton P Q i → D (P.add Q) (T.yRay i) z < 2) :
    HasBoxAt P Q z (T.baseCone l) := by
  have hN : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ SumTwoNarrow L := by
    rintro L (rfl | rfl); exact hNP; exact hNQ
  have hno_cus : ∀ (r : Fin 3), r ≠ l → ∀ (j : Fin 3), T.IsOrdinary P Q j → ∀ (hrj : r ≠ j),
      ¬ T.IsCollapsedUnitSingleton P j r hrj ∧ ¬ T.IsCollapsedUnitSingleton Q j r hrj := by
    intro r hrl j hj hrj
    have hside : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ¬ T.IsCollapsedUnitSingleton L j r hrj := by
      intro L hL hcus
      have hhas : T.HasNondiagSingleton P Q r :=
        ⟨j, hj, by rcases hL with rfl | rfl; exact Or.inl hcus.1; exact Or.inr hcus.1⟩
      have hlt2 := hno_shift r hrl hhas
      have hge1 := hpos (T.yRay r)
      exact hnot_short ⟨L, hL, j, r, hrj, hj, hcus, by omega⟩
    exact ⟨hside P (Or.inl rfl), hside Q (Or.inr rfl)⟩
  obtain ⟨s, m, hsl, hml, hms, hnod_m, hord_check⟩ :=
    T.plain_basis_ordinary_check hb (by omega) (fun hc0 => by omega)
      hmaxP hmaxQ hno2tP hno2tQ hNP hNQ hord_l hno_dc hno_cus
  let π := T.chartPerm l s m hsl hml hms.symm
  have hbox_L : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ∀ S : Finset (Fin 4),
      InP L (chartPt L (T.baseCone l) (fun j => plainTri.pCorner S (π.symm j))) := by
    intro L hL S
    have hpc := plainTri_corners S
    dsimp only at hpc
    change InP L (chartPt L (T.baseCone l) (fun j => corner plainTri.p_sh plainTri.steps S (π.symm j)))
    generalize corner plainTri.p_sh plainTri.steps S = c at hpc ⊢
    obtain ⟨hx0, hx2, ht01, hs01, hm01, hcs_lo, hcs_hi⟩ := hpc
    apply T.inP_baseCone_of_slice L l s m hsl hml hms.symm c
    let Y : Fin 3 → ℤ := fun r =>
      if r = s then c 2 else if r = m then c 3
      else T.a L + T.b * c 0 + T.c * c 1 - c 2 - c 3
    have hYs : Y s = c 2 := by simp [Y]
    have hYm : Y m = c 3 := by simp [Y, hms]
    have hYl : Y l = T.a L + T.b * c 0 + T.c * c 1 - c 2 - c 3 := by simp [Y, hsl.symm, hml.symm]
    have haL := T.a_pos L
    have hYsum : ∑ r : Fin 3, Y r = T.a L + T.b * c 0 + T.c * c 1 := by
      rw [fin3_sum_three hsl hml hms.symm, hYl, hYs, hYm]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = s ∨ r = m by omega) with rfl | rfl | rfl
      · rw [hYl]
        have ht0 : 0 ≤ c 1 := by omega
        have hs1 : c 2 ≤ 1 := by omega
        have hm1 : c 3 ≤ 1 := by omega
        nlinarith
      · rw [hYs]; omega
      · rw [hYm]; omega
    rcases (show (c 0 = 0 ∧ c 1 = 0) ∨ (c 0 = 0 ∧ c 1 = 1) ∨
        (c 0 = 1 ∧ c 1 = 0) ∨ (c 0 = 1 ∧ c 1 = 1) ∨
        (c 0 = 2 ∧ c 1 = 0) ∨ (c 0 = 2 ∧ c 1 = 1) by omega) with
        ⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩ | ⟨hx, ht⟩
    · -- `(0, 0)`: `full_section_00`.
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_00 L (fun r => (Y r : ℝ))
        (fun r => by exact_mod_cast hY0 r) (by
          have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * c 0 + T.c * c 1 : ℤ) : ℝ) := by
            exact_mod_cast hYsum
          rw [hx, ht] at h; push_cast at h; linarith)
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
    · -- `(0, 1)`: `full_section_01`.
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_01 L (by omega) (fun r => (Y r : ℝ))
        (fun r => by exact_mod_cast hY0 r) (by
          have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * c 0 + T.c * c 1 : ℤ) : ℝ) := by
            exact_mod_cast hYsum
          rw [hx, ht] at h; push_cast at h; linarith)
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
    · -- `(1, 0)`: `full_section_10`.
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.full_section_10 L (by omega) (fun r => (Y r : ℝ))
        (fun r => by exact_mod_cast hY0 r) (by
          have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * c 0 + T.c * c 1 : ℤ) : ℝ) := by
            exact_mod_cast hYsum
          rw [hx, ht] at h; push_cast at h; linarith)
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
    · -- `(1, 1)`: `Y l ≥ 1` and `l` is ordinary → `section_11_mem`.
      have hYl1 : 1 ≤ Y l := by
        rw [hYl, hx, ht]
        have hs1 : c 2 ≤ 1 := by omega
        have hm1 : c 3 ≤ 1 := by omega
        nlinarith
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := T.section_11_mem (by omega) (by omega) hL (fun r => (Y r : ℝ))
        (fun r => by exact_mod_cast hY0 r) (by
          have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.b * c 0 + T.c * c 1 : ℤ) : ℝ) := by
            exact_mod_cast hYsum
          rw [hx, ht] at h; push_cast at h; linarith)
        (Or.inr ⟨l, hord_l, by exact_mod_cast hYl1⟩)
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
    · -- `(2, 0)`: `Y s = 1`, `Y l ≥ 1` → `plain_basis_ordinary_check` + `shared_transfer_le_two`.
      have hYs1 : 1 ≤ Y s := by rw [hYs]; omega
      have hYl1 : 1 ≤ Y l := by
        rw [hYl, hx, ht]
        have hs1 : c 2 ≤ 1 := by omega
        have hm1 : c 3 ≤ 1 := by omega
        nlinarith
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ :=
        T.exists_int_of_transfer_test L 2 0 Y hY0 (by rwa [hx, ht] at hYsum) (by omega) fun j _ => by
          by_cases hj : T.IsOrdinary P Q j
          · exact (hord_check L hL j hj).1 Y hY0 hYl1 hYs1
          · obtain ⟨pt, hptL, hpx, hpt, hptl, hptk⟩ :=
              T.shared_transfer_le_two (by omega) (by omega) L hj hord_l (x := 2) (t := 0) (by norm_num) le_rfl (by norm_num)
            refine ⟨pt, hptL, hpx, hpt, fun r hrj => ?_⟩
            by_cases hrl : r = l
            · subst hrl; exact le_trans hptl (by exact_mod_cast hYl1)
            · rw [hptk r hrj hrl]; exact_mod_cast hY0 r
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
    · -- `(2, 1)`: `Y s = 1`, `Y m ∈ {0, 1}`, `Y l ≥ 3 - Y m` → `plaincor` + `plain_basis_21_shared`!
      have hYs_eq1 : Y s = 1 := by rw [hYs]; omega
      have hYm_01 : Y m = 0 ∨ Y m = 1 := by rw [hYm]; exact hm01
      have hYl_ge : 3 - Y m ≤ Y l := by rw [hYl, hYm, hx, ht]; nlinarith
      have hYsum21 : ∑ r : Fin 3, Y r = T.a L + T.b * 2 + T.c * 1 := by rwa [hx, ht] at hYsum
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ :=
        T.exists_int_of_transfer_test L 2 1 Y hY0 hYsum21 (by omega) fun j hj_pos => by
          by_cases hj : T.IsOrdinary P Q j
          · exact (hord_check L hL j hj).2 Y hY0 hYs_eq1 hYm_01 hYl_ge (by omega)
          · exact T.plain_basis_21_shared hb hc L (hN L hL) hsl hml hms hord_l hj
              (hnod_m L hL) Y hY0 hYsum21 hYs_eq1 hYm_01 hYl_ge hj_pos
      exact ⟨pt, hptL, by simpa [hx] using hpx, by simpa [ht] using hpt,
        by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
  refine ⟨plainTri, π, hbox_L P (Or.inl rfl), hbox_L Q (Or.inr rfl), fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z
    rw [T.coneRays_xIdx]; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z
    rw [T.coneRays_tIdx]; exact hpos T.tRay
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l s hsl)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay s)
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l m hml)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay m)

/-- **Section 10 Main Theorem (`single_mark_positive_box_or_split`):**
    For a marked triangle configuration `T` with TWO POSITIVE SLOPES (`1 ≤ T.b`, `1 ≤ T.c`),
    an interior lattice point `z ∈ (P + Q) ∩ ℤ^4` (`∀ r, 1 ≤ D (P + Q) r z`) with `5 ≤ H_x + H_t`,
    no narrow sum-2 triples (`¬ SumTwoNarrow P`, `¬ SumTwoNarrow Q`), and an ordinary starting
    label `l`, EITHER `z` splits directly (`Split P Q z`) OR `T.baseCone l` admits a valid
    unimodular 4D box (`HasBoxAt P Q z (T.baseCone l)`)! -/
theorem single_mark_positive_box_or_split (T : TriConfig F) (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hb : 1 ≤ T.b) (hc : 1 ≤ T.c)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hH5 : 5 ≤ D (P.add Q) T.xRay z + D (P.add Q) T.tRay z)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    {l : Fin 3} (hord_l : T.IsOrdinary P Q l) :
    Split P Q z ∨ HasBoxAt P Q z (T.baseCone l) := by
  -- Step 1: Rule out two-level facets in `xRay` or `tRay` on either `P` or `Q`.
  by_cases h2xP : TwoPlanes4D P T.xRay
  · exact Or.inl (two_planes_split_4d P Q P T.xRay h2xP z hz)
  by_cases h2xQ : TwoPlanes4D Q T.xRay
  · exact Or.inl (two_planes_split_4d P Q Q T.xRay h2xQ z hz)
  by_cases h2tP : TwoPlanes4D P T.tRay
  · exact Or.inl (two_planes_split_4d P Q P T.tRay h2tP z hz)
  by_cases h2tQ : TwoPlanes4D Q T.tRay
  · exact Or.inl (two_planes_split_4d P Q Q T.tRay h2tQ z hz)
  -- Step 2: Solve any nonshort direction `S` (`T` or `T.swap`) with `H_x ≥ 3` and `MaxXAtT0GeTwo P/Q`.
  have hsolve_dir : ∀ (S : TriConfig F), 1 ≤ S.b → 1 ≤ S.c →
      S.IsOrdinary P Q l →
      3 ≤ D (P.add Q) S.xRay z →
      ¬ TwoPlanes4D P S.tRay → ¬ TwoPlanes4D Q S.tRay →
      S.MaxXAtT0GeTwo P → S.MaxXAtT0GeTwo Q → ¬ S.IsShortDir P Q z →
      Split P Q z ∨ HasBoxAt P Q z (S.baseCone l) := by
    intro S hSb hSc hSord hSHx3 hS2tP hS2tQ hSmaxP hSmaxQ hSnotshort
    by_cases hshift : ∃ i : Fin 3, i ≠ l ∧ 2 ≤ D (P.add Q) (S.yRay i) z ∧ S.HasNondiagSingleton P Q i
    · obtain ⟨i, hil, hHi2, hsing⟩ := hshift
      exact Or.inr (S.shifted_basis_box P Q z hSb hSc hSmaxP hSmaxQ hS2tP hS2tQ hNP hNQ
        hpos hSHx3 hSord hil hHi2 hsing)
    · by_cases hdc : S.IsUnitDoubleContraction P l ∨ S.IsUnitDoubleContraction Q l
      · exact S.double_contraction_box_symm P Q z hSb (by omega) (fun hc0 => by omega)
          hz hpos hSHx3 hNP hNQ hSord hdc
      · push Not at hshift hdc
        exact Or.inr (S.plain_basis_box P Q z hSb hSc hSmaxP hSmaxQ hS2tP hS2tQ
          hNP hNQ hpos hSHx3 hSord hSnotshort hdc (fun i hil hs => by
            by_contra hge; exact hshift i hil (by omega) hs))
  -- Step 3: Pick `H_x ≥ 3` vs `H_t ≥ 3` (by `5 ≤ H_x + H_t`), apply `direction_reduction`, and dispatch!
  by_cases hHx3 : 3 ≤ D (P.add Q) T.xRay z
  · rcases T.direction_reduction P Q z hb hc hz hpos hHx3 h2xP h2xQ h2tP h2tQ l with
        hsp | hbox | ⟨h3, hmP, hmQ, hns⟩ | ⟨h3, hmP, hmQ, hns⟩
    · exact Or.inl hsp
    · exact Or.inr hbox
    · exact hsolve_dir T hb hc hord_l h3 h2tP h2tQ hmP hmQ hns
    · exact hsolve_dir T.swap hc hb ((T.isOrdinary_swap P Q l).mpr hord_l)
        h3 h2xP h2xQ hmP hmQ hns
  · have hHt3 : 3 ≤ D (P.add Q) T.tRay z := by omega
    rcases T.swap.direction_reduction P Q z hc hb hz hpos hHt3 h2tP h2tQ h2xP h2xQ l with
        hsp | hbox | ⟨h3, hmP, hmQ, hns⟩ | ⟨h3, hmP, hmQ, hns⟩
    · exact Or.inl hsp
    · exact Or.inr hbox
    · exact hsolve_dir T.swap hc hb ((T.isOrdinary_swap P Q l).mpr hord_l)
        h3 h2xP h2xQ hmP hmQ hns
    · rw [T.swap_swap] at hmP hmQ hns
      exact hsolve_dir T hb hc hord_l h3 h2tP h2tQ hmP hmQ hns

end TriConfig

end Oda4D
