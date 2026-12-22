/-
  Oda4D/Planar.lean
  Formalization of Appendix A.4, Lemma `planar` of `Oda_4D_Simplified.tex`:
  Let `U, V` be lattice polygons whose normal fans are obtained from a common smooth
  complete 2D fan `F₀` by optionally inserting the sum ray `u_a + u_b` in each maximal
  2-cone independently for `U` and `V`. Then `(U + V) ∩ ℤ² = (U ∩ ℤ²) + (V ∩ ℤ²)`.

  Structure:
  1. 2D unimodular fan helpers and `subdivideFan F₀ cut : SmoothFanD 2`.
  2. `OptionalInsertPolygon F₀` and common-refinement Minkowski sum `sumPolytope U V`.
  3. Part 1 (`planar_three_rays`, `|F₀| = 3`): constructive 10-line TU integer-point lemma
     `tu_interval_int_point` for `{a, b, a+b}` interval systems.
  4. Part 2 (`planar_ge_four_rays`, `|F₀| ≥ 4`): boundary splitting, `smallest_missing_corner`
     (`k = 2`) unit squares, one-sided cut square & trapezoid contradiction, and
     `CommonFan.weighted_local_criterion` on the common refinement.
  5. Unified main theorem `planar`.
-/
import Oda4D.Defs
import Oda4D.Geometry

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  basis_rank weighted_local_criterion)

/-! ### 1. Elementary `Fin 2` and 2D Unimodular Fan Helpers -/

section Helpers2D

/-- The unique index in `Fin 2` distinct from `j`. -/
def other2 (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0

lemma other2_ne (j : Fin 2) : other2 j ≠ j := by fin_cases j <;> decide

lemma other2_other2 (j : Fin 2) : other2 (other2 j) = j := by fin_cases j <;> decide

lemma fin2_eq_or (j x : Fin 2) : x = j ∨ x = other2 j := by fin_cases j <;> fin_cases x <;> decide

lemma fin2_exhaust {a b : Fin 2} (hab : a ≠ b) (x : Fin 2) : x = a ∨ x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> first | contradiction | decide

lemma intPairing_add_left {d : ℕ} (u v x : Fin d → ℤ) :
    intPairing (u + v) x = intPairing u x + intPairing v x := by
  simp [intPairing, add_mul, Finset.sum_add_distrib]

lemma intPairing_neg_left {d : ℕ} (u x : Fin d → ℤ) :
    intPairing (-u) x = -intPairing u x := by
  simp [intPairing, Finset.sum_neg_distrib]

lemma pairing_neg_left {d : ℕ} (u x : Fin d → ℝ) :
    pairing (-u) x = -pairing u x := by
  simp [pairing, Finset.sum_neg_distrib]

/-- Uniqueness of the inward edge step for any `2 × 2` unimodular row matrix `M`. -/
lemma unimod_edgeStep_unique {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : |M.det| = 1)
    (j : Fin 2) (v : Fin 2 → ℤ)
    (hv : ∀ l : Fin 2, intPairing (M l) v = if l = j then -1 else 0) :
    (fun k => -(unimodInv M k j)) = v := by
  have hmul := unimodInv_mul hdet
  ext k
  have hrow : ∀ m : Fin 2,
      ∑ l : Fin 2, unimodInv M k l * M l m = if k = m then 1 else 0 := by
    intro m
    have hm := congrFun (congrFun hmul k) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have hsum : ∑ l : Fin 2, unimodInv M k l * intPairing (M l) v = v k := by
    simp only [intPairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ m : Fin 2, ∑ l : Fin 2, unimodInv M k l * (M l m * v m)
        = ∑ m : Fin 2, (∑ l : Fin 2, unimodInv M k l * M l m) * v m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ m : Fin 2, (if k = m then (1 : ℤ) else 0) * v m :=
          Finset.sum_congr rfl fun m _ => by rw [hrow m]
      _ = v k := by simp
  have hsum2 : ∑ l : Fin 2, unimodInv M k l * intPairing (M l) v = -(unimodInv M k j) := by
    have hterm : ∀ l : Fin 2,
        unimodInv M k l * intPairing (M l) v = if l = j then -(unimodInv M k j) else 0 := by
      intro l
      rw [hv l]
      split_ifs with hlj
      · subst hlj; ring
      · ring
    rw [Finset.sum_congr rfl fun l _ => hterm l]
    simp
  linarith

/-- If a vector pairs to `0` with both edge steps at a cone `σ`, it is `0`. -/
lemma eq_zero_of_intPairing_edgeStep {F : SmoothFanD 2} (σ : F.ConeIdx) (v : Fin 2 → ℤ)
    (hv : ∀ j : Fin 2, intPairing v (F.edgeStep σ j) = 0) : v = 0 := by
  let Emat : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun j k => F.edgeStep σ j k)
  have hE : |Emat.det| = 1 := F.edgeBasis_unimod σ
  have hmul := unimodInv_mul hE
  ext k
  have hrow : ∀ m : Fin 2,
      ∑ j : Fin 2, unimodInv Emat k j * Emat j m = if k = m then 1 else 0 := by
    intro m
    have hm := congrFun (congrFun hmul k) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  have h0 : ∑ j : Fin 2, unimodInv Emat k j * intPairing v (F.edgeStep σ j) = 0 := by
    simp [hv]
  have h1 : ∑ j : Fin 2, unimodInv Emat k j * intPairing v (F.edgeStep σ j) = v k := by
    simp only [intPairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ m : Fin 2, ∑ j : Fin 2, unimodInv Emat k j * (v m * F.edgeStep σ j m)
        = ∑ m : Fin 2, (∑ j : Fin 2, unimodInv Emat k j * Emat j m) * v m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by simp only [Emat, Matrix.of_apply]; ring
      _ = ∑ m : Fin 2, (if k = m then (1 : ℤ) else 0) * v m :=
          Finset.sum_congr rfl fun m _ => by rw [hrow m]
      _ = v k := by simp
  simp only [Pi.zero_apply]
  linarith

/-- Every 2D smooth complete fan has at least 3 rays. -/
lemma fan2d_card_ge_three (F : SmoothFanD 2) : 3 ≤ Fintype.card F.RayIdx := by
  obtain ⟨σ⟩ := F.coneNonempty
  obtain ⟨opp, hopp_ne, _⟩ := F.adj_opp_pairing σ 0
  let r0 := F.coneRays σ 0
  let r1 := F.coneRays σ 1
  let r2 := F.coneRays (F.adj σ 0) opp
  have h01 : r0 ≠ r1 :=
    fun h => by have := F.coneRays_injective σ h; contradiction
  have h02 : r0 ≠ r2 := hopp_ne 0
  have h12 : r1 ≠ r2 := hopp_ne 1
  let S : Finset F.RayIdx := {r0, r1, r2}
  have hcard : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  exact hcard ▸ Finset.card_le_univ S

/-- Adjacent cone transition data in `SmoothFanD 2`. -/
lemma adj_cone_data2D (F : SmoothFanD 2) (σ : F.ConeIdx) {j l : Fin 2} (hjl : j ≠ l) :
    let τ := F.adj σ j
    ∃ opp m : Fin 2,
      opp ≠ m ∧
      F.coneRays τ m = F.coneRays σ l ∧
      (∀ k, F.coneRays σ k ≠ F.coneRays τ opp) ∧
      intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ j) = 1 ∧
      F.edgeStep τ m = F.edgeStep σ l -
        intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ l) • F.edgeStep σ j := by
  intro τ
  obtain ⟨opp, hopp_ne, hopp_pair⟩ := F.adj_opp_pairing σ j
  obtain ⟨m, hm⟩ := F.adj_shares σ j l hjl.symm
  have hom : opp ≠ m := fun heq => hopp_ne l (heq ▸ hm).symm
  have hp_ej : intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ j) = 1 := hopp_pair
  refine ⟨opp, m, hom, hm, hopp_ne, hp_ej, ?_⟩
  let v := F.edgeStep σ l - intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ l) • F.edgeStep σ j
  have hexp := F.expand_in_edgeBasis τ v
  have hcoeff : ∀ idx : Fin 2,
      -intPairing (F.ray (F.coneRays τ idx)) v = if idx = m then 1 else 0 := by
    intro idx
    rcases fin2_exhaust hom idx with rfl | rfl
    · dsimp only [v]
      rw [intPairing_sub_right, intPairing_smul_right, hp_ej]
      simp [hom]
    · dsimp only [τ, v]
      rw [hm, intPairing_sub_right, intPairing_smul_right,
          F.intPairing_coneRay_edgeStep σ l l, F.intPairing_coneRay_edgeStep σ l j]
      simp [hjl.symm]
  change F.edgeStep τ m = v
  symm
  calc v = ∑ idx : Fin 2, (-intPairing (F.ray (F.coneRays τ idx)) v) • F.edgeStep τ idx := hexp
    _ = ∑ idx : Fin 2, (if idx = m then (1 : ℤ) else 0) • F.edgeStep τ idx :=
          Finset.sum_congr rfl fun idx _ => by rw [hcoeff idx]
    _ = F.edgeStep τ m := by simp

/-- Integer points on a segment `[p, p + a • v]` lie in a smooth polytope `L`. -/
lemma inP_segment {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    {p v : Fin d → ℤ} {a x : ℤ}
    (h0 : InP L p) (ha : InP L (p + a • v)) (hx : 0 ≤ x) (hxa : x ≤ a) :
    InP L (p + x • v) := by
  intro i
  have h := ha i
  simp only [D_add, E_smul] at h ⊢
  rcases le_total 0 (E F i v) with he | he
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hxa he).trans (sub_nonneg.mp h))
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hx he).trans (h0 i))

/-- Real determinant of the inward edge basis at any cone `σ` of `F : SmoothFanD 2` is nonzero. -/
lemma edgeBasis_real_det_ne_zero (F : SmoothFanD 2) (σ : F.ConeIdx) :
    (Matrix.of (fun i k => (F.edgeStep σ i k : ℝ))).det ≠ 0 := by
  have h := F.chartSteps_det_ne_zero σ (1 : Matrix (Fin 2) (Fin 2) ℤ) (by simp)
  convert h using 3
  ext i k
  fin_cases i <;> simp [Matrix.one_apply]

end Helpers2D

/-! ### 2. Stellar Subdivision `subdivideFan F₀ cut` and `OptionalInsertPolygon` -/

section SubdivideFan

variable (F₀ : SmoothFanD 2) (cut : F₀.ConeIdx → Bool)

/-- Ray indices of the stellar subdivision of `F₀` at `cut`: original rays plus one sum ray
    per cone `σ` with `cut σ = true`. -/
abbrev SubRayIdx := F₀.RayIdx ⊕ {σ : F₀.ConeIdx // cut σ = true}

/-- Cone indices of the stellar subdivision of `F₀` at `cut`:
    each uncut cone `σ` produces `(σ, 0)`; each cut cone `σ` produces `(σ, 0)` and `(σ, 1)`. -/
abbrev SubConeIdx := {p : F₀.ConeIdx × Fin 2 // cut p.1 = false → p.2 = 0}

/-- Ray vectors of the stellar subdivision. -/
def subRay : SubRayIdx F₀ cut → (Fin 2 → ℤ)
  | Sum.inl r => F₀.ray r
  | Sum.inr ⟨σ, _⟩ => F₀.ray (F₀.coneRays σ 0) + F₀.ray (F₀.coneRays σ 1)

/-- Maximal cone rays of the stellar subdivision.
    When `cut σ = false`, `(σ, 0)` keeps both rays of `σ`.
    When `cut σ = true`, `(σ, k)` keeps original ray `k` at slot `k` and puts the sum ray
    at slot `other2 k`. -/
def subConeRays (c : SubConeIdx F₀ cut) (j : Fin 2) : SubRayIdx F₀ cut :=
  if h : cut c.1.1 = true then
    if j = c.1.2 then Sum.inl (F₀.coneRays c.1.1 j)
    else Sum.inr ⟨c.1.1, h⟩
  else
    Sum.inl (F₀.coneRays c.1.1 j)

lemma subConeRays_cut_eq (c : SubConeIdx F₀ cut) (ht : cut c.1.1 = true) {j : Fin 2}
    (hjk : j = c.1.2) :
    subConeRays F₀ cut c j = Sum.inl (F₀.coneRays c.1.1 j) := by
  simp [subConeRays, ht, hjk]

lemma subConeRays_cut_ne (c : SubConeIdx F₀ cut) (ht : cut c.1.1 = true) {j : Fin 2}
    (hjk : j ≠ c.1.2) :
    subConeRays F₀ cut c j = Sum.inr ⟨c.1.1, ht⟩ := by
  simp [subConeRays, ht, hjk]

lemma subConeRays_uncut (c : SubConeIdx F₀ cut) (hf : cut c.1.1 = false) (j : Fin 2) :
    subConeRays F₀ cut c j = Sum.inl (F₀.coneRays c.1.1 j) := by
  simp [subConeRays, hf]

lemma subCone_det (c : SubConeIdx F₀ cut) :
    (Matrix.of (fun j k => subRay F₀ cut (subConeRays F₀ cut c j) k)).det =
      (F₀.coneMatrix c.1.1).det := by
  rcases c with ⟨⟨σ, k⟩, hk⟩
  by_cases h : cut σ = true
  · fin_cases k
    · have h0 : subConeRays F₀ cut ⟨(σ, 0), hk⟩ 0 = Sum.inl (F₀.coneRays σ 0) :=
        subConeRays_cut_eq F₀ cut ⟨(σ, 0), hk⟩ h rfl
      have h1 : subConeRays F₀ cut ⟨(σ, 0), hk⟩ 1 = Sum.inr ⟨σ, h⟩ :=
        subConeRays_cut_ne F₀ cut ⟨(σ, 0), hk⟩ h (show (1 : Fin 2) ≠ 0 by decide)
      simp only [SmoothFanD.coneMatrix, Matrix.det_fin_two, Matrix.of_apply]
      change subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 0), hk⟩ 0) 0 *
          subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 0), hk⟩ 1) 1 -
        subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 0), hk⟩ 0) 1 *
          subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 0), hk⟩ 1) 0 = _
      rw [h0, h1]; simp only [subRay, Pi.add_apply]; ring
    · have h0 : subConeRays F₀ cut ⟨(σ, 1), hk⟩ 0 = Sum.inr ⟨σ, h⟩ :=
        subConeRays_cut_ne F₀ cut ⟨(σ, 1), hk⟩ h (show (0 : Fin 2) ≠ 1 by decide)
      have h1 : subConeRays F₀ cut ⟨(σ, 1), hk⟩ 1 = Sum.inl (F₀.coneRays σ 1) :=
        subConeRays_cut_eq F₀ cut ⟨(σ, 1), hk⟩ h rfl
      simp only [SmoothFanD.coneMatrix, Matrix.det_fin_two, Matrix.of_apply]
      change subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 1), hk⟩ 0) 0 *
          subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 1), hk⟩ 1) 1 -
        subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 1), hk⟩ 0) 1 *
          subRay F₀ cut (subConeRays F₀ cut ⟨(σ, 1), hk⟩ 1) 0 = _
      rw [h0, h1]; simp only [subRay, Pi.add_apply]; ring
  · have hf : cut σ = false := Bool.eq_false_iff.mpr h
    congr 1; ext j m
    simp [subConeRays_uncut F₀ cut ⟨(σ, k), hk⟩ hf j, subRay, SmoothFanD.coneMatrix]

lemma subCone_unimod (c : SubConeIdx F₀ cut) :
    |(Matrix.of (fun j k => subRay F₀ cut (subConeRays F₀ cut c j) k)).det| = 1 := by
  rw [subCone_det]
  exact F₀.cone_unimod c.1.1

/-- Shared ray index in `F₀.adj σ j` for `other2 j`. -/
def sharedIdx (σ : F₀.ConeIdx) (j : Fin 2) : Fin 2 :=
  Classical.choose (F₀.adj_shares σ j (other2 j) (other2_ne j))

lemma sharedIdx_spec (σ : F₀.ConeIdx) (j : Fin 2) :
    F₀.coneRays (F₀.adj σ j) (sharedIdx F₀ σ j) = F₀.coneRays σ (other2 j) :=
  Classical.choose_spec (F₀.adj_shares σ j (other2 j) (other2_ne j))

/-- Adjacency in the stellar subdivision `subdivideFan F₀ cut`. -/
def subAdj (c : SubConeIdx F₀ cut) (j : Fin 2) : SubConeIdx F₀ cut :=
  if h : cut c.1.1 = true ∧ j = c.1.2 then
    ⟨(c.1.1, other2 c.1.2), fun hf => by rw [h.1] at hf; contradiction⟩
  else
    let τ := F₀.adj c.1.1 j
    if hτ : cut τ = true then
      ⟨(τ, sharedIdx F₀ c.1.1 j), fun hf => by rw [hτ] at hf; contradiction⟩
    else
      ⟨(τ, 0), fun _ => rfl⟩

lemma subAdj_cut_keep (c : SubConeIdx F₀ cut) (j : Fin 2)
    (ht : cut c.1.1 = true) (hj : j = c.1.2) :
    subAdj F₀ cut c j = ⟨(c.1.1, other2 c.1.2), fun hf => by simp [ht] at hf⟩ := by
  simp [subAdj, ht, hj]

lemma subAdj_other_cut (c : SubConeIdx F₀ cut) (j : Fin 2)
    (h : ¬(cut c.1.1 = true ∧ j = c.1.2)) (hτ : cut (F₀.adj c.1.1 j) = true) :
    subAdj F₀ cut c j =
      ⟨(F₀.adj c.1.1 j, sharedIdx F₀ c.1.1 j), fun hf => by simp [hτ] at hf⟩ := by
  simp [subAdj, h, hτ]

lemma subAdj_other_uncut (c : SubConeIdx F₀ cut) (j : Fin 2)
    (h : ¬(cut c.1.1 = true ∧ j = c.1.2)) (hτ : cut (F₀.adj c.1.1 j) = false) :
    subAdj F₀ cut c j = ⟨(F₀.adj c.1.1 j, 0), fun _ => rfl⟩ := by
  simp [subAdj, h, hτ]

lemma subEdgeStep_uncut (c : SubConeIdx F₀ cut) (hf : cut c.1.1 = false) (j : Fin 2) :
    (fun m => -(unimodInv (Matrix.of (fun a b => subRay F₀ cut (subConeRays F₀ cut c a) b)) m j))
      = F₀.edgeStep c.1.1 j := by
  have hmat : Matrix.of (fun a b => subRay F₀ cut (subConeRays F₀ cut c a) b)
      = F₀.coneMatrix c.1.1 := by
    ext a b
    simp [subConeRays_uncut F₀ cut c hf a, subRay, SmoothFanD.coneMatrix]
  rw [hmat]; rfl

lemma subEdgeStep_cut_keep (c : SubConeIdx F₀ cut) (ht : cut c.1.1 = true) :
    (fun m => -(unimodInv (Matrix.of (fun a b => subRay F₀ cut (subConeRays F₀ cut c a) b))
      m c.1.2))
      = F₀.edgeStep c.1.1 c.1.2 - F₀.edgeStep c.1.1 (other2 c.1.2) := by
  apply unimod_edgeStep_unique (subCone_unimod F₀ cut c)
  intro l
  change intPairing (subRay F₀ cut (subConeRays F₀ cut c l))
    (F₀.edgeStep c.1.1 c.1.2 - F₀.edgeStep c.1.1 (other2 c.1.2)) = _
  rcases fin2_eq_or c.1.2 l with rfl | rfl
  · rw [subConeRays_cut_eq F₀ cut c ht rfl]
    simp only [subRay, intPairing_sub_right, F₀.intPairing_coneRay_edgeStep, ↓reduceIte]
    have hne : c.1.2 ≠ other2 c.1.2 := (other2_ne c.1.2).symm
    simp [hne]
  · rw [subConeRays_cut_ne F₀ cut c ht (other2_ne c.1.2)]
    simp only [subRay, intPairing_add_left, intPairing_sub_right,
      F₀.intPairing_coneRay_edgeStep, other2_ne c.1.2, ↓reduceIte]
    rcases c with ⟨⟨σ, k⟩, _⟩
    fin_cases k <;> simp [other2]

lemma subEdgeStep_cut_sum (c : SubConeIdx F₀ cut) (ht : cut c.1.1 = true) :
    (fun m => -(unimodInv (Matrix.of (fun a b => subRay F₀ cut (subConeRays F₀ cut c a) b))
      m (other2 c.1.2)))
      = F₀.edgeStep c.1.1 (other2 c.1.2) := by
  apply unimod_edgeStep_unique (subCone_unimod F₀ cut c)
  intro l
  change intPairing (subRay F₀ cut (subConeRays F₀ cut c l))
    (F₀.edgeStep c.1.1 (other2 c.1.2)) = _
  rcases fin2_eq_or c.1.2 l with rfl | rfl
  · rw [subConeRays_cut_eq F₀ cut c ht rfl]
    simp only [subRay, F₀.intPairing_coneRay_edgeStep, (other2_ne c.1.2).symm, ↓reduceIte]
  · rw [subConeRays_cut_ne F₀ cut c ht (other2_ne c.1.2)]
    simp only [subRay, intPairing_add_left, F₀.intPairing_coneRay_edgeStep, ↓reduceIte]
    rcases c with ⟨⟨σ, k⟩, _⟩
    fin_cases k <;> simp [other2]

/-- Stellar subdivision of a smooth complete 2D fan `F₀` by inserting the sum ray `u₀ + u₁`
    in every maximal cone `σ` with `cut σ = true`. -/
def subdivideFan (F₀ : SmoothFanD 2) (cut : F₀.ConeIdx → Bool) : SmoothFanD 2 where
  RayIdx := SubRayIdx F₀ cut
  ConeIdx := SubConeIdx F₀ cut
  coneNonempty := by
    obtain ⟨σ⟩ := F₀.coneNonempty
    exact ⟨⟨(σ, 0), fun _ => rfl⟩⟩
  ray := subRay F₀ cut
  coneRays := subConeRays F₀ cut
  cone_unimod := subCone_unimod F₀ cut
  complete := by
    intro w
    obtain ⟨σ, a, ha, hw⟩ := F₀.complete w
    by_cases h : cut σ = true
    · rcases le_total (a 1) (a 0) with hle | hle
      · let c0 : SubConeIdx F₀ cut := ⟨(σ, 0), fun hf => by simp [h] at hf⟩
        refine ⟨c0, fun j => if j = 0 then a 0 - a 1 else a 1, ?_, ?_⟩
        · intro j; fin_cases j <;> simp [sub_nonneg.mpr hle, ha 1]
        · rw [hw, Fin.sum_univ_two, Fin.sum_univ_two]
          rw [subConeRays_cut_eq F₀ cut c0 h rfl,
              subConeRays_cut_ne F₀ cut c0 h (show (1 : Fin 2) ≠ 0 by decide)]
          simp only [subRay, toReal_add, ↓reduceIte, Fin.one_eq_zero_iff]
          ext k; simp; ring
      · let c1 : SubConeIdx F₀ cut := ⟨(σ, 1), fun hf => by simp [h] at hf⟩
        refine ⟨c1, fun j => if j = 0 then a 0 else a 1 - a 0, ?_, ?_⟩
        · intro j; fin_cases j <;> simp [sub_nonneg.mpr hle, ha 0]
        · rw [hw, Fin.sum_univ_two, Fin.sum_univ_two]
          rw [subConeRays_cut_ne F₀ cut c1 h (show (0 : Fin 2) ≠ 1 by decide),
              subConeRays_cut_eq F₀ cut c1 h rfl]
          simp only [subRay, toReal_add, ↓reduceIte, Fin.one_eq_zero_iff]
          ext k; simp; ring
    · have hf : cut σ = false := Bool.eq_false_iff.mpr h
      let c0 : SubConeIdx F₀ cut := ⟨(σ, 0), fun _ => rfl⟩
      refine ⟨c0, a, ha, ?_⟩
      rw [hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [subConeRays_uncut F₀ cut c0 hf j]; rfl
  ray_in_cone := by
    rintro (r | ⟨σ, hσ⟩)
    · obtain ⟨σ, j, hj⟩ := F₀.ray_in_cone r
      by_cases h : cut σ = true
      · let cj : SubConeIdx F₀ cut := ⟨(σ, j), fun hf => by simp [h] at hf⟩
        exact ⟨cj, j, by rw [subConeRays_cut_eq F₀ cut cj h rfl, hj]⟩
      · have hf : cut σ = false := Bool.eq_false_iff.mpr h
        let c0 : SubConeIdx F₀ cut := ⟨(σ, 0), fun _ => rfl⟩
        exact ⟨c0, j, by rw [subConeRays_uncut F₀ cut c0 hf j, hj]⟩
    · let c0 : SubConeIdx F₀ cut := ⟨(σ, 0), fun hf => by simp [hσ] at hf⟩
      exact ⟨c0, 1, subConeRays_cut_ne F₀ cut c0 hσ (show (1 : Fin 2) ≠ 0 by decide)⟩
  adj := subAdj F₀ cut
  adj_shares := by
    intro c j l hlj
    have hl_eq : l = other2 j := by
      rcases fin2_eq_or j l with rfl | rfl
      · exact absurd rfl hlj
      · rfl
    subst hl_eq
    by_cases h : cut c.1.1 = true ∧ j = c.1.2
    · refine ⟨c.1.2, ?_⟩
      let c' : SubConeIdx F₀ cut :=
        ⟨(c.1.1, other2 c.1.2), fun hf => by simp [h.1] at hf⟩
      have hadj : subAdj F₀ cut c j = c' := subAdj_cut_keep F₀ cut c j h.1 h.2
      rw [hadj,
          subConeRays_cut_ne F₀ cut c' h.1 (other2_ne c.1.2).symm,
          subConeRays_cut_ne F₀ cut c h.1 (by rw [h.2]; exact other2_ne c.1.2)]
    · let τ := F₀.adj c.1.1 j
      have hm := sharedIdx_spec F₀ c.1.1 j
      refine ⟨sharedIdx F₀ c.1.1 j, ?_⟩
      have hc_ray : subConeRays F₀ cut c (other2 j) = Sum.inl (F₀.coneRays c.1.1 (other2 j)) := by
        by_cases hc : cut c.1.1 = true
        · have hjne : j ≠ c.1.2 := fun heq => h ⟨hc, heq⟩
          have hoj : other2 j = c.1.2 := by
            rcases fin2_eq_or j c.1.2 with heq | heq
            · exact absurd heq.symm hjne
            · exact heq.symm
          exact subConeRays_cut_eq F₀ cut c hc hoj
        · exact subConeRays_uncut F₀ cut c (Bool.eq_false_iff.mpr hc) (other2 j)
      rw [hc_ray]
      by_cases hτ : cut τ = true
      · let c' : SubConeIdx F₀ cut :=
          ⟨(τ, sharedIdx F₀ c.1.1 j), fun hf => by simp [hτ] at hf⟩
        have hadj : subAdj F₀ cut c j = c' := subAdj_other_cut F₀ cut c j h hτ
        rw [hadj, subConeRays_cut_eq F₀ cut c' hτ rfl, hm]
      · have hτf : cut τ = false := Bool.eq_false_iff.mpr hτ
        let c' : SubConeIdx F₀ cut := ⟨(τ, 0), fun _ => rfl⟩
        have hadj : subAdj F₀ cut c j = c' := subAdj_other_uncut F₀ cut c j h hτf
        rw [hadj, subConeRays_uncut F₀ cut c' hτf, hm]
  adj_not_mem := by
    intro c j m
    by_cases h : cut c.1.1 = true ∧ j = c.1.2
    · let c' : SubConeIdx F₀ cut :=
        ⟨(c.1.1, other2 c.1.2), fun hf => by simp [h.1] at hf⟩
      have hadj : subAdj F₀ cut c j = c' := subAdj_cut_keep F₀ cut c j h.1 h.2
      rw [hadj, subConeRays_cut_eq F₀ cut c h.1 h.2]
      by_cases hm : m = other2 c.1.2
      · rw [subConeRays_cut_eq F₀ cut c' h.1 hm]
        intro heq
        have hinj := F₀.coneRays_injective c.1.1 (Sum.inl.inj heq)
        exact other2_ne c.1.2 (hm ▸ (hinj.trans h.2))
      · rw [subConeRays_cut_ne F₀ cut c' h.1 hm]
        exact Sum.inr_ne_inl
    · let τ := F₀.adj c.1.1 j
      have hτ_ne_σ : τ ≠ c.1.1 := by
        intro heq
        have := F₀.adj_not_mem c.1.1 j j
        change F₀.coneRays τ j ≠ F₀.coneRays c.1.1 j at this
        rw [heq] at this; exact this rfl
      by_cases hτ : cut τ = true
      · let c' : SubConeIdx F₀ cut :=
          ⟨(τ, sharedIdx F₀ c.1.1 j), fun hf => by simp [hτ] at hf⟩
        have hadj : subAdj F₀ cut c j = c' := subAdj_other_cut F₀ cut c j h hτ
        rw [hadj]
        by_cases hc : cut c.1.1 = true
        · have hjne : j ≠ c.1.2 := fun heq => h ⟨hc, heq⟩
          rw [subConeRays_cut_ne F₀ cut c hc hjne]
          by_cases hm : m = sharedIdx F₀ c.1.1 j
          · rw [subConeRays_cut_eq F₀ cut c' hτ hm]; exact Sum.inl_ne_inr
          · rw [subConeRays_cut_ne F₀ cut c' hτ hm]
            intro heq; exact hτ_ne_σ (congrArg Subtype.val (Sum.inr.inj heq))
        · rw [subConeRays_uncut F₀ cut c (Bool.eq_false_iff.mpr hc) j]
          by_cases hm : m = sharedIdx F₀ c.1.1 j
          · rw [subConeRays_cut_eq F₀ cut c' hτ hm]
            intro heq; exact F₀.adj_not_mem c.1.1 j m (Sum.inl.inj heq)
          · rw [subConeRays_cut_ne F₀ cut c' hτ hm]; exact Sum.inr_ne_inl
      · have hτf : cut τ = false := Bool.eq_false_iff.mpr hτ
        let c' : SubConeIdx F₀ cut := ⟨(τ, 0), fun _ => rfl⟩
        have hadj : subAdj F₀ cut c j = c' := subAdj_other_uncut F₀ cut c j h hτf
        rw [hadj, subConeRays_uncut F₀ cut c' hτf m]
        by_cases hc : cut c.1.1 = true
        · have hjne : j ≠ c.1.2 := fun heq => h ⟨hc, heq⟩
          rw [subConeRays_cut_ne F₀ cut c hc hjne]; exact Sum.inl_ne_inr
        · rw [subConeRays_uncut F₀ cut c (Bool.eq_false_iff.mpr hc) j]
          intro heq; exact F₀.adj_not_mem c.1.1 j m (Sum.inl.inj heq)
  adj_opp_pairing := by
    intro c j
    by_cases h : cut c.1.1 = true ∧ j = c.1.2
    · let c' : SubConeIdx F₀ cut :=
        ⟨(c.1.1, other2 c.1.2), fun hf => by simp [h.1] at hf⟩
      have hadj : subAdj F₀ cut c j = c' := subAdj_cut_keep F₀ cut c j h.1 h.2
      refine ⟨other2 c.1.2, ?_, ?_⟩
      · intro l
        rw [hadj, subConeRays_cut_eq F₀ cut c' h.1 rfl]
        by_cases hl : l = c.1.2
        · rw [subConeRays_cut_eq F₀ cut c h.1 hl]
          intro heq
          have h1 : l = other2 c.1.2 := F₀.coneRays_injective c.1.1 (Sum.inl.inj heq)
          exact other2_ne c.1.2 (h1.symm.trans hl)
        · rw [subConeRays_cut_ne F₀ cut c h.1 hl]; exact Sum.inr_ne_inl
      · rw [hadj, subConeRays_cut_eq F₀ cut c' h.1 rfl,
            h.2, subEdgeStep_cut_keep F₀ cut c h.1]
        change intPairing (F₀.ray (F₀.coneRays c.1.1 (other2 c.1.2)))
          (F₀.edgeStep c.1.1 c.1.2 - F₀.edgeStep c.1.1 (other2 c.1.2)) = 1
        rw [intPairing_sub_right, F₀.intPairing_coneRay_edgeStep, F₀.intPairing_coneRay_edgeStep]
        simp [other2_ne c.1.2]
    · let τ := F₀.adj c.1.1 j
      have hτ_ne_σ : τ ≠ c.1.1 := by
        intro heq
        have := F₀.adj_not_mem c.1.1 j j
        change F₀.coneRays τ j ≠ F₀.coneRays c.1.1 j at this
        rw [heq] at this; exact this rfl
      obtain ⟨opp, hopp_ne, hopp_pair⟩ := F₀.adj_opp_pairing c.1.1 j
      have hm := sharedIdx_spec F₀ c.1.1 j
      have hopp_ne_m : opp ≠ sharedIdx F₀ c.1.1 j := by
        intro heq
        have := hopp_ne (other2 j)
        rw [← hm, ← heq] at this; exact this rfl
      have hedge :
          (fun k => -(unimodInv (Matrix.of (fun a b =>
            subRay F₀ cut (subConeRays F₀ cut c a) b)) k j))
          = F₀.edgeStep c.1.1 j := by
        by_cases hc : cut c.1.1 = true
        · have hjne : j ≠ c.1.2 := fun heq => h ⟨hc, heq⟩
          have hj_eq : j = other2 c.1.2 := by
            rcases fin2_eq_or c.1.2 j with heq | heq
            · exact absurd heq hjne
            · exact heq
          rw [hj_eq]; exact subEdgeStep_cut_sum F₀ cut c hc
        · exact subEdgeStep_uncut F₀ cut c (Bool.eq_false_iff.mpr hc) j
      refine ⟨opp, ?_, ?_⟩
      · intro l
        by_cases hτ : cut τ = true
        · let c' : SubConeIdx F₀ cut :=
            ⟨(τ, sharedIdx F₀ c.1.1 j), fun hf => by simp [hτ] at hf⟩
          have hadj : subAdj F₀ cut c j = c' := subAdj_other_cut F₀ cut c j h hτ
          rw [hadj, subConeRays_cut_ne F₀ cut c' hτ hopp_ne_m]
          by_cases hc : cut c.1.1 = true
          · by_cases hl : l = c.1.2
            · rw [subConeRays_cut_eq F₀ cut c hc hl]; exact Sum.inl_ne_inr
            · rw [subConeRays_cut_ne F₀ cut c hc hl]
              intro heq; exact hτ_ne_σ (congrArg Subtype.val (Sum.inr.inj heq)).symm
          · rw [subConeRays_uncut F₀ cut c (Bool.eq_false_iff.mpr hc) l]; exact Sum.inl_ne_inr
        · have hτf : cut τ = false := Bool.eq_false_iff.mpr hτ
          let c' : SubConeIdx F₀ cut := ⟨(τ, 0), fun _ => rfl⟩
          have hadj : subAdj F₀ cut c j = c' := subAdj_other_uncut F₀ cut c j h hτf
          rw [hadj, subConeRays_uncut F₀ cut c' hτf opp]
          by_cases hc : cut c.1.1 = true
          · by_cases hl : l = c.1.2
            · rw [subConeRays_cut_eq F₀ cut c hc hl]
              intro heq; exact hopp_ne l (Sum.inl.inj heq)
            · rw [subConeRays_cut_ne F₀ cut c hc hl]; exact Sum.inr_ne_inl
          · rw [subConeRays_uncut F₀ cut c (Bool.eq_false_iff.mpr hc) l]
            intro heq; exact hopp_ne l (Sum.inl.inj heq)
      · rw [hedge]
        by_cases hτ : cut τ = true
        · let c' : SubConeIdx F₀ cut :=
            ⟨(τ, sharedIdx F₀ c.1.1 j), fun hf => by simp [hτ] at hf⟩
          have hadj : subAdj F₀ cut c j = c' := subAdj_other_cut F₀ cut c j h hτ
          rw [hadj, subConeRays_cut_ne F₀ cut c' hτ hopp_ne_m]
          change intPairing (F₀.ray (F₀.coneRays τ 0) + F₀.ray (F₀.coneRays τ 1))
            (F₀.edgeStep c.1.1 j) = 1
          have hsum_pair :
              F₀.ray (F₀.coneRays τ 0) + F₀.ray (F₀.coneRays τ 1)
                = F₀.ray (F₀.coneRays τ (sharedIdx F₀ c.1.1 j)) + F₀.ray (F₀.coneRays τ opp) := by
            have h01 := hopp_ne_m
            generalize sharedIdx F₀ c.1.1 j = m' at h01 ⊢
            fin_cases opp <;> fin_cases m' <;> simp_all [add_comm]
          rw [hsum_pair, intPairing_add_left, hm, F₀.intPairing_coneRay_edgeStep]
          simp only [other2_ne j, ↓reduceIte, zero_add]
          exact hopp_pair
        · have hτf : cut τ = false := Bool.eq_false_iff.mpr hτ
          let c' : SubConeIdx F₀ cut := ⟨(τ, 0), fun _ => rfl⟩
          have hadj : subAdj F₀ cut c j = c' := subAdj_other_uncut F₀ cut c j h hτf
          rw [hadj, subConeRays_uncut F₀ cut c' hτf opp]
          exact hopp_pair

lemma subdivideFan_edgeStep_uncut (c : (subdivideFan F₀ cut).ConeIdx) (hf : cut c.1.1 = false)
    (j : Fin 2) :
    (subdivideFan F₀ cut).edgeStep c j = F₀.edgeStep c.1.1 j :=
  subEdgeStep_uncut F₀ cut c hf j

lemma subdivideFan_edgeStep_cut_keep (c : (subdivideFan F₀ cut).ConeIdx) (ht : cut c.1.1 = true) :
    (subdivideFan F₀ cut).edgeStep c c.1.2
      = F₀.edgeStep c.1.1 c.1.2 - F₀.edgeStep c.1.1 (other2 c.1.2) :=
  subEdgeStep_cut_keep F₀ cut c ht

lemma subdivideFan_edgeStep_cut_sum (c : (subdivideFan F₀ cut).ConeIdx) (ht : cut c.1.1 = true) :
    (subdivideFan F₀ cut).edgeStep c (other2 c.1.2)
      = F₀.edgeStep c.1.1 (other2 c.1.2) :=
  subEdgeStep_cut_sum F₀ cut c ht

end SubdivideFan

/-- A lattice polygon whose normal fan is obtained from a common smooth complete 2D fan `F₀`
    by optionally inserting the cone-sum ray `u_a + u_b` in each maximal 2-cone `σ` where
    `cut σ = true`. -/
structure OptionalInsertPolygon (F₀ : SmoothFanD 2) where
  cut : F₀.ConeIdx → Bool
  poly : SmoothPolytopeD (subdivideFan F₀ cut)

namespace OptionalInsertPolygon

variable {F₀ : SmoothFanD 2}

/-- The underlying compact convex polygon `U ⊂ ℝ²`. -/
def toSet (U : OptionalInsertPolygon F₀) : Set (Fin 2 → ℝ) := U.poly.toSet

/-- Support value on an original ray of `F₀`. -/
def hOrig (U : OptionalInsertPolygon F₀) (r : F₀.RayIdx) : ℤ :=
  U.poly.h (Sum.inl r)

/-- Support value on an inserted sum ray of `U`. -/
def hCut (U : OptionalInsertPolygon F₀) (σ : F₀.ConeIdx) (h : U.cut σ = true) : ℤ :=
  U.poly.h (Sum.inr ⟨σ, h⟩)

/-- Extended support function of `U` on any finer subdivision `cut' ≥ U.cut`. -/
def liftH (U : OptionalInsertPolygon F₀) (cut' : F₀.ConeIdx → Bool)
    (_hle : ∀ σ, U.cut σ = true → cut' σ = true) :
    (subdivideFan F₀ cut').RayIdx → ℤ
  | Sum.inl r => U.hOrig r
  | Sum.inr ⟨σ, _⟩ =>
    if hU : U.cut σ = true then U.hCut σ hU
    else U.hOrig (F₀.coneRays σ 0) + U.hOrig (F₀.coneRays σ 1)

/-- Matched vertex of `U` for any cone `τ` of a finer subdivision `cut' ≥ U.cut`. -/
def liftVert (U : OptionalInsertPolygon F₀) (cut' : F₀.ConeIdx → Bool)
    (_hle : ∀ σ, U.cut σ = true → cut' σ = true)
    (τ : (subdivideFan F₀ cut').ConeIdx) : Fin 2 → ℤ :=
  if hU : U.cut τ.1.1 = true then
    U.poly.vertex ⟨τ.1, fun hf => by rw [hU] at hf; contradiction⟩
  else
    U.poly.vertex ⟨(τ.1.1, 0), fun _ => rfl⟩

lemma liftVert_mem (U : OptionalInsertPolygon F₀) (cut' : F₀.ConeIdx → Bool)
    (hle : ∀ σ, U.cut σ = true → cut' σ = true)
    (τ : (subdivideFan F₀ cut').ConeIdx) :
    InP U.poly (U.liftVert cut' hle τ) := by
  unfold liftVert
  split_ifs <;> exact InP.vert U.poly _

lemma liftH_le_of_mem_toSet (U : OptionalInsertPolygon F₀) (cut' : F₀.ConeIdx → Bool)
    (hle : ∀ σ, U.cut σ = true → cut' σ = true)
    {x : Fin 2 → ℝ} (hx : x ∈ U.toSet) (r : (subdivideFan F₀ cut').RayIdx) :
    pairing (toReal ((subdivideFan F₀ cut').ray r)) x ≤ (U.liftH cut' hle r : ℝ) := by
  rcases r with r0 | ⟨σ, hσ⟩
  · exact hx (Sum.inl r0)
  · simp only [liftH]
    split_ifs with hU
    · exact hx (Sum.inr ⟨σ, hU⟩)
    · have h0 : pairing (toReal (F₀.ray (F₀.coneRays σ 0))) x ≤ (U.hOrig (F₀.coneRays σ 0) : ℝ) :=
        hx (Sum.inl (F₀.coneRays σ 0))
      have h1 : pairing (toReal (F₀.ray (F₀.coneRays σ 1))) x ≤ (U.hOrig (F₀.coneRays σ 1) : ℝ) :=
        hx (Sum.inl (F₀.coneRays σ 1))
      change pairing (toReal (F₀.ray (F₀.coneRays σ 0) + F₀.ray (F₀.coneRays σ 1))) x ≤ _
      rw [toReal_add, pairing_add_left]
      push_cast
      linarith

lemma liftH_le_of_inP (U : OptionalInsertPolygon F₀) (cut' : F₀.ConeIdx → Bool)
    (hle : ∀ σ, U.cut σ = true → cut' σ = true)
    {p : Fin 2 → ℤ} (hp : InP U.poly p) (r : (subdivideFan F₀ cut').RayIdx) :
    intPairing ((subdivideFan F₀ cut').ray r) p ≤ U.liftH cut' hle r := by
  have h := U.liftH_le_of_mem_toSet cut' hle (inP_iff.mp hp) r
  rw [pairing_toReal] at h
  exact_mod_cast h

lemma liftH_tight (U : OptionalInsertPolygon F₀) (cut' : F₀.ConeIdx → Bool)
    (hle : ∀ σ, U.cut σ = true → cut' σ = true)
    (τ : (subdivideFan F₀ cut').ConeIdx) (j : Fin 2) :
    intPairing ((subdivideFan F₀ cut').ray ((subdivideFan F₀ cut').coneRays τ j))
      (U.liftVert cut' hle τ)
      = U.liftH cut' hle ((subdivideFan F₀ cut').coneRays τ j) := by
  rcases τ with ⟨⟨σ, k⟩, hk⟩
  by_cases hU : U.cut σ = true
  · have hcut' : cut' σ = true := hle σ hU
    let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, k), fun hf => by simp [hU] at hf⟩
    have ht := U.poly.vertex_tight cU j
    simp only [liftVert, hU, ↓reduceDIte]
    change intPairing (subRay F₀ cut' (subConeRays F₀ cut' ⟨(σ, k), hk⟩ j)) (U.poly.vertex cU)
      = U.liftH cut' hle (subConeRays F₀ cut' ⟨(σ, k), hk⟩ j)
    by_cases hjk : j = k
    · rw [subConeRays_cut_eq F₀ cut' ⟨(σ, k), hk⟩ hcut' hjk]
      simp only [subRay, liftH, hOrig]
      change intPairing (subRay F₀ U.cut (subConeRays F₀ U.cut cU j)) (U.poly.vertex cU)
        = U.poly.h (subConeRays F₀ U.cut cU j) at ht
      rwa [subConeRays_cut_eq F₀ U.cut cU hU hjk] at ht
    · rw [subConeRays_cut_ne F₀ cut' ⟨(σ, k), hk⟩ hcut' hjk]
      simp only [subRay, liftH, hU, ↓reduceDIte, hCut]
      change intPairing (subRay F₀ U.cut (subConeRays F₀ U.cut cU j)) (U.poly.vertex cU)
        = U.poly.h (subConeRays F₀ U.cut cU j) at ht
      rwa [subConeRays_cut_ne F₀ U.cut cU hU hjk] at ht
  · have hUf : U.cut σ = false := Bool.eq_false_iff.mpr hU
    let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
    have ht0 := U.poly.vertex_tight cU 0
    have ht1 := U.poly.vertex_tight cU 1
    have ht0' : intPairing (F₀.ray (F₀.coneRays σ 0)) (U.poly.vertex cU)
        = U.hOrig (F₀.coneRays σ 0) := by
      simpa [cU, subdivideFan, subConeRays, hUf, subRay, hOrig] using ht0
    have ht1' : intPairing (F₀.ray (F₀.coneRays σ 1)) (U.poly.vertex cU)
        = U.hOrig (F₀.coneRays σ 1) := by
      simpa [cU, subdivideFan, subConeRays, hUf, subRay, hOrig] using ht1
    simp only [liftVert, hUf, Bool.false_eq_true, ↓reduceDIte]
    change intPairing (subRay F₀ cut' (subConeRays F₀ cut' ⟨(σ, k), hk⟩ j)) (U.poly.vertex cU)
      = U.liftH cut' hle (subConeRays F₀ cut' ⟨(σ, k), hk⟩ j)
    by_cases hcut' : cut' σ = true
    · by_cases hjk : j = k
      · rw [subConeRays_cut_eq F₀ cut' ⟨(σ, k), hk⟩ hcut' hjk]
        simp only [subRay, liftH]
        fin_cases j
        · simpa using ht0'
        · simpa using ht1'
      · rw [subConeRays_cut_ne F₀ cut' ⟨(σ, k), hk⟩ hcut' hjk]
        simp only [subRay, liftH, hUf, Bool.false_eq_true, ↓reduceDIte, intPairing_add_left]
        rw [ht0', ht1']
    · have hcf : cut' σ = false := Bool.eq_false_iff.mpr hcut'
      rw [subConeRays_uncut F₀ cut' ⟨(σ, k), hk⟩ hcf j]
      simp only [subRay, liftH]
      fin_cases j
      · simpa using ht0'
      · simpa using ht1'

lemma liftH_strict_of_cut_match (U : OptionalInsertPolygon F₀) (cut' : F₀.ConeIdx → Bool)
    (hle : ∀ σ, U.cut σ = true → cut' σ = true)
    (τ : (subdivideFan F₀ cut').ConeIdx) (r : (subdivideFan F₀ cut').RayIdx)
    (hr : ∀ j : Fin 2, (subdivideFan F₀ cut').coneRays τ j ≠ r)
    (hmatch : match r with
      | Sum.inl _ => (cut' τ.1.1 = false) ∨ (U.cut τ.1.1 = true) ∨
                     (∀ j : Fin 2, Sum.inl (F₀.coneRays τ.1.1 j) ≠ r)
      | Sum.inr ⟨σ', _⟩ => U.cut σ' = true) :
    intPairing ((subdivideFan F₀ cut').ray r) (U.liftVert cut' hle τ) < U.liftH cut' hle r := by
  rcases τ with ⟨⟨σ, k⟩, hk⟩
  rcases r with r0 | ⟨σ', hσ'⟩
  · by_cases hU : U.cut σ = true
    · have hcut' : cut' σ = true := hle σ hU
      let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, k), fun hf => by simp [hU] at hf⟩
      have hne : ∀ j : Fin 2, (subdivideFan F₀ U.cut).coneRays cU j ≠ Sum.inl r0 := by
        intro j heq
        have hrj := hr j
        by_cases hjk : j = k
        · change subConeRays F₀ U.cut cU j = Sum.inl r0 at heq
          change subConeRays F₀ cut' ⟨(σ, k), hk⟩ j ≠ Sum.inl r0 at hrj
          rw [subConeRays_cut_eq F₀ U.cut cU hU hjk] at heq
          rw [subConeRays_cut_eq F₀ cut' ⟨(σ, k), hk⟩ hcut' hjk] at hrj
          exact hrj (congrArg Sum.inl (Sum.inl.inj heq))
        · change subConeRays F₀ U.cut cU j = Sum.inl r0 at heq
          rw [subConeRays_cut_ne F₀ U.cut cU hU hjk] at heq
          exact Sum.inr_ne_inl heq
      have hst := U.poly.vertex_strict cU (Sum.inl r0) hne
      simpa [liftVert, hU, cU, subdivideFan, subRay, liftH, hOrig] using hst
    · have hUf : U.cut σ = false := Bool.eq_false_iff.mpr hU
      let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
      have hne : ∀ j : Fin 2, (subdivideFan F₀ U.cut).coneRays cU j ≠ Sum.inl r0 := by
        intro j heq
        change subConeRays F₀ U.cut cU j = Sum.inl r0 at heq
        rw [subConeRays_uncut F₀ U.cut cU hUf j] at heq
        rcases hmatch with hcf | hUt | hnot
        · have hrj := hr j
          change subConeRays F₀ cut' ⟨(σ, k), hk⟩ j ≠ Sum.inl r0 at hrj
          rw [subConeRays_uncut F₀ cut' ⟨(σ, k), hk⟩ hcf j] at hrj
          exact hrj (congrArg Sum.inl (Sum.inl.inj heq))
        · simp [hUt] at hUf
        · exact hnot j (congrArg Sum.inl (Sum.inl.inj heq))
      have hst := U.poly.vertex_strict cU (Sum.inl r0) hne
      simpa [liftVert, hU, cU, subdivideFan, subRay, liftH, hOrig] using hst
  · have hU' : U.cut σ' = true := hmatch
    by_cases hU : U.cut σ = true
    · have hcut' : cut' σ = true := hle σ hU
      let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, k), fun hf => by simp [hU] at hf⟩
      have hne : ∀ j : Fin 2, (subdivideFan F₀ U.cut).coneRays cU j ≠ Sum.inr ⟨σ', hU'⟩ := by
        intro j heq
        have hrj := hr j
        by_cases hjk : j = k
        · change subConeRays F₀ U.cut cU j = Sum.inr ⟨σ', hU'⟩ at heq
          rw [subConeRays_cut_eq F₀ U.cut cU hU hjk] at heq
          exact Sum.inl_ne_inr heq
        · change subConeRays F₀ U.cut cU j = Sum.inr ⟨σ', hU'⟩ at heq
          change subConeRays F₀ cut' ⟨(σ, k), hk⟩ j ≠ Sum.inr ⟨σ', hσ'⟩ at hrj
          rw [subConeRays_cut_ne F₀ U.cut cU hU hjk] at heq
          rw [subConeRays_cut_ne F₀ cut' ⟨(σ, k), hk⟩ hcut' hjk] at hrj
          have hσ_eq : σ = σ' := congrArg Subtype.val (Sum.inr.inj heq)
          exact hrj (congrArg Sum.inr (Subtype.ext hσ_eq))
      have hst := U.poly.vertex_strict cU (Sum.inr ⟨σ', hU'⟩) hne
      simpa [liftVert, hU, cU, subdivideFan, subRay, liftH, hU', hCut] using hst
    · have hUf : U.cut σ = false := Bool.eq_false_iff.mpr hU
      let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
      have hne : ∀ j : Fin 2, (subdivideFan F₀ U.cut).coneRays cU j ≠ Sum.inr ⟨σ', hU'⟩ := by
        intro j heq
        change subConeRays F₀ U.cut cU j = Sum.inr ⟨σ', hU'⟩ at heq
        rw [subConeRays_uncut F₀ U.cut cU hUf j] at heq
        exact Sum.inl_ne_inr heq
      have hst := U.poly.vertex_strict cU (Sum.inr ⟨σ', hU'⟩) hne
      simpa [liftVert, hU, cU, subdivideFan, subRay, liftH, hU', hCut] using hst

/-- Common refinement indicator for `U` and `V`. -/
def commonCut (U V : OptionalInsertPolygon F₀) : F₀.ConeIdx → Bool :=
  fun σ => U.cut σ || V.cut σ

/-- Common refinement fan `Σ_UV` of `U` and `V`. -/
abbrev commonFan (U V : OptionalInsertPolygon F₀) : SmoothFanD 2 :=
  subdivideFan F₀ (commonCut U V)

lemma cut_le_commonCut_left (U V : OptionalInsertPolygon F₀) :
    ∀ σ, U.cut σ = true → commonCut U V σ = true := by
  intro σ h; simp [commonCut, h]

lemma cut_le_commonCut_right (U V : OptionalInsertPolygon F₀) :
    ∀ σ, V.cut σ = true → commonCut U V σ = true := by
  intro σ h; simp [commonCut, h]

/-- The Minkowski sum `U + V` realized as a `SmoothPolytopeD (commonFan U V)`. -/
def sumPolytope (U V : OptionalInsertPolygon F₀) : SmoothPolytopeD (commonFan U V) where
  h r := U.liftH (commonCut U V) (cut_le_commonCut_left U V) r +
         V.liftH (commonCut U V) (cut_le_commonCut_right U V) r
  vertex τ := U.liftVert (commonCut U V) (cut_le_commonCut_left U V) τ +
              V.liftVert (commonCut U V) (cut_le_commonCut_right U V) τ
  vertex_le τ r := by
    rw [intPairing_add_right]
    exact add_le_add
      (U.liftH_le_of_inP _ _ (U.liftVert_mem _ _ τ) r)
      (V.liftH_le_of_inP _ _ (V.liftVert_mem _ _ τ) r)
  vertex_tight τ j := by
    rw [intPairing_add_right, U.liftH_tight, V.liftH_tight]
  vertex_strict τ r hr := by
    rw [intPairing_add_right]
    have hleU := U.liftH_le_of_inP (commonCut U V) (cut_le_commonCut_left U V)
      (U.liftVert_mem (commonCut U V) (cut_le_commonCut_left U V) τ) r
    have hleV := V.liftH_le_of_inP (commonCut U V) (cut_le_commonCut_right U V)
      (V.liftVert_mem (commonCut U V) (cut_le_commonCut_right U V) τ) r
    rcases r with r0 | ⟨σ', hσ'⟩
    · by_cases hcf : commonCut U V τ.1.1 = false
      · exact add_lt_add_of_lt_of_le
          (U.liftH_strict_of_cut_match _ _ τ (Sum.inl r0) hr (Or.inl hcf)) hleV
      · have hct : commonCut U V τ.1.1 = true := Bool.eq_true_of_not_eq_false hcf
        simp only [commonCut, Bool.or_eq_true] at hct
        rcases hct with hU | hV
        · exact add_lt_add_of_lt_of_le
            (U.liftH_strict_of_cut_match _ _ τ (Sum.inl r0) hr (Or.inr (Or.inl hU))) hleV
        · exact add_lt_add_of_le_of_lt hleU
            (V.liftH_strict_of_cut_match _ _ τ (Sum.inl r0) hr (Or.inr (Or.inl hV)))
    · have hct : U.cut σ' = true ∨ V.cut σ' = true := by
        simpa [commonCut, Bool.or_eq_true] using hσ'
      rcases hct with hU | hV
      · exact add_lt_add_of_lt_of_le
          (U.liftH_strict_of_cut_match _ _ τ (Sum.inr ⟨σ', hσ'⟩) hr hU) hleV
      · exact add_lt_add_of_le_of_lt hleU
          (V.liftH_strict_of_cut_match _ _ τ (Sum.inr ⟨σ', hσ'⟩) hr hV)

lemma sumPolytope_toSet (U V : OptionalInsertPolygon F₀) :
    (sumPolytope U V).toSet = U.toSet + V.toSet := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [(sumPolytope U V).toSet_eq_convexHull_vertices] at hx
    have hsub : convexHull ℝ (Set.range (fun τ : (commonFan U V).ConeIdx =>
        toReal ((sumPolytope U V).vertex τ))) ⊆ U.toSet + V.toSet := by
      refine convexHull_min ?_ (U.poly.convex_toSet.add V.poly.convex_toSet)
      rintro _ ⟨τ, rfl⟩
      refine ⟨toReal (U.liftVert (commonCut U V) (cut_le_commonCut_left U V) τ),
        inP_iff.mp (U.liftVert_mem _ _ τ),
        toReal (V.liftVert (commonCut U V) (cut_le_commonCut_right U V) τ),
        inP_iff.mp (V.liftVert_mem _ _ τ), ?_⟩
      simp [sumPolytope, toReal_add]
    exact hsub hx
  · rintro _ ⟨x, hx, y, hy, rfl⟩ r
    rw [pairing_add_right]
    simp only [sumPolytope, Int.cast_add]
    exact add_le_add
      (U.liftH_le_of_mem_toSet _ _ hx r)
      (V.liftH_le_of_mem_toSet _ _ hy r)

/-- Lattice decomposition predicate for two optional-insertion polygons. -/
def SplitOpt (U V : OptionalInsertPolygon F₀) (z : Fin 2 → ℤ) : Prop :=
  ∃ p q : Fin 2 → ℤ, toReal p ∈ U.toSet ∧ toReal q ∈ V.toSet ∧ p + q = z

lemma SplitOpt.flip {U V : OptionalInsertPolygon F₀} {z : Fin 2 → ℤ} (h : SplitOpt U V z) :
    SplitOpt V U z := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  exact ⟨q, p, hq, hp, add_comm _ _⟩

end OptionalInsertPolygon

/-! ### 3. Part 1 (`|F₀| = 3`): Total Unimodularity of `{a, b, a + b}` -/

section ThreeRays

/-- **Elementary TU integer-point lemma for `{a, b, a + b}` interval systems:**
    Every nonempty real interval intersection `{L₁ ≤ a ≤ U₁, L₂ ≤ b ≤ U₂, L₃ ≤ a + b ≤ U₃}`
    with integer bounds contains an explicit integer point
    `a = max L₁ (L₃ - U₂)`, `b = max L₂ (L₃ - a)`. -/
theorem tu_interval_int_point {L₁ U₁ L₂ U₂ L₃ U₃ : ℤ}
    (hreal : ∃ a b : ℝ,
      (L₁ : ℝ) ≤ a ∧ a ≤ (U₁ : ℝ) ∧
      (L₂ : ℝ) ≤ b ∧ b ≤ (U₂ : ℝ) ∧
      (L₃ : ℝ) ≤ a + b ∧ a + b ≤ (U₃ : ℝ)) :
    ∃ a b : ℤ,
      L₁ ≤ a ∧ a ≤ U₁ ∧
      L₂ ≤ b ∧ b ≤ U₂ ∧
      L₃ ≤ a + b ∧ a + b ≤ U₃ := by
  obtain ⟨ar, br, hL1, hU1, hL2, hU2, hL3, hU3⟩ := hreal
  have h1 : L₁ ≤ U₁ := by exact_mod_cast hL1.trans hU1
  have h2 : L₂ ≤ U₂ := by exact_mod_cast hL2.trans hU2
  have h3 : L₃ ≤ U₃ := by exact_mod_cast hL3.trans hU3
  have h4 : L₃ ≤ U₁ + U₂ := by exact_mod_cast (by linarith : (L₃ : ℝ) ≤ (U₁ : ℝ) + (U₂ : ℝ))
  have h5 : L₁ + L₂ ≤ U₃ := by exact_mod_cast (by linarith : (L₁ : ℝ) + (L₂ : ℝ) ≤ (U₃ : ℝ))
  refine ⟨max L₁ (L₃ - U₂), max L₂ (L₃ - max L₁ (L₃ - U₂)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- When `|F₀.RayIdx| = 3`, picking any cone `σ₀` with rays `n₁, n₂`, every ray of ANY
    stellar subdivision `subdivideFan F₀ cut` lies in `{±n₁, ±n₂, ±(n₁ + n₂)}`. -/
lemma three_rays_ray_classify {F₀ : SmoothFanD 2} (hcard : Fintype.card F₀.RayIdx = 3)
    (σ₀ : F₀.ConeIdx) (cut : F₀.ConeIdx → Bool) (r : (subdivideFan F₀ cut).RayIdx) :
    let n₁ := F₀.ray (F₀.coneRays σ₀ 0)
    let n₂ := F₀.ray (F₀.coneRays σ₀ 1)
    let v := (subdivideFan F₀ cut).ray r
    v = n₁ ∨ v = -n₁ ∨ v = n₂ ∨ v = -n₂ ∨ v = n₁ + n₂ ∨ v = -(n₁ + n₂) := by
  intro n₁ n₂ v
  let r0 := F₀.coneRays σ₀ 0
  let r1 := F₀.coneRays σ₀ 1
  have h01 : r0 ≠ r1 := fun h => by have := F₀.coneRays_injective σ₀ h; contradiction
  obtain ⟨opp0, hopp0_ne, hopp0_pair⟩ := F₀.adj_opp_pairing σ₀ 0
  obtain ⟨opp1, hopp1_ne, hopp1_pair⟩ := F₀.adj_opp_pairing σ₀ 1
  let r2 := F₀.coneRays (F₀.adj σ₀ 0) opp0
  have h02 : r0 ≠ r2 := hopp0_ne 0
  have h12 : r1 ≠ r2 := hopp0_ne 1
  have hall : ∀ i : F₀.RayIdx, i = r0 ∨ i = r1 ∨ i = r2 := by
    let S : Finset F₀.RayIdx := {r0, r1, r2}
    have hScard : S.card = 3 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    have hSuniv : S = Finset.univ :=
      Finset.eq_univ_of_card S (by rw [hScard, hcard])
    intro i
    have hi : i ∈ S := hSuniv ▸ Finset.mem_univ i
    simpa [S] using hi
  have hr2_eq1 : F₀.coneRays (F₀.adj σ₀ 1) opp1 = r2 := by
    rcases hall (F₀.coneRays (F₀.adj σ₀ 1) opp1) with h | h | h
    · exact absurd h.symm (hopp1_ne 0)
    · exact absurd h.symm (hopp1_ne 1)
    · exact h
  have hr2_vec : F₀.ray r2 = -(n₁ + n₂) := by
    have hsum0 : F₀.ray r2 + n₁ + n₂ = 0 := by
      apply eq_zero_of_intPairing_edgeStep σ₀
      intro j
      rw [intPairing_add_left, intPairing_add_left]
      fin_cases j
      · change intPairing (F₀.ray r2) (F₀.edgeStep σ₀ 0) +
          intPairing n₁ (F₀.edgeStep σ₀ 0) + intPairing n₂ (F₀.edgeStep σ₀ 0) = 0
        have hp0 : intPairing (F₀.ray r2) (F₀.edgeStep σ₀ 0) = 1 := hopp0_pair
        have hn1 : intPairing n₁ (F₀.edgeStep σ₀ 0) = -1 := by
          simpa [n₁, r0] using F₀.intPairing_coneRay_edgeStep σ₀ 0 0
        have hn2 : intPairing n₂ (F₀.edgeStep σ₀ 0) = 0 := by
          simpa [n₂, r1] using F₀.intPairing_coneRay_edgeStep σ₀ 1 0
        omega
      · change intPairing (F₀.ray r2) (F₀.edgeStep σ₀ 1) +
          intPairing n₁ (F₀.edgeStep σ₀ 1) + intPairing n₂ (F₀.edgeStep σ₀ 1) = 0
        have hp1 : intPairing (F₀.ray r2) (F₀.edgeStep σ₀ 1) = 1 := by
          rw [← hr2_eq1]; exact hopp1_pair
        have hn1 : intPairing n₁ (F₀.edgeStep σ₀ 1) = 0 := by
          simpa [n₁, r0] using F₀.intPairing_coneRay_edgeStep σ₀ 0 1
        have hn2 : intPairing n₂ (F₀.edgeStep σ₀ 1) = -1 := by
          simpa [n₂, r1] using F₀.intPairing_coneRay_edgeStep σ₀ 1 1
        omega
    ext k
    have hk := congrFun hsum0 k
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hk ⊢
    omega
  rcases r with i | ⟨σ, _⟩
  · dsimp only [v, subdivideFan, subRay]
    rcases hall i with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr2_vec))))
  · dsimp only [v, subdivideFan, subRay]
    have hne : F₀.coneRays σ 0 ≠ F₀.coneRays σ 1 :=
      fun h => by have := F₀.coneRays_injective σ h; contradiction
    rcases hall (F₀.coneRays σ 0) with ha | ha | ha <;>
    rcases hall (F₀.coneRays σ 1) with hb | hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [ha, hb, hr2_vec]
      refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      ext k; simp [n₁, n₂]; ring
    · rw [ha, hb]; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      ext k; simp [n₁, n₂]; ring
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb, hr2_vec]
      refine Or.inr (Or.inl ?_)
      ext k; simp [n₁, n₂]; ring
    · rw [ha, hb, hr2_vec]
      refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      ext k; simp [n₁, n₂]; ring
    · rw [ha, hb, hr2_vec]
      refine Or.inr (Or.inl ?_)
      ext k; simp [n₁, n₂]; ring
    · exact absurd (ha.trans hb.symm) hne

/-- Helper: minimum of `f : ι → ℤ` with fallback `init` over a `Fintype`. -/
private def minWithInit {ι : Type*} [Fintype ι] (init : ℤ) (f : ι → ℤ) : ℤ :=
  (Finset.univ : Finset (Option ι)).inf' ⟨none, Finset.mem_univ none⟩
    (fun o => match o with | none => init | some i => f i)

private lemma minWithInit_le_init {ι : Type*} [Fintype ι] (init : ℤ) (f : ι → ℤ) :
    minWithInit init f ≤ init :=
  Finset.inf'_le (fun o => match o with | none => init | some i => f i) (Finset.mem_univ none)

private lemma minWithInit_le {ι : Type*} [Fintype ι] (init : ℤ) (f : ι → ℤ) (i : ι) :
    minWithInit init f ≤ f i :=
  Finset.inf'_le (fun o => match o with | none => init | some i => f i) (Finset.mem_univ (some i))

private lemma le_minWithInit_real {ι : Type*} [Fintype ι] {init : ℤ} {f : ι → ℤ} {x : ℝ}
    (h0 : x ≤ (init : ℝ)) (hf : ∀ i : ι, x ≤ (f i : ℝ)) :
    x ≤ (minWithInit init f : ℝ) := by
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Option ι))) ⟨none, Finset.mem_univ none⟩
    (fun o => match o with | none => init | some i => f i)
  change x ≤ ((Finset.univ.inf' ⟨none, Finset.mem_univ none⟩
    (fun o => match o with | none => init | some i => f i) : ℤ) : ℝ)
  rw [ho]
  cases o with
  | none => exact h0
  | some i => exact hf i

/-- Helper: maximum of `f : ι → ℤ` with fallback `init` over a `Fintype`. -/
private def maxWithInit {ι : Type*} [Fintype ι] (init : ℤ) (f : ι → ℤ) : ℤ :=
  (Finset.univ : Finset (Option ι)).sup' ⟨none, Finset.mem_univ none⟩
    (fun o => match o with | none => init | some i => f i)

private lemma le_maxWithInit_init {ι : Type*} [Fintype ι] (init : ℤ) (f : ι → ℤ) :
    init ≤ maxWithInit init f :=
  Finset.le_sup' (fun o => match o with | none => init | some i => f i) (Finset.mem_univ none)

private lemma le_maxWithInit {ι : Type*} [Fintype ι] (init : ℤ) (f : ι → ℤ) (i : ι) :
    f i ≤ maxWithInit init f :=
  Finset.le_sup' (fun o => match o with | none => init | some i => f i) (Finset.mem_univ (some i))

private lemma maxWithInit_le_real {ι : Type*} [Fintype ι] {init : ℤ} {f : ι → ℤ} {x : ℝ}
    (h0 : (init : ℝ) ≤ x) (hf : ∀ i : ι, (f i : ℝ) ≤ x) :
    (maxWithInit init f : ℝ) ≤ x := by
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Option ι))) ⟨none, Finset.mem_univ none⟩
    (fun o => match o with | none => init | some i => f i)
  change ((Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
    (fun o => match o with | none => init | some i => f i) : ℤ) : ℝ) ≤ x
  rw [ho]
  cases o with
  | none => exact h0
  | some i => exact hf i

/-- **Part 1 of Lemma `planar` (`|F₀| = 3`):**
    Every integer point in `U + V` decomposes integrally via the TU interval lemma. -/
theorem planar_three_rays {F₀ : SmoothFanD 2} (hcard : Fintype.card F₀.RayIdx = 3)
    (U V : OptionalInsertPolygon F₀) (z : Fin 2 → ℤ)
    (hz : toReal z ∈ U.toSet + V.toSet) :
    OptionalInsertPolygon.SplitOpt U V z := by
  obtain ⟨xr, hxrU, yr, hyrV, hxy⟩ := hz
  have hyr_eq : yr = toReal z - xr := eq_sub_of_add_eq' hxy
  rw [hyr_eq] at hyrV
  obtain ⟨σ₀⟩ := F₀.coneNonempty
  let r0 := F₀.coneRays σ₀ 0
  let r1 := F₀.coneRays σ₀ 1
  let n₁ := F₀.ray r0
  let n₂ := F₀.ray r1
  let ar : ℝ := pairing (toReal n₁) xr
  let br : ℝ := pairing (toReal n₂) xr
  -- Collect all upper/lower bounds on `a = ⟨n₁, x⟩`, `b = ⟨n₂, x⟩`, `a + b = ⟨n₁ + n₂, x⟩`
  -- from the rays of `U` and `V` (evaluated on `z - x`).
  let FU := subdivideFan F₀ U.cut
  let FV := subdivideFan F₀ V.cut
  let idx := FU.RayIdx ⊕ FV.RayIdx
  -- Guaranteed initial bounds from `r0, r1` and the 3rd ray `r2` of `F₀`:
  obtain ⟨opp0, hopp0_ne, hopp0_pair⟩ := F₀.adj_opp_pairing σ₀ 0
  let r2 := F₀.coneRays (F₀.adj σ₀ 0) opp0
  have hr2_vec : F₀.ray r2 = -(n₁ + n₂) := by
    have hcls := three_rays_ray_classify hcard σ₀ U.cut (Sum.inl r2)
    change F₀.ray r2 = n₁ ∨ F₀.ray r2 = -n₁ ∨ F₀.ray r2 = n₂ ∨ F₀.ray r2 = -n₂ ∨
      F₀.ray r2 = n₁ + n₂ ∨ F₀.ray r2 = -(n₁ + n₂) at hcls
    have hp0 : intPairing (F₀.ray r2) (F₀.edgeStep σ₀ 0) = 1 := hopp0_pair
    -- Check `r2` is also the opposite ray of `adj σ₀ 1`:
    obtain ⟨opp1, hopp1_ne, hopp1_pair⟩ := F₀.adj_opp_pairing σ₀ 1
    have h01 : r0 ≠ r1 := fun h => by have := F₀.coneRays_injective σ₀ h; contradiction
    have h02 : r0 ≠ r2 := hopp0_ne 0
    have h12 : r1 ≠ r2 := hopp0_ne 1
    have hall : ∀ i : F₀.RayIdx, i = r0 ∨ i = r1 ∨ i = r2 := by
      let S : Finset F₀.RayIdx := {r0, r1, r2}
      have hScard : S.card = 3 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [h01, h02]
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hScard, hcard])
      intro i
      have hi : i ∈ S := hSuniv ▸ Finset.mem_univ i
      simpa [S] using hi
    have hr2_eq1 : F₀.coneRays (F₀.adj σ₀ 1) opp1 = r2 := by
      rcases hall (F₀.coneRays (F₀.adj σ₀ 1) opp1) with h | h | h
      · exact absurd h.symm (hopp1_ne 0)
      · exact absurd h.symm (hopp1_ne 1)
      · exact h
    have hp1 : intPairing (F₀.ray r2) (F₀.edgeStep σ₀ 1) = 1 := by
      rw [← hr2_eq1]; exact hopp1_pair
    have h10 : intPairing n₁ (F₀.edgeStep σ₀ 0) = -1 := F₀.intPairing_coneRay_edgeStep σ₀ 0 0
    have h11 : intPairing n₁ (F₀.edgeStep σ₀ 1) = 0 := F₀.intPairing_coneRay_edgeStep σ₀ 0 1
    have h20 : intPairing n₂ (F₀.edgeStep σ₀ 0) = 0 := F₀.intPairing_coneRay_edgeStep σ₀ 1 0
    have h21 : intPairing n₂ (F₀.edgeStep σ₀ 1) = -1 := F₀.intPairing_coneRay_edgeStep σ₀ 1 1
    rcases hcls with h | h | h | h | h | h
    · rw [h] at hp0; omega
    · rw [h, intPairing_neg_left] at hp1; omega
    · rw [h] at hp0; omega
    · rw [h, intPairing_neg_left] at hp0; omega
    · rw [h, intPairing_add_left] at hp0; omega
    · exact h
  -- Upper bound function for direction `d`:
  -- From `U`-ray `u = d`: `⟨d, x⟩ ≤ U.poly.h r`.
  -- From `V`-ray `u = -d`: `⟨-d, z - x⟩ ≤ V.poly.h r` ↔ `⟨d, x⟩ ≤ ⟨d, z⟩ + V.poly.h r`.
  let upBound (d : Fin 2 → ℤ) (init : ℤ) : ℤ :=
    minWithInit init (fun s : idx => match s with
      | Sum.inl r => if FU.ray r = d then U.poly.h r else init
      | Sum.inr r => if FV.ray r = -d then intPairing d z + V.poly.h r else init)
  -- Lower bound function for direction `d`:
  -- From `U`-ray `u = -d`: `⟨-d, x⟩ ≤ U.poly.h r` ↔ `-U.poly.h r ≤ ⟨d, x⟩`.
  -- From `V`-ray `u = d`: `⟨d, z - x⟩ ≤ V.poly.h r` ↔ `⟨d, z⟩ - V.poly.h r ≤ ⟨d, x⟩`.
  let loBound (d : Fin 2 → ℤ) (init : ℤ) : ℤ :=
    maxWithInit init (fun s : idx => match s with
      | Sum.inl r => if FU.ray r = -d then -U.poly.h r else init
      | Sum.inr r => if FV.ray r = d then intPairing d z - V.poly.h r else init)
  let U₁ : ℤ := upBound n₁ (U.hOrig r0)
  let L₁ : ℤ := loBound n₁ (intPairing n₁ z - V.hOrig r0)
  let U₂ : ℤ := upBound n₂ (U.hOrig r1)
  let L₂ : ℤ := loBound n₂ (intPairing n₂ z - V.hOrig r1)
  let U₃ : ℤ := upBound (n₁ + n₂) (intPairing (n₁ + n₂) z + V.hOrig r2)
  let L₃ : ℤ := loBound (n₁ + n₂) (-U.hOrig r2)
  have hup_real : ∀ (d : Fin 2 → ℤ) (init : ℤ),
      pairing (toReal d) xr ≤ (init : ℝ) → pairing (toReal d) xr ≤ (upBound d init : ℝ) := by
    intro d init hinit
    apply le_minWithInit_real hinit
    rintro (r | r)
    · dsimp only
      split_ifs with hr
      · rw [← hr]; exact hxrU r
      · exact hinit
    · dsimp only
      split_ifs with hr
      · have hv := hyrV r
        rw [hr, toReal_neg, pairing_neg_left, pairing_sub_right, pairing_toReal] at hv
        push_cast; linarith
      · exact hinit
  have hlo_real : ∀ (d : Fin 2 → ℤ) (init : ℤ),
      (init : ℝ) ≤ pairing (toReal d) xr → (loBound d init : ℝ) ≤ pairing (toReal d) xr := by
    intro d init hinit
    apply maxWithInit_le_real hinit
    rintro (r | r)
    · dsimp only
      split_ifs with hr
      · have hu := hxrU r
        rw [hr, toReal_neg, pairing_neg_left] at hu
        push_cast; linarith
      · exact hinit
    · dsimp only
      split_ifs with hr
      · have hv := hyrV r
        rw [hr, pairing_sub_right, pairing_toReal] at hv
        push_cast; linarith
      · exact hinit
  have hreal : ∃ a b : ℝ,
      (L₁ : ℝ) ≤ a ∧ a ≤ (U₁ : ℝ) ∧
      (L₂ : ℝ) ≤ b ∧ b ≤ (U₂ : ℝ) ∧
      (L₃ : ℝ) ≤ a + b ∧ a + b ≤ (U₃ : ℝ) := by
    refine ⟨ar, br, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply hlo_real
      have hv := hyrV (Sum.inl r0)
      change pairing (toReal n₁) (toReal z - xr) ≤ (V.hOrig r0 : ℝ) at hv
      rw [pairing_sub_right, pairing_toReal] at hv
      push_cast; linarith
    · exact hup_real _ _ (hxrU (Sum.inl r0))
    · apply hlo_real
      have hv := hyrV (Sum.inl r1)
      change pairing (toReal n₂) (toReal z - xr) ≤ (V.hOrig r1 : ℝ) at hv
      rw [pairing_sub_right, pairing_toReal] at hv
      push_cast; linarith
    · exact hup_real _ _ (hxrU (Sum.inl r1))
    · have hab : ar + br = pairing (toReal (n₁ + n₂)) xr := by
        rw [toReal_add, pairing_add_left]
      rw [hab]
      apply hlo_real
      have hu := hxrU (Sum.inl r2)
      change pairing (toReal (F₀.ray r2)) xr ≤ (U.hOrig r2 : ℝ) at hu
      rw [hr2_vec, toReal_neg, pairing_neg_left] at hu
      push_cast; linarith
    · have hab : ar + br = pairing (toReal (n₁ + n₂)) xr := by
        rw [toReal_add, pairing_add_left]
      rw [hab]
      apply hup_real
      have hv := hyrV (Sum.inl r2)
      change pairing (toReal (F₀.ray r2)) (toReal z - xr) ≤ (V.hOrig r2 : ℝ) at hv
      rw [hr2_vec, toReal_neg, pairing_neg_left, pairing_sub_right, pairing_toReal] at hv
      push_cast; linarith
  obtain ⟨a, b, hL1, hU1, hL2, hU2, hL3, hU3⟩ := tu_interval_int_point hreal
  let p : Fin 2 → ℤ := (-a) • F₀.edgeStep σ₀ 0 + (-b) • F₀.edgeStep σ₀ 1
  have hp1 : intPairing n₁ p = a := by
    simp only [p, intPairing_add_right, intPairing_smul_right, n₁, r0,
      F₀.intPairing_coneRay_edgeStep]
    norm_num
  have hp2 : intPairing n₂ p = b := by
    simp only [p, intPairing_add_right, intPairing_smul_right, n₂, r1,
      F₀.intPairing_coneRay_edgeStep]
    norm_num
  have hp3 : intPairing (n₁ + n₂) p = a + b := by
    rw [intPairing_add_left, hp1, hp2]
  have hpU : InP U.poly p := by
    intro r
    change 0 ≤ U.poly.h r - intPairing (FU.ray r) p
    have hcls := three_rays_ray_classify hcard σ₀ U.cut r
    change FU.ray r = n₁ ∨ FU.ray r = -n₁ ∨ FU.ray r = n₂ ∨ FU.ray r = -n₂ ∨
      FU.ray r = n₁ + n₂ ∨ FU.ray r = -(n₁ + n₂) at hcls
    rcases hcls with hr | hr | hr | hr | hr | hr
    · have hle := minWithInit_le (U.hOrig r0) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = n₁ then U.poly.h r' else U.hOrig r0
        | Sum.inr r' => if FV.ray r' = -n₁ then intPairing n₁ z + V.poly.h r' else U.hOrig r0)
        (Sum.inl r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, hp1]; change U₁ ≤ U.poly.h r at hle; omega
    · have hle := le_maxWithInit (intPairing n₁ z - V.hOrig r0) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = -n₁ then -U.poly.h r' else intPairing n₁ z - V.hOrig r0
        | Sum.inr r' => if FV.ray r' = n₁ then intPairing n₁ z - V.poly.h r' else intPairing n₁ z - V.hOrig r0)
        (Sum.inl r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_neg_left, hp1]; change -U.poly.h r ≤ L₁ at hle; omega
    · have hle := minWithInit_le (U.hOrig r1) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = n₂ then U.poly.h r' else U.hOrig r1
        | Sum.inr r' => if FV.ray r' = -n₂ then intPairing n₂ z + V.poly.h r' else U.hOrig r1)
        (Sum.inl r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, hp2]; change U₂ ≤ U.poly.h r at hle; omega
    · have hle := le_maxWithInit (intPairing n₂ z - V.hOrig r1) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = -n₂ then -U.poly.h r' else intPairing n₂ z - V.hOrig r1
        | Sum.inr r' => if FV.ray r' = n₂ then intPairing n₂ z - V.poly.h r' else intPairing n₂ z - V.hOrig r1)
        (Sum.inl r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_neg_left, hp2]; change -U.poly.h r ≤ L₂ at hle; omega
    · have hle := minWithInit_le (intPairing (n₁ + n₂) z + V.hOrig r2) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = n₁ + n₂ then U.poly.h r' else intPairing (n₁ + n₂) z + V.hOrig r2
        | Sum.inr r' => if FV.ray r' = -(n₁ + n₂) then intPairing (n₁ + n₂) z + V.poly.h r' else intPairing (n₁ + n₂) z + V.hOrig r2)
        (Sum.inl r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, hp3]; change U₃ ≤ U.poly.h r at hle; omega
    · have hle := le_maxWithInit (-U.hOrig r2) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = -(n₁ + n₂) then -U.poly.h r' else -U.hOrig r2
        | Sum.inr r' => if FV.ray r' = n₁ + n₂ then intPairing (n₁ + n₂) z - V.poly.h r' else -U.hOrig r2)
        (Sum.inl r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_neg_left, hp3]; change -U.poly.h r ≤ L₃ at hle; omega
  have hqV : InP V.poly (z - p) := by
    intro r
    change 0 ≤ V.poly.h r - intPairing (FV.ray r) (z - p)
    have hcls := three_rays_ray_classify hcard σ₀ V.cut r
    change FV.ray r = n₁ ∨ FV.ray r = -n₁ ∨ FV.ray r = n₂ ∨ FV.ray r = -n₂ ∨
      FV.ray r = n₁ + n₂ ∨ FV.ray r = -(n₁ + n₂) at hcls
    rcases hcls with hr | hr | hr | hr | hr | hr
    · have hle := le_maxWithInit (intPairing n₁ z - V.hOrig r0) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = -n₁ then -U.poly.h r' else intPairing n₁ z - V.hOrig r0
        | Sum.inr r' => if FV.ray r' = n₁ then intPairing n₁ z - V.poly.h r' else intPairing n₁ z - V.hOrig r0)
        (Sum.inr r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_sub_right, hp1]; change intPairing n₁ z - V.poly.h r ≤ L₁ at hle; omega
    · have hle := minWithInit_le (U.hOrig r0) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = n₁ then U.poly.h r' else U.hOrig r0
        | Sum.inr r' => if FV.ray r' = -n₁ then intPairing n₁ z + V.poly.h r' else U.hOrig r0)
        (Sum.inr r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_neg_left, intPairing_sub_right, hp1]
      change U₁ ≤ intPairing n₁ z + V.poly.h r at hle; omega
    · have hle := le_maxWithInit (intPairing n₂ z - V.hOrig r1) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = -n₂ then -U.poly.h r' else intPairing n₂ z - V.hOrig r1
        | Sum.inr r' => if FV.ray r' = n₂ then intPairing n₂ z - V.poly.h r' else intPairing n₂ z - V.hOrig r1)
        (Sum.inr r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_sub_right, hp2]; change intPairing n₂ z - V.poly.h r ≤ L₂ at hle; omega
    · have hle := minWithInit_le (U.hOrig r1) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = n₂ then U.poly.h r' else U.hOrig r1
        | Sum.inr r' => if FV.ray r' = -n₂ then intPairing n₂ z + V.poly.h r' else U.hOrig r1)
        (Sum.inr r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_neg_left, intPairing_sub_right, hp2]
      change U₂ ≤ intPairing n₂ z + V.poly.h r at hle; omega
    · have hle := le_maxWithInit (-U.hOrig r2) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = -(n₁ + n₂) then -U.poly.h r' else -U.hOrig r2
        | Sum.inr r' => if FV.ray r' = n₁ + n₂ then intPairing (n₁ + n₂) z - V.poly.h r' else -U.hOrig r2)
        (Sum.inr r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_sub_right, hp3]
      change intPairing (n₁ + n₂) z - V.poly.h r ≤ L₃ at hle; omega
    · have hle := minWithInit_le (intPairing (n₁ + n₂) z + V.hOrig r2) (fun s : idx => match s with
        | Sum.inl r' => if FU.ray r' = n₁ + n₂ then U.poly.h r' else intPairing (n₁ + n₂) z + V.hOrig r2
        | Sum.inr r' => if FV.ray r' = -(n₁ + n₂) then intPairing (n₁ + n₂) z + V.poly.h r' else intPairing (n₁ + n₂) z + V.hOrig r2)
        (Sum.inr r)
      simp only [hr, ↓reduceIte] at hle
      rw [hr, intPairing_neg_left, intPairing_sub_right, hp3]
      change U₃ ≤ intPairing (n₁ + n₂) z + V.poly.h r at hle; omega
  exact ⟨p, z - p, inP_iff.mp hpU, inP_iff.mp hqV, by abel⟩

end ThreeRays

/-! ### 4. Part 2 (`|F₀| ≥ 4`): Boundary Splitting, Unit Squares, One-Sided Cut Squares, and Local Criterion -/

section FourOrMoreRays

open OptionalInsertPolygon

/-- **Boundary splitting on exposed edges of `U + V`:**
    If `z ∈ (U + V) ∩ ℤ²` lies on the exposed edge of some ray `r` of `commonFan U V`,
    then `z` splits integrally in `U + V` by interval addition. -/
lemma boundary_split {F₀ : SmoothFanD 2} (U V : OptionalInsertPolygon F₀) (z : Fin 2 → ℤ)
    (hz : InP (sumPolytope U V) z) (r : (commonFan U V).RayIdx)
    (hr : D (sumPolytope U V) r z = 0) :
    SplitOpt U V z := by
  let F := commonFan U V
  let M := sumPolytope U V
  obtain ⟨τ, j, rfl⟩ := F.ray_in_cone r
  let k : Fin 2 := other2 j
  have hjk : j ≠ k := (other2_ne j).symm
  obtain ⟨opp, m, _, hm, _, hw_pair, _⟩ := adj_cone_data2D F τ hjk.symm
  let w := F.coneRays (F.adj τ k) opp
  have hw_size : D M w (M.vertex τ) = M.edgeLength τ k := by
    have ht := D_tight M (F.adj τ k) opp
    rw [M.vertex_adj_eq τ k, D_add, E_smul] at ht
    change D M w (M.vertex τ) - M.edgeLength τ k * intPairing (F.ray w) (F.edgeStep τ k) = 0 at ht
    rw [hw_pair, mul_one] at ht
    exact sub_eq_zero.mp ht
  let Y : ℤ := D M (F.coneRays τ k) z
  have hz_eq : z = M.vertex τ + Y • F.edgeStep τ k := by
    have h := F.expand_in_edgeBasis τ (z - M.vertex τ)
    have hu : (Finset.univ : Finset (Fin 2)) = {j, k} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin2_exhaust hjk x
    rw [hu, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at h
    have hj0 : -intPairing (F.ray (F.coneRays τ j)) (z - M.vertex τ) = 0 := by
      rw [intPairing_sub_right, M.vertex_tight τ j, neg_sub]; exact hr
    have hkY : -intPairing (F.ray (F.coneRays τ k)) (z - M.vertex τ) = Y := by
      rw [intPairing_sub_right, M.vertex_tight τ k, neg_sub]; rfl
    rw [hj0, zero_smul, zero_add, hkY] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  -- Express the exposed edge endpoints on `U` and `V` along `F.edgeStep τ k`:
  let p0 := U.liftVert (commonCut U V) (cut_le_commonCut_left U V) τ
  let p1 := U.liftVert (commonCut U V) (cut_le_commonCut_left U V) (F.adj τ k)
  let q0 := V.liftVert (commonCut U V) (cut_le_commonCut_right U V) τ
  let q1 := V.liftVert (commonCut U V) (cut_le_commonCut_right U V) (F.adj τ k)
  have hMvert : ∀ ρ, M.vertex ρ =
      U.liftVert (commonCut U V) (cut_le_commonCut_left U V) ρ +
      V.liftVert (commonCut U V) (cut_le_commonCut_right U V) ρ := fun _ => rfl
  let ℓU : ℤ := U.liftH (commonCut U V) (cut_le_commonCut_left U V) (F.coneRays τ k) -
    intPairing (F.ray (F.coneRays τ k)) p1
  let ℓV : ℤ := V.liftH (commonCut U V) (cut_le_commonCut_right U V) (F.coneRays τ k) -
    intPairing (F.ray (F.coneRays τ k)) q1
  have hℓU_nonneg : 0 ≤ ℓU :=
    sub_nonneg.mpr (U.liftH_le_of_inP (commonCut U V) (cut_le_commonCut_left U V)
      (U.liftVert_mem (commonCut U V) (cut_le_commonCut_left U V) (F.adj τ k)) (F.coneRays τ k))
  have hℓV_nonneg : 0 ≤ ℓV :=
    sub_nonneg.mpr (V.liftH_le_of_inP (commonCut U V) (cut_le_commonCut_right U V)
      (V.liftVert_mem (commonCut U V) (cut_le_commonCut_right U V) (F.adj τ k)) (F.coneRays τ k))
  have hp1_eq : p1 = p0 + ℓU • F.edgeStep τ k := by
    have h := F.expand_in_edgeBasis τ (p1 - p0)
    have hu : (Finset.univ : Finset (Fin 2)) = {j, k} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin2_exhaust hjk x
    rw [hu, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at h
    have hj0 : -intPairing (F.ray (F.coneRays τ j)) (p1 - p0) = 0 := by
      rw [intPairing_sub_right, U.liftH_tight _ _ τ j, ← hm, U.liftH_tight _ _ (F.adj τ k) m, hm]
      ring
    have hkU : -intPairing (F.ray (F.coneRays τ k)) (p1 - p0) = ℓU := by
      rw [intPairing_sub_right, U.liftH_tight _ _ τ k]
      dsimp [ℓU]; ring
    rw [hj0, zero_smul, zero_add, hkU] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  have hq1_eq : q1 = q0 + ℓV • F.edgeStep τ k := by
    have h := F.expand_in_edgeBasis τ (q1 - q0)
    have hu : (Finset.univ : Finset (Fin 2)) = {j, k} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin2_exhaust hjk x
    rw [hu, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at h
    have hj0 : -intPairing (F.ray (F.coneRays τ j)) (q1 - q0) = 0 := by
      rw [intPairing_sub_right, V.liftH_tight _ _ τ j, ← hm, V.liftH_tight _ _ (F.adj τ k) m, hm]
      ring
    have hkV : -intPairing (F.ray (F.coneRays τ k)) (q1 - q0) = ℓV := by
      rw [intPairing_sub_right, V.liftH_tight _ _ τ k]
      dsimp [ℓV]; ring
    rw [hj0, zero_smul, zero_add, hkV] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  have hℓ_sum : M.edgeLength τ k = ℓU + ℓV := by
    simp only [SmoothPolytopeD.edgeLength, M, sumPolytope, intPairing_add_right, ℓU, ℓV, p1, q1]
    ring
  have hY0 : 0 ≤ Y := hz (F.coneRays τ k)
  have hYle : Y ≤ ℓU + ℓV := by
    have hwz := hz w
    rw [hz_eq, D_add, E_smul, hw_size] at hwz
    change 0 ≤ M.edgeLength τ k - Y * intPairing (F.ray w) (F.edgeStep τ k) at hwz
    rw [hw_pair, mul_one, hℓ_sum] at hwz
    omega
  let y : ℤ := min Y ℓU
  have hp0_mem : InP U.poly p0 := U.liftVert_mem _ _ τ
  have hp1_mem : InP U.poly (p0 + ℓU • F.edgeStep τ k) := hp1_eq ▸ U.liftVert_mem _ _ (F.adj τ k)
  have hq0_mem : InP V.poly q0 := V.liftVert_mem _ _ τ
  have hq1_mem : InP V.poly (q0 + ℓV • F.edgeStep τ k) := hq1_eq ▸ V.liftVert_mem _ _ (F.adj τ k)
  refine ⟨p0 + y • F.edgeStep τ k, q0 + (Y - y) • F.edgeStep τ k,
    inP_iff.mp (inP_segment hp0_mem hp1_mem (le_min hY0 hℓU_nonneg) (min_le_right _ _)),
    inP_iff.mp (inP_segment hq0_mem hq1_mem (by dsimp [y]; omega) (by dsimp [y]; omega)), ?_⟩
  rw [hz_eq, hMvert τ, sub_smul]
  change p0 + y • F.edgeStep τ k + (q0 + (Y • F.edgeStep τ k - y • F.edgeStep τ k))
    = p0 + q0 + Y • F.edgeStep τ k
  abel

/-- **Unit square at every smooth corner when `|F.RayIdx| ≥ 4` (via `smallcorner_int_bound`, `k = 2`):**
    If a smooth lattice polygon `P` on `F : SmoothFanD 2` with `≥ 4` rays missed its unit
    square corner at some cone `σ`, then `P` would be the unit triangle (`|F.RayIdx| ≤ 3`). -/
theorem unit_square_of_four_rays {F : SmoothFanD 2} (hcard : 4 ≤ Fintype.card F.RayIdx)
    (P : SmoothPolytopeD F) (σ : F.ConeIdx) :
    InP P (P.vertex σ + F.edgeStep σ 0 + F.edgeStep σ 1) := by
  by_contra hnot
  -- Pull back `P.toSet` to the incident slack chart `R ⊆ ℝ²` at `σ`.
  let R : Set (Fin 2 → ℝ) := {c | chartPtR P σ c ∈ P.toSet}
  have hconvR : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    change chartPtR P σ (a • x + b • y) ∈ P.toSet
    have heq : chartPtR P σ (a • x + b • y) = a • chartPtR P σ x + b • chartPtR P σ y := by
      ext k
      simp only [chartPtR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      have h1 : toReal (P.vertex σ) k = (a + b) * toReal (P.vertex σ) k := by rw [hab, one_mul]
      linarith
    rw [heq]
    exact P.convex_toSet hx hy ha hb hab
  have hclosedR : IsClosed R := by
    have hcont : Continuous (chartPtR P σ) := by
      unfold chartPtR
      fun_prop
    exact P.isCompact_toSet.isClosed.preimage hcont
  have hchart_int : ∀ x : Fin 2 → ℤ,
      chartPtR P σ (toReal x) = toReal (chartPt P σ x) := by
    intro x
    ext k
    simp [chartPtR, chartPt, toReal, Fin.sum_univ_two]
  have hfacetsR : ∀ i : Fin 2, (fun j => if j = i then (0 : ℝ) else 1) ∈ R := by
    intro i
    change chartPtR P σ (fun j => if j = i then (0 : ℝ) else 1) ∈ P.toSet
    fin_cases i
    · convert P.first_step_mem σ 1 using 1
      ext k; simp [chartPtR, toReal, Fin.sum_univ_two]
    · convert P.first_step_mem σ 0 using 1
      ext k; simp [chartPtR, toReal, Fin.sum_univ_two]
  have hmissR : (fun _ : Fin 2 => (1 : ℝ)) ∉ R := by
    intro hmem
    change chartPtR P σ (fun _ : Fin 2 => (1 : ℝ)) ∈ P.toSet at hmem
    apply hnot
    have heq : chartPtR P σ (fun _ : Fin 2 => (1 : ℝ))
        = toReal (P.vertex σ + F.edgeStep σ 0 + F.edgeStep σ 1) := by
      ext k; simp [chartPtR, toReal, Fin.sum_univ_two]; ring
    rw [heq] at hmem
    exact inP_iff.mpr hmem
  -- Apply Lemma `smallcorner` (`k = 2`) from `Oda4D.Geometry`:
  obtain ⟨i₀, hbd⟩ := smallcorner_int_bound (k := 2) (by omega) hconvR hclosedR hfacetsR hmissR
  let j₀ : Fin 2 := other2 i₀
  have hij : i₀ ≠ j₀ := (other2_ne i₀).symm
  -- Helper: any `p ∈ P ∩ ℤ²` gives `D P (r i₀) p + (if 0 < D P (r j₀) p then 1 else 0) ≤ 1`.
  have hbd_pt : ∀ p : Fin 2 → ℤ, InP P p →
      D P (F.coneRays σ i₀) p + (if 0 < D P (F.coneRays σ j₀) p then (1 : ℤ) else 0) ≤ 1 := by
    intro p hp
    let x : Fin 2 → ℤ := fun j => D P (F.coneRays σ j) p
    have hx_nn : ∀ j, 0 ≤ x j := fun j => hp (F.coneRays σ j)
    have hxR : toReal x ∈ R := by
      change chartPtR P σ (toReal x) ∈ P.toSet
      rw [hchart_int, chartPt_coords]
      exact inP_iff.mp hp
    have hb := hbd x hx_nn hxR
    have hfilt : (Finset.univ.filter fun j : Fin 2 => j ≠ i₀ ∧ 0 < x j).card
        = if 0 < x j₀ then 1 else 0 := by
      split_ifs with hpos
      · have heq : (Finset.univ.filter fun j : Fin 2 => j ≠ i₀ ∧ 0 < x j) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, _⟩
            rcases fin2_eq_or i₀ j with rfl | rfl
            · exact absurd rfl hne
            · rfl
          · rintro rfl; exact ⟨hij.symm, hpos⟩
        rw [heq, Finset.card_singleton]
      · have heq : (Finset.univ.filter fun j : Fin 2 => j ≠ i₀ ∧ 0 < x j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hne
          rcases fin2_eq_or i₀ j with rfl | rfl
          · exact absurd rfl hne
          · exact hpos
        rw [heq, Finset.card_empty]
    rw [hfilt] at hb
    split_ifs at hb ⊢ <;> dsimp only [x] at hb ⊢ <;> omega
  -- 1. Edge length `ℓ_{i₀} = 1`.
  let τ := F.adj σ i₀
  have hℓi : P.edgeLength σ i₀ = 1 := by
    have hpos := P.edgeLength_pos σ i₀
    have h1 := hbd_pt (P.vertex τ) (InP.vert P τ)
    rw [P.vertex_adj_eq σ i₀, D_add, E_smul, D_tight] at h1
    have he0 : E F (F.coneRays σ i₀) (F.edgeStep σ i₀) = -1 := by
      simp [E, F.intPairing_coneRay_edgeStep]
    rw [he0] at h1
    split_ifs at h1 <;> omega
  -- 2. Opposite ray `w₀` at `τ = F.adj σ i₀` has `γ = 1`.
  obtain ⟨opp, m, hom, hm, hopp_ne, hp_ei, hstep⟩ := adj_cone_data2D F σ hij
  let w₀ := F.coneRays τ opp
  let γ := intPairing (F.ray w₀) (F.edgeStep σ j₀)
  have hq_mem : InP P (P.vertex τ + F.edgeStep τ m) := InP.step P τ m
  have hq_eq : P.vertex τ + F.edgeStep τ m
      = P.vertex σ + (1 - γ) • F.edgeStep σ i₀ + F.edgeStep σ j₀ := by
    rw [P.vertex_adj_eq σ i₀, hℓi, hstep]
    ext k; simp [γ, w₀]; ring
  have hγ_eq : γ = 1 := by
    have hq_in : InP P (P.vertex σ + (1 - γ) • F.edgeStep σ i₀ + F.edgeStep σ j₀) := by
      rwa [← hq_eq]
    have hnn := hq_in (F.coneRays σ i₀)
    have hbdq := hbd_pt _ hq_in
    have hii : E F (F.coneRays σ i₀) (F.edgeStep σ i₀) = -1 := by
      simp [E, F.intPairing_coneRay_edgeStep]
    have hij' : E F (F.coneRays σ i₀) (F.edgeStep σ j₀) = 0 := by
      simp [E, F.intPairing_coneRay_edgeStep, hij]
    have hji' : E F (F.coneRays σ j₀) (F.edgeStep σ i₀) = 0 := by
      simp [E, F.intPairing_coneRay_edgeStep, hij.symm]
    have hjj : E F (F.coneRays σ j₀) (F.edgeStep σ j₀) = -1 := by
      simp [E, F.intPairing_coneRay_edgeStep]
    simp only [D_add, E_smul, D_tight, hii, hij', hji', hjj] at hnn hbdq
    split_ifs at hbdq <;> omega
  -- 3. `D P w₀ (P.vertex σ) = 1`, hence `D P r_{i₀} p + D P r_{j₀} p ≤ 1` for all `p ∈ P`.
  have hw0_at : D P w₀ (P.vertex σ) = 1 := by
    have ht := D_tight P τ opp
    rw [P.vertex_adj_eq σ i₀, hℓi, D_add, E_smul] at ht
    change D P w₀ (P.vertex σ) - 1 * intPairing (F.ray w₀) (F.edgeStep σ i₀) = 0 at ht
    rw [hp_ei] at ht; omega
  have hsum_le1 : ∀ p : Fin 2 → ℤ, InP P p →
      D P (F.coneRays σ i₀) p + D P (F.coneRays σ j₀) p ≤ 1 := by
    intro p hp
    have hexp : p = P.vertex σ + D P (F.coneRays σ i₀) p • F.edgeStep σ i₀ +
        D P (F.coneRays σ j₀) p • F.edgeStep σ j₀ := by
      have hc := chartPt_coords P σ p
      have hu : (Finset.univ : Finset (Fin 2)) = {i₀, j₀} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin2_exhaust hij x
      dsimp only [chartPt] at hc
      rw [hu, Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hc
      exact hc.symm.trans (add_assoc _ _ _).symm
    have hwp := hp w₀
    rw [hexp, D_add, D_add, E_smul, E_smul, hw0_at] at hwp
    change 0 ≤ 1 - D P (F.coneRays σ i₀) p * intPairing (F.ray w₀) (F.edgeStep σ i₀) -
      D P (F.coneRays σ j₀) p * γ at hwp
    rw [hp_ei, hγ_eq] at hwp
    omega
  -- 4. Identify `τ' = F.adj σ j₀` with `ℓ_{j₀} = 1` and rays `{r_{i₀}, w₀}`.
  let τ' := F.adj σ j₀
  have hℓj : P.edgeLength σ j₀ = 1 := by
    have hpos := P.edgeLength_pos σ j₀
    have hs := hsum_le1 (P.vertex τ') (InP.vert P τ')
    rw [P.vertex_adj_eq σ j₀, D_add, D_add, E_smul, E_smul, D_tight, D_tight] at hs
    have h1 : E F (F.coneRays σ i₀) (F.edgeStep σ j₀) = 0 := by
      simp [E, F.intPairing_coneRay_edgeStep, hij]
    have h2 : E F (F.coneRays σ j₀) (F.edgeStep σ j₀) = -1 := by
      simp [E, F.intPairing_coneRay_edgeStep]
    rw [h1, h2] at hs; omega
  have hw0_in_τ' : ∃ m' : Fin 2, F.coneRays τ' m' = w₀ := by
    by_contra hno; push Not at hno
    have hlt := P.vertex_strict τ' w₀ hno
    have h0 : D P w₀ (P.vertex τ') = 0 := by
      rw [P.vertex_adj_eq σ j₀, hℓj, D_add, E_smul, hw0_at]
      change 1 - 1 * γ = 0; omega
    dsimp [D] at h0; omega
  obtain ⟨m_w0, hm_w0⟩ := hw0_in_τ'
  obtain ⟨m_i0, hm_i0⟩ := F.adj_shares σ j₀ i₀ hij
  have hmi_ne_mw : m_i0 ≠ m_w0 := by
    intro heq
    have := hopp_ne i₀
    rw [← hm_i0, heq, hm_w0] at this
    exact this rfl
  -- 5. Every ray `r : F.RayIdx` lies in `{r_{i₀}, r_{j₀}, w₀}`, contradicting `4 ≤ card`.
  let S : Finset F.RayIdx := {F.coneRays σ i₀, F.coneRays σ j₀, w₀}
  have hall_in_S : ∀ r : F.RayIdx, r ∈ S := by
    intro r
    by_contra hrS
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hrS
    rcases hrS with ⟨hr_i, hr_j, hr_w⟩
    obtain ⟨ρ, l, hρ⟩ := F.ray_in_cone r
    let v := P.vertex ρ
    have hv : InP P v := InP.vert P ρ
    have ha : 0 ≤ D P (F.coneRays σ i₀) v := hv (F.coneRays σ i₀)
    have hb : 0 ≤ D P (F.coneRays σ j₀) v := hv (F.coneRays σ j₀)
    have hab := hsum_le1 v hv
    have hv_exp : v = P.vertex σ + D P (F.coneRays σ i₀) v • F.edgeStep σ i₀ +
        D P (F.coneRays σ j₀) v • F.edgeStep σ j₀ := by
      have hc := chartPt_coords P σ v
      have hu : (Finset.univ : Finset (Fin 2)) = {i₀, j₀} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin2_exhaust hij x
      dsimp only [chartPt] at hc
      rw [hu, Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hc
      exact hc.symm.trans (add_assoc _ _ _).symm
    have htight : intPairing (F.ray r) v = P.h r := by
      rw [← hρ]; exact P.vertex_tight ρ l
    have hcase : (D P (F.coneRays σ i₀) v = 0 ∧ D P (F.coneRays σ j₀) v = 0) ∨
        (D P (F.coneRays σ i₀) v = 1 ∧ D P (F.coneRays σ j₀) v = 0) ∨
        (D P (F.coneRays σ i₀) v = 0 ∧ D P (F.coneRays σ j₀) v = 1) := by omega
    rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hv_eq : v = P.vertex σ := by rw [hv_exp, h0, h1]; simp
      have hst : intPairing (F.ray r) (P.vertex σ) < P.h r :=
        P.vertex_strict σ r fun k => by
          rcases fin2_eq_or i₀ k with rfl | rfl
          · exact Ne.symm hr_i
          · exact Ne.symm hr_j
      rw [hv_eq] at htight; omega
    · have hv_eq : v = P.vertex τ := by
        rw [hv_exp, h0, h1, P.vertex_adj_eq σ i₀, hℓi]; simp
      have hst : intPairing (F.ray r) (P.vertex τ) < P.h r :=
        P.vertex_strict τ r fun k => by
          rcases fin2_exhaust hom k with rfl | rfl
          · exact Ne.symm hr_w
          · rw [hm]; exact Ne.symm hr_j
      rw [hv_eq] at htight; omega
    · have hv_eq : v = P.vertex τ' := by
        rw [hv_exp, h0, h1, P.vertex_adj_eq σ j₀, hℓj]; simp
      have hst : intPairing (F.ray r) (P.vertex τ') < P.h r :=
        P.vertex_strict τ' r fun k => by
          rcases fin2_exhaust hmi_ne_mw k with rfl | rfl
          · rw [hm_i0]; exact Ne.symm hr_i
          · rw [hm_w0]; exact Ne.symm hr_w
      rw [hv_eq] at htight; omega
  have hcard_le : Fintype.card F.RayIdx ≤ 3 := by
    calc Fintype.card F.RayIdx = (Finset.univ : Finset F.RayIdx).card := rfl
      _ ≤ S.card := Finset.card_le_card fun r _ => hall_in_S r
      _ ≤ 3 := by
        simp only [S]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
  omega

/-- **Early-exit split on a one-sided cut cone when `a(z) + b(z) = D + 1`:**
    If `U.cut σ = true`, `V.cut σ = false`, and `z` has original slacks `a_z ≥ 1, b_z ≥ 1`
    and cut slack `a_z + b_z - D = 1`, then `z - q_σ` lies on the segment
    `[(D + 1, 0), (0, D + 1)] ⊂ U`, decomposing `z` immediately. -/
lemma one_sided_cut_early_split {F₀ : SmoothFanD 2}
    (U V : OptionalInsertPolygon F₀) (σ : F₀.ConeIdx)
    (hU : U.cut σ = true) (hV : V.cut σ = false) (z : Fin 2 → ℤ)
    (ha : 1 ≤ U.hOrig (F₀.coneRays σ 0) + V.hOrig (F₀.coneRays σ 0) -
        intPairing (F₀.ray (F₀.coneRays σ 0)) z)
    (hb : 1 ≤ U.hOrig (F₀.coneRays σ 1) + V.hOrig (F₀.coneRays σ 1) -
        intPairing (F₀.ray (F₀.coneRays σ 1)) z)
    (hcut1 : U.hCut σ hU + V.hOrig (F₀.coneRays σ 0) + V.hOrig (F₀.coneRays σ 1) -
        intPairing (F₀.ray (F₀.coneRays σ 0) + F₀.ray (F₀.coneRays σ 1)) z = 1) :
    SplitOpt U V z := by
  let r0 := F₀.coneRays σ 0
  let r1 := F₀.coneRays σ 1
  let e0 := F₀.edgeStep σ 0
  let e1 := F₀.edgeStep σ 1
  let cU0 : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, 0), fun hf => by simp [hU] at hf⟩
  let cU1 : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, 1), fun hf => by simp [hU] at hf⟩
  let cV : (subdivideFan F₀ V.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
  let q := V.poly.vertex cV
  let p0 := U.poly.vertex cU0
  let p1 := U.poly.vertex cU1
  let Dcut : ℤ := U.hOrig r0 + U.hOrig r1 - U.hCut σ hU
  let az : ℤ := U.hOrig r0 + V.hOrig r0 - intPairing (F₀.ray r0) z
  let bz : ℤ := U.hOrig r1 + V.hOrig r1 - intPairing (F₀.ray r1) z
  have ha' : 1 ≤ az := ha
  have hb' : 1 ≤ bz := hb
  have hDpos : 1 ≤ Dcut := by
    have hst := U.poly.vertex_strict cU0 (Sum.inl r1) (fun j => by
      rcases fin2_eq_or 0 j with rfl | rfl
      · change subConeRays F₀ U.cut cU0 0 ≠ Sum.inl r1
        rw [subConeRays_cut_eq F₀ U.cut cU0 hU rfl]
        intro h
        have h01 : (0 : Fin 2) = 1 := F₀.coneRays_injective σ (Sum.inl.inj h)
        exact absurd h01 (by decide)
      · change subConeRays F₀ U.cut cU0 1 ≠ Sum.inl r1
        rw [subConeRays_cut_ne F₀ U.cut cU0 hU (show (1 : Fin 2) ≠ 0 by decide)]
        exact Sum.inr_ne_inl)
    have ht0 := U.poly.vertex_tight cU0 0
    have ht1 := U.poly.vertex_tight cU0 1
    change intPairing (subRay F₀ U.cut (subConeRays F₀ U.cut cU0 0)) p0
      = U.poly.h (subConeRays F₀ U.cut cU0 0) at ht0
    change intPairing (subRay F₀ U.cut (subConeRays F₀ U.cut cU0 1)) p0
      = U.poly.h (subConeRays F₀ U.cut cU0 1) at ht1
    rw [subConeRays_cut_eq F₀ U.cut cU0 hU rfl] at ht0
    rw [subConeRays_cut_ne F₀ U.cut cU0 hU (show (1 : Fin 2) ≠ 0 by decide)] at ht1
    change intPairing (F₀.ray r1) p0 < U.hOrig r1 at hst
    change intPairing (F₀.ray r0) p0 = U.hOrig r0 at ht0
    change intPairing (F₀.ray r0 + F₀.ray r1) p0 = U.hCut σ hU at ht1
    rw [intPairing_add_left] at ht1
    dsimp [Dcut]; omega
  have hab_eq : az + bz = Dcut + 1 := by
    rw [intPairing_add_left] at hcut1
    dsimp [az, bz, Dcut, r0, r1]; omega
  -- `p0 + e1 ∈ U` and `p1 + e0 ∈ U` are first steps along the original facets:
  have hp0_step : toReal (p0 + e1) ∈ U.toSet := by
    have h := U.poly.first_step_mem cU0 1
    have he : (subdivideFan F₀ U.cut).edgeStep cU0 1 = e1 :=
      subdivideFan_edgeStep_cut_sum F₀ U.cut cU0 hU
    rwa [he] at h
  have hp1_step : toReal (p1 + e0) ∈ U.toSet := by
    have h := U.poly.first_step_mem cU1 0
    have he : (subdivideFan F₀ U.cut).edgeStep cU1 0 = e0 :=
      subdivideFan_edgeStep_cut_sum F₀ U.cut cU1 hU
    rwa [he] at h
  -- Express `p0 + e1`, `p1 + e0`, and `z - q` in the edge basis of `F₀` at `σ`:
  let p_virt : Fin 2 → ℤ := (-U.hOrig r0) • e0 + (-U.hOrig r1) • e1
  have hpv0 : intPairing (F₀.ray r0) p_virt = U.hOrig r0 := by
    simp only [p_virt, intPairing_add_right, intPairing_smul_right, r0, e0, e1,
      F₀.intPairing_coneRay_edgeStep, ↓reduceIte, zero_ne_one]
    ring
  have hpv1 : intPairing (F₀.ray r1) p_virt = U.hOrig r1 := by
    simp only [p_virt, intPairing_add_right, intPairing_smul_right, r1, e0, e1,
      F₀.intPairing_coneRay_edgeStep, ↓reduceIte, one_ne_zero]
    ring
  have hq0 : intPairing (F₀.ray r0) q = V.hOrig r0 := by
    simpa [q, cV, subdivideFan, subConeRays, hV, subRay, hOrig] using V.poly.vertex_tight cV 0
  have hq1 : intPairing (F₀.ray r1) q = V.hOrig r1 := by
    simpa [q, cV, subdivideFan, subConeRays, hV, subRay, hOrig] using V.poly.vertex_tight cV 1
  have hp0_eq : p0 = p_virt + Dcut • e1 := by
    have h := F₀.expand_in_edgeBasis σ (p0 - p_virt)
    rw [Fin.sum_univ_two] at h
    change p0 - p_virt =
      (-intPairing (F₀.ray r0) (p0 - p_virt)) • e0 +
      (-intPairing (F₀.ray r1) (p0 - p_virt)) • e1 at h
    have ht0 : intPairing (F₀.ray r0) p0 = U.hOrig r0 := by
      simpa [p0, cU0, subdivideFan, subConeRays, hU, subRay, hOrig] using U.poly.vertex_tight cU0 0
    have ht1 : intPairing (F₀.ray r0) p0 + intPairing (F₀.ray r1) p0 = U.hCut σ hU := by
      simpa [p0, cU0, subdivideFan, subConeRays, hU, subRay, hCut, intPairing_add_left] using
        U.poly.vertex_tight cU0 1
    rw [intPairing_sub_right, intPairing_sub_right, hpv0, hpv1, ht0] at h
    have hcoeff1 : -(intPairing (F₀.ray r1) p0 - U.hOrig r1) = Dcut := by dsimp [Dcut]; omega
    rw [sub_self, neg_zero, zero_smul, zero_add, hcoeff1] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  have hp1_eq : p1 = p_virt + Dcut • e0 := by
    have h := F₀.expand_in_edgeBasis σ (p1 - p_virt)
    rw [Fin.sum_univ_two] at h
    change p1 - p_virt =
      (-intPairing (F₀.ray r0) (p1 - p_virt)) • e0 +
      (-intPairing (F₀.ray r1) (p1 - p_virt)) • e1 at h
    have ht1 : intPairing (F₀.ray r1) p1 = U.hOrig r1 := by
      simpa [p1, cU1, subdivideFan, subConeRays, hU, subRay, hOrig] using U.poly.vertex_tight cU1 1
    have ht0 : intPairing (F₀.ray r0) p1 + intPairing (F₀.ray r1) p1 = U.hCut σ hU := by
      simpa [p1, cU1, subdivideFan, subConeRays, hU, subRay, hCut, intPairing_add_left] using
        U.poly.vertex_tight cU1 0
    rw [intPairing_sub_right, intPairing_sub_right, hpv0, hpv1, ht1] at h
    have hcoeff0 : -(intPairing (F₀.ray r0) p1 - U.hOrig r0) = Dcut := by dsimp [Dcut]; omega
    rw [sub_self, neg_zero, zero_smul, add_zero, hcoeff0] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  have hz_q_eq : z - q = p_virt + az • e0 + bz • e1 := by
    have h := F₀.expand_in_edgeBasis σ ((z - q) - p_virt)
    rw [Fin.sum_univ_two] at h
    change z - q - p_virt =
      (-intPairing (F₀.ray r0) (z - q - p_virt)) • e0 +
      (-intPairing (F₀.ray r1) (z - q - p_virt)) • e1 at h
    rw [intPairing_sub_right, intPairing_sub_right, intPairing_sub_right, intPairing_sub_right,
      hpv0, hpv1, hq0, hq1] at h
    have c0 : -(intPairing (F₀.ray r0) z - V.hOrig r0 - U.hOrig r0) = az := by dsimp [az]; ring
    have c1 : -(intPairing (F₀.ray r1) z - V.hOrig r1 - U.hOrig r1) = bz := by dsimp [bz]; ring
    rw [c0, c1] at h
    ext k
    have hk := congrFun h k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    omega
  -- `z - q` is a convex combination of `p1 + e0` and `p0 + e1`, hence lies in `U`:
  have hden_pos : (0 : ℝ) < ((Dcut + 1 : ℤ) : ℝ) := by
    have : (1 : ℤ) ≤ Dcut + 1 := by omega
    have : (1 : ℝ) ≤ ((Dcut + 1 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  let ta : ℝ := (az : ℝ) / ((Dcut + 1 : ℤ) : ℝ)
  let tb : ℝ := (bz : ℝ) / ((Dcut + 1 : ℤ) : ℝ)
  have hta : 0 ≤ ta := div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ az)) (le_of_lt hden_pos)
  have htb : 0 ≤ tb := div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ bz)) (le_of_lt hden_pos)
  have htab : ta + tb = 1 := by
    dsimp [ta, tb]
    rw [← add_div]
    have hnum : (az : ℝ) + (bz : ℝ) = ((Dcut + 1 : ℤ) : ℝ) := by exact_mod_cast hab_eq
    rw [hnum, div_self (ne_of_gt hden_pos)]
  have hcomb : toReal (z - q) = ta • toReal (p1 + e0) + tb • toReal (p0 + e1) := by
    rw [hz_q_eq, hp0_eq, hp1_eq]
    ext k
    simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      ta, tb]
    have hne : (Dcut : ℝ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hden_pos
    have hnum : (az : ℝ) = (Dcut : ℝ) + 1 - (bz : ℝ) := by
      have : (az : ℝ) + (bz : ℝ) = (Dcut : ℝ) + 1 := by exact_mod_cast hab_eq
      linarith
    push_cast
    rw [hnum]
    field_simp [hne]
    ring
  have hzqU : toReal (z - q) ∈ U.toSet := by
    rw [hcomb]
    exact U.poly.convex_toSet hp1_step hp0_step hta htb htab
  exact ⟨z - q, q, hzqU, V.poly.vertex_mem cV, by abel⟩

/-- **One-sided cut coordinate square (`|F₀| ≥ 4`):**
    If `4 ≤ |F₀.RayIdx|` and `U.cut σ = true`, then at BOTH cut vertices `p_k = U.vertex (σ, k)`
    (`k : Fin 2`), the entire coordinate square `p_k + {0, e₀, e₁, e₀ + e₁}` (with respect to the
    original edge basis `e₀, e₁` of `F₀` at `σ`) belongs to `U`.
    (Failure of the far corner `(2, 1)` forces `U` to be the 4-ray trapezoid `D ≤ a + b ≤ D + 1`,
    leaving at most 3 rays in `F₀` — contradicting `4 ≤ |F₀.RayIdx|`.) -/
lemma one_sided_cut_square {F₀ : SmoothFanD 2} (hcard : 4 ≤ Fintype.card F₀.RayIdx)
    (U : OptionalInsertPolygon F₀) (σ : F₀.ConeIdx) (hU : U.cut σ = true) (k : Fin 2) :
    let ck : (subdivideFan F₀ U.cut).ConeIdx :=
      ⟨(σ, k), fun hf => by rw [hU] at hf; contradiction⟩
    let pk := U.poly.vertex ck
    let e0 := F₀.edgeStep σ 0
    let e1 := F₀.edgeStep σ 1
    InP U.poly pk ∧ InP U.poly (pk + e0) ∧ InP U.poly (pk + e1) ∧ InP U.poly (pk + e0 + e1) := by
  intro ck pk e0 e1
  let F := subdivideFan F₀ U.cut
  let l : Fin 2 := other2 k
  have hkl : k ≠ l := (other2_ne k).symm
  let cl : F.ConeIdx := ⟨(σ, l), fun hf => by rw [hU] at hf; contradiction⟩
  let pl := U.poly.vertex cl
  let rk := F₀.coneRays σ k
  let rl := F₀.coneRays σ l
  let ek := F₀.edgeStep σ k
  let el := F₀.edgeStep σ l
  let rcut : F.RayIdx := Sum.inr ⟨σ, hU⟩
  let Dcut : ℤ := U.hOrig rk + U.hOrig rl - U.hCut σ hU
  -- Helper: `ray rk + ray rl = ray (coneRays σ 0) + ray (coneRays σ 1)`
  have hsum_rays : F₀.ray rk + F₀.ray rl = F₀.ray (F₀.coneRays σ 0) + F₀.ray (F₀.coneRays σ 1) := by
    dsimp [rk, rl, l]; fin_cases k <;> simp [other2, add_comm]
  have hDcut_eq : Dcut = U.hOrig (F₀.coneRays σ 0) + U.hOrig (F₀.coneRays σ 1) - U.hCut σ hU := by
    dsimp [Dcut, rk, rl, l]; fin_cases k <;> simp [other2]; ring
  -- Cone rays and edge steps of `ck` and `cl` in `F`:
  have hck_k : F.coneRays ck k = Sum.inl rk := by
    simp [F, ck, rk, subdivideFan, subConeRays, hU]
  have hck_l : F.coneRays ck l = rcut := by
    simp [F, ck, rcut, subdivideFan, subConeRays, hU, hkl.symm]
  have hcl_l : F.coneRays cl l = Sum.inl rl := by
    simp [F, cl, rl, subdivideFan, subConeRays, hU]
  have hcl_k : F.coneRays cl k = rcut := by
    simp [F, cl, rcut, subdivideFan, subConeRays, hU, hkl]
  have heck_k : F.edgeStep ck k = ek - el :=
    subdivideFan_edgeStep_cut_keep F₀ U.cut ck hU
  have heck_l : F.edgeStep ck l = el :=
    subdivideFan_edgeStep_cut_sum F₀ U.cut ck hU
  have hecl_k : F.edgeStep cl k = ek := by
    have := subdivideFan_edgeStep_cut_sum F₀ U.cut cl hU
    simpa [cl, l, other2_other2] using this
  -- Virtual uncut corner `p_virt` and `Dcut ≥ 1`:
  let p_virt : Fin 2 → ℤ := (-U.hOrig rk) • ek + (-U.hOrig rl) • el
  have hpv_k : intPairing (F₀.ray rk) p_virt = U.hOrig rk := by
    simp only [p_virt, intPairing_add_right, intPairing_smul_right, rk, ek, el,
      F₀.intPairing_coneRay_edgeStep, ↓reduceIte, hkl]
    ring
  have hpv_l : intPairing (F₀.ray rl) p_virt = U.hOrig rl := by
    simp only [p_virt, intPairing_add_right, intPairing_smul_right, rl, ek, el,
      F₀.intPairing_coneRay_edgeStep, ↓reduceIte, hkl.symm]
    ring
  have hpk_rk : intPairing (F₀.ray rk) pk = U.hOrig rk := by
    have ht := U.poly.vertex_tight ck k
    rwa [hck_k] at ht
  have hpk_cut : intPairing (F₀.ray rk) pk + intPairing (F₀.ray rl) pk = U.hCut σ hU := by
    have ht := U.poly.vertex_tight ck l
    rw [hck_l] at ht
    change intPairing (F₀.ray (F₀.coneRays σ 0) + F₀.ray (F₀.coneRays σ 1)) pk = U.hCut σ hU at ht
    rw [← hsum_rays, intPairing_add_left] at ht
    exact ht
  have hpl_rl : intPairing (F₀.ray rl) pl = U.hOrig rl := by
    have ht := U.poly.vertex_tight cl l
    rwa [hcl_l] at ht
  have hpl_cut : intPairing (F₀.ray rk) pl + intPairing (F₀.ray rl) pl = U.hCut σ hU := by
    have ht := U.poly.vertex_tight cl k
    rw [hcl_k] at ht
    change intPairing (F₀.ray (F₀.coneRays σ 0) + F₀.ray (F₀.coneRays σ 1)) pl = U.hCut σ hU at ht
    rw [← hsum_rays, intPairing_add_left] at ht
    exact ht
  have hDpos : 1 ≤ Dcut := by
    have hst := U.poly.vertex_strict ck (Sum.inl rl) (fun j => by
      rcases fin2_eq_or k j with rfl | rfl
      · rw [hck_k]; intro h; exact hkl (F₀.coneRays_injective σ (Sum.inl.inj h))
      · rw [hck_l]; exact Sum.inr_ne_inl)
    change intPairing (F₀.ray rl) pk < U.hOrig rl at hst
    dsimp [Dcut]; omega
  -- Explicit coordinates of `pk` and `pl`:
  have hpk_eq : pk = p_virt + Dcut • el := by
    have h := F₀.expand_in_edgeBasis σ (pk - p_virt)
    have hu : (Finset.univ : Finset (Fin 2)) = {k, l} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin2_exhaust hkl x
    rw [hu, Finset.sum_insert (by simp [hkl]), Finset.sum_singleton] at h
    change pk - p_virt =
      (-intPairing (F₀.ray rk) (pk - p_virt)) • ek +
      (-intPairing (F₀.ray rl) (pk - p_virt)) • el at h
    rw [intPairing_sub_right, intPairing_sub_right, hpv_k, hpv_l, hpk_rk] at h
    have hc : -(intPairing (F₀.ray rl) pk - U.hOrig rl) = Dcut := by dsimp [Dcut]; omega
    rw [sub_self, neg_zero, zero_smul, zero_add, hc] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  have hpl_eq : pl = p_virt + Dcut • ek := by
    have h := F₀.expand_in_edgeBasis σ (pl - p_virt)
    have hu : (Finset.univ : Finset (Fin 2)) = {k, l} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin2_exhaust hkl x
    rw [hu, Finset.sum_insert (by simp [hkl]), Finset.sum_singleton] at h
    change pl - p_virt =
      (-intPairing (F₀.ray rk) (pl - p_virt)) • ek +
      (-intPairing (F₀.ray rl) (pl - p_virt)) • el at h
    rw [intPairing_sub_right, intPairing_sub_right, hpv_k, hpv_l, hpl_rl] at h
    have hc : -(intPairing (F₀.ray rk) pl - U.hOrig rk) = Dcut := by dsimp [Dcut]; omega
    rw [sub_self, neg_zero, zero_smul, add_zero, hc] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  -- First steps `pk + el ∈ U` and `pl + ek ∈ U`:
  have hpk_el : InP U.poly (pk + el) := by
    rw [← heck_l]; exact InP.step U.poly ck l
  have hpl_ek : InP U.poly (pl + ek) := by
    rw [← hecl_k]; exact InP.step U.poly cl k
  -- `pk + ek ∈ [pl + ek, pk + el] ⊂ U`:
  have hpk_ek : InP U.poly (pk + ek) := by
    rw [inP_iff]
    have hden_pos : (0 : ℝ) < ((Dcut + 1 : ℤ) : ℝ) := by
      have : (1 : ℤ) ≤ Dcut + 1 := by omega
      have : (1 : ℝ) ≤ ((Dcut + 1 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    let t1 : ℝ := 1 / ((Dcut + 1 : ℤ) : ℝ)
    let t2 : ℝ := (Dcut : ℝ) / ((Dcut + 1 : ℤ) : ℝ)
    have ht1 : 0 ≤ t1 := div_nonneg zero_le_one (le_of_lt hden_pos)
    have ht2 : 0 ≤ t2 := div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ Dcut)) (le_of_lt hden_pos)
    have ht12 : t1 + t2 = 1 := by
      dsimp [t1, t2]; rw [← add_div]
      have hne : ((Dcut + 1 : ℤ) : ℝ) ≠ 0 := ne_of_gt hden_pos
      push_cast at hne ⊢
      have : (1 : ℝ) + (Dcut : ℝ) = (Dcut : ℝ) + 1 := add_comm _ _
      rw [this, div_self hne]
    have hcomb : toReal (pk + ek) = t1 • toReal (pl + ek) + t2 • toReal (pk + el) := by
      rw [hpk_eq, hpl_eq]
      ext m
      simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        t1, t2]
      have hne : ((Dcut + 1 : ℤ) : ℝ) ≠ 0 := ne_of_gt hden_pos
      push_cast at hne ⊢
      field_simp [hne]; ring
    rw [hcomb]
    exact U.poly.convex_toSet (inP_iff.mp hpl_ek) (inP_iff.mp hpk_el) ht1 ht2 ht12
  -- Now prove the far corner `pk + ek + el ∈ U` by contradiction!
  have hfar : InP U.poly (pk + ek + el) := by
    by_contra hnot
    -- Look at the adjacent cone `τ = F.adj ck l` releasing `rcut` along `F.edgeStep ck l = el`:
    let τ := F.adj ck l
    let A := U.poly.edgeLength ck l
    have hA_pos : 1 ≤ A := U.poly.edgeLength_pos ck l
    obtain ⟨opp, m, hom, hm, hopp_ne, hp_el, hstep⟩ := adj_cone_data2D F ck hkl.symm
    let w := F.coneRays τ opp
    let γ := intPairing (F.ray w) (F.edgeStep ck k)
    have hw_at : D U.poly w pk = A := by
      have ht := D_tight U.poly τ opp
      rw [U.poly.vertex_adj_eq ck l, D_add, E_smul] at ht
      change D U.poly w pk - A * intPairing (F.ray w) (F.edgeStep ck l) = 0 at ht
      rw [hp_el, mul_one] at ht
      exact sub_eq_zero.mp ht
    -- Check `pk + ek = pk + 1 • el + 1 • (ek - el)` has `(u, v) = (1, 1)` at `ck`:
    have h11_eq : pk + ek = pk + F.edgeStep ck l + F.edgeStep ck k := by
      rw [heck_l, heck_k]; ext idx; simp
    have h21_eq : pk + ek + el = pk + (2 : ℤ) • F.edgeStep ck l + F.edgeStep ck k := by
      rw [heck_l, heck_k]; ext idx; simp; ring
    -- Since `(1, 1) ∈ U`, `D U.poly w (pk + ek) ≥ 0` gives `1 + γ ≤ A`:
    have h1_le : 1 + γ ≤ A := by
      have hw11 := hpk_ek w
      rw [h11_eq, D_add, D_add, hw_at] at hw11
      change 0 ≤ A - intPairing (F.ray w) (F.edgeStep ck l) - γ at hw11
      rw [hp_el] at hw11; omega
    -- First step from `τ` along `F.edgeStep τ m` is `(A - γ, 1)`:
    have hq_mem : InP U.poly (pk + (A - γ) • F.edgeStep ck l + F.edgeStep ck k) := by
      have hs := InP.step U.poly τ m
      have heq : U.poly.vertex τ + F.edgeStep τ m
          = pk + (A - γ) • F.edgeStep ck l + F.edgeStep ck k := by
        rw [U.poly.vertex_adj_eq ck l, hstep]
        ext idx; simp [A, γ, w]; ring
      rwa [heq] at hs
    -- Failure of `(2, 1)` forces `A - γ ≤ 1`, hence `γ = A - 1`:
    have hγ_eq : γ = A - 1 := by
      by_contra hne
      have hge2 : 2 ≤ A - γ := by omega
      -- `(2, 1)` lies on the segment from `(1, 1)` to `(A - γ, 1)`!
      have hseg : InP U.poly ((pk + F.edgeStep ck l + F.edgeStep ck k) +
          (1 : ℤ) • F.edgeStep ck l) := by
        have hstart : InP U.poly (pk + F.edgeStep ck l + F.edgeStep ck k) := h11_eq ▸ hpk_ek
        have hend : InP U.poly ((pk + F.edgeStep ck l + F.edgeStep ck k) +
            (A - γ - 1) • F.edgeStep ck l) := by
          have heq : (pk + F.edgeStep ck l + F.edgeStep ck k) + (A - γ - 1) • F.edgeStep ck l
              = pk + (A - γ) • F.edgeStep ck l + F.edgeStep ck k := by
            ext idx; simp; ring
          rwa [heq]
        exact inP_segment hstart hend (by omega) (by omega)
      have heq21 : (pk + F.edgeStep ck l + F.edgeStep ck k) + (1 : ℤ) • F.edgeStep ck l
          = pk + ek + el := by
        rw [h21_eq]; ext idx; simp; ring
      exact hnot (heq21 ▸ hseg)
    -- Test `pl + ek ∈ U` (which has `(u, v) = (1, Dcut + 1)` at `ck`) against facet `w`:
    have hpl_ek_uv : pl + ek = pk + F.edgeStep ck l + (Dcut + 1) • F.edgeStep ck k := by
      rw [hpk_eq, hpl_eq, heck_l, heck_k]
      ext idx; simp; ring
    have hA_eq1 : A = 1 := by
      have hw_test := hpl_ek w
      rw [hpl_ek_uv, D_add, D_add, E_smul, hw_at] at hw_test
      change 0 ≤ A - intPairing (F.ray w) (F.edgeStep ck l) - (Dcut + 1) * γ at hw_test
      rw [hp_el, hγ_eq] at hw_test
      nlinarith
    have hγ_eq0 : γ = 0 := by omega
    -- Compute `E F w ek = 1` and `E F w el = 1`:
    have hw_el : intPairing (F.ray w) el = 1 := by rwa [← heck_l]
    have hw_ek : intPairing (F.ray w) ek = 1 := by
      have h0 : intPairing (F.ray w) (ek - el) = 0 := by rwa [← heck_k]
      rw [intPairing_sub_right, hw_el] at h0; omega
    -- Therefore for ANY `p : Fin 2 → ℤ`: `D U.poly w p = Dcut + 1 - D_rk p - D_rl p`.
    have hw_formula : ∀ p : Fin 2 → ℤ,
        D U.poly w p = Dcut + 1 - D U.poly (Sum.inl rk) p - D U.poly (Sum.inl rl) p := by
      intro p
      have hexp : p = pk + (D U.poly (Sum.inl rk) p) • ek +
          (D U.poly (Sum.inl rl) p - Dcut) • el := by
        have h := F₀.expand_in_edgeBasis σ (p - p_virt)
        have hu : (Finset.univ : Finset (Fin 2)) = {k, l} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin2_exhaust hkl x
        rw [hu, Finset.sum_insert (by simp [hkl]), Finset.sum_singleton] at h
        change p - p_virt =
          (-intPairing (F₀.ray rk) (p - p_virt)) • ek +
          (-intPairing (F₀.ray rl) (p - p_virt)) • el at h
        rw [intPairing_sub_right, intPairing_sub_right, hpv_k, hpv_l] at h
        have hc0 : -(intPairing (F₀.ray rk) p - U.hOrig rk) = D U.poly (Sum.inl rk) p := by
          dsimp [D, F, subdivideFan, subRay, hOrig]; ring
        have hc1 : -(intPairing (F₀.ray rl) p - U.hOrig rl) = D U.poly (Sum.inl rl) p := by
          dsimp [D, F, subdivideFan, subRay, hOrig]; ring
        rw [hc0, hc1] at h
        rw [hpk_eq]
        ext idx
        have hidx := congrFun h idx
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hidx ⊢
        linarith
      conv_lhs => rw [hexp]
      rw [D_add, D_add, E_smul, E_smul, hw_at, hA_eq1]
      dsimp only [E]
      rw [hw_ek, hw_el]; ring
    -- Similarly `D U.poly rcut p = D_rk p + D_rl p - Dcut`:
    have hcut_formula : ∀ p : Fin 2 → ℤ,
        D U.poly rcut p = D U.poly (Sum.inl rk) p + D U.poly (Sum.inl rl) p - Dcut := by
      intro p
      dsimp [D, F, subdivideFan, subRay, rcut, Dcut, hOrig, hCut]
      rw [← hsum_rays, intPairing_add_left]; ring
    -- Identify `τ' = F.adj cl k` with `edgeLength cl k = 1` and rays `{Sum.inl rl, w}`:
    let τ' := F.adj cl k
    have hℓ' : U.poly.edgeLength cl k = 1 := by
      have hpos := U.poly.edgeLength_pos cl k
      have hwτ' := InP.vert U.poly τ' w
      rw [U.poly.vertex_adj_eq cl k, hecl_k, hw_formula] at hwτ'
      have hdk : D U.poly (Sum.inl rk) (pl + U.poly.edgeLength cl k • ek)
          = Dcut + U.poly.edgeLength cl k := by
        dsimp only [D, subdivideFan, subRay]
        rw [hpl_eq, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
          intPairing_smul_right, hpv_k]
        have hkk : intPairing (F₀.ray rk) ek = -1 := by
          simpa [rk, ek] using F₀.intPairing_coneRay_edgeStep σ k k
        rw [hkk]; dsimp only [hOrig]; ring
      have hdl : D U.poly (Sum.inl rl) (pl + U.poly.edgeLength cl k • ek) = 0 := by
        dsimp only [D, subdivideFan, subRay]
        rw [hpl_eq, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
          intPairing_smul_right, hpv_l]
        have hlk : intPairing (F₀.ray rl) ek = 0 := by
          simpa [rl, ek, hkl.symm] using F₀.intPairing_coneRay_edgeStep σ l k
        rw [hlk]; dsimp only [hOrig]; ring
      rw [hdk, hdl] at hwτ'
      omega
    have hw_in_τ' : ∃ jw : Fin 2, F.coneRays τ' jw = w := by
      by_contra hno; push Not at hno
      have hlt := U.poly.vertex_strict τ' w hno
      have hw0 : D U.poly w (U.poly.vertex τ') = 0 := by
        rw [U.poly.vertex_adj_eq cl k, hℓ', hecl_k, one_smul, hw_formula]
        have hdk : D U.poly (Sum.inl rk) (pl + ek) = Dcut + 1 := by
          dsimp only [D, subdivideFan, subRay]
          rw [hpl_eq, intPairing_add_right, intPairing_add_right, intPairing_smul_right, hpv_k]
          have hkk : intPairing (F₀.ray rk) ek = -1 := by
            simpa [rk, ek] using F₀.intPairing_coneRay_edgeStep σ k k
          rw [hkk]; dsimp only [hOrig]; ring
        have hdl : D U.poly (Sum.inl rl) (pl + ek) = 0 := by
          dsimp only [D, subdivideFan, subRay]
          rw [hpl_eq, intPairing_add_right, intPairing_add_right, intPairing_smul_right, hpv_l]
          have hlk : intPairing (F₀.ray rl) ek = 0 := by
            simpa [rl, ek, hkl.symm] using F₀.intPairing_coneRay_edgeStep σ l k
          rw [hlk]; dsimp only [hOrig]; ring
        rw [hdk, hdl]; ring
      dsimp [D] at hw0; omega
    obtain ⟨jw, hjw⟩ := hw_in_τ'
    obtain ⟨ml, hml⟩ := F.adj_shares cl k l hkl.symm
    rw [hcl_l] at hml
    have hml_ne_jw : ml ≠ jw := by
      intro heq
      have h1 : intPairing (F.ray (F.coneRays τ' ml)) el = -1 := by
        rw [hml]; simpa [F, subdivideFan, subRay, rl, el] using F₀.intPairing_coneRay_edgeStep σ l l
      rw [heq, hjw] at h1
      omega
    -- Every ray `r : F.RayIdx` must belong to `{Sum.inl rk, Sum.inl rl, rcut, w}`!
    have hall_in_4 : ∀ r : F.RayIdx, r = Sum.inl rk ∨ r = Sum.inl rl ∨ r = rcut ∨ r = w := by
      intro r
      by_contra hrS
      push Not at hrS
      rcases hrS with ⟨hr_k, hr_l, hr_c, hr_w⟩
      obtain ⟨ρ, j, hρ⟩ := F.ray_in_cone r
      let v := U.poly.vertex ρ
      have hv : InP U.poly v := InP.vert U.poly ρ
      have ha : 0 ≤ D U.poly (Sum.inl rk) v := hv (Sum.inl rk)
      have hb : 0 ≤ D U.poly (Sum.inl rl) v := hv (Sum.inl rl)
      have hlo : Dcut ≤ D U.poly (Sum.inl rk) v + D U.poly (Sum.inl rl) v := by
        have := hv rcut; rw [hcut_formula] at this; omega
      have hhi : D U.poly (Sum.inl rk) v + D U.poly (Sum.inl rl) v ≤ Dcut + 1 := by
        have := hv w; rw [hw_formula] at this; omega
      have hv_exp : v = p_virt + D U.poly (Sum.inl rk) v • ek + D U.poly (Sum.inl rl) v • el := by
        have h := F₀.expand_in_edgeBasis σ (v - p_virt)
        have hu : (Finset.univ : Finset (Fin 2)) = {k, l} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin2_exhaust hkl x
        rw [hu, Finset.sum_insert (by simp [hkl]), Finset.sum_singleton] at h
        change v - p_virt =
          (-intPairing (F₀.ray rk) (v - p_virt)) • ek +
          (-intPairing (F₀.ray rl) (v - p_virt)) • el at h
        rw [intPairing_sub_right, intPairing_sub_right, hpv_k, hpv_l] at h
        have hc0 : -(intPairing (F₀.ray rk) v - U.hOrig rk) = D U.poly (Sum.inl rk) v := by
          dsimp [D, F, subdivideFan, subRay, hOrig]; ring
        have hc1 : -(intPairing (F₀.ray rl) v - U.hOrig rl) = D U.poly (Sum.inl rl) v := by
          dsimp [D, F, subdivideFan, subRay, hOrig]; ring
        rw [hc0, hc1] at h
        ext idx
        have hidx := congrFun h idx
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hidx ⊢
        omega
      have htight : pairing (toReal (F.ray r)) (toReal v) = (U.poly.h r : ℝ) := by
        rw [pairing_toReal, ← hρ, U.poly.vertex_tight ρ j]
      -- Strict inequality at all 4 trapezoid vertices `pk, pl, U.vertex τ, U.vertex τ'`:
      have hst_pk : pairing (toReal (F.ray r)) (toReal pk) < (U.poly.h r : ℝ) := by
        rw [pairing_toReal]
        exact_mod_cast U.poly.vertex_strict ck r fun idx => by
          rcases fin2_eq_or k idx with rfl | rfl
          · rw [hck_k]; exact Ne.symm hr_k
          · rw [hck_l]; exact Ne.symm hr_c
      have hst_pl : pairing (toReal (F.ray r)) (toReal pl) < (U.poly.h r : ℝ) := by
        rw [pairing_toReal]
        exact_mod_cast U.poly.vertex_strict cl r fun idx => by
          rcases fin2_eq_or l idx with rfl | rfl
          · rw [hcl_l]; exact Ne.symm hr_l
          · have hlk : other2 l = k := other2_other2 k
            rw [hlk, hcl_k]; exact Ne.symm hr_c
      have hst_τ : pairing (toReal (F.ray r)) (toReal (U.poly.vertex τ)) < (U.poly.h r : ℝ) := by
        rw [pairing_toReal]
        exact_mod_cast U.poly.vertex_strict τ r fun idx => by
          rcases fin2_exhaust hom idx with rfl | rfl
          · exact Ne.symm hr_w
          · rw [hm, hck_k]; exact Ne.symm hr_k
      have hst_τ' : pairing (toReal (F.ray r)) (toReal (U.poly.vertex τ')) < (U.poly.h r : ℝ) := by
        rw [pairing_toReal]
        exact_mod_cast U.poly.vertex_strict τ' r fun idx => by
          rcases fin2_exhaust hml_ne_jw idx with rfl | rfl
          · rw [hml]; exact Ne.symm hr_l
          · rw [hjw]; exact Ne.symm hr_w
      have hsum_case : D U.poly (Sum.inl rk) v + D U.poly (Sum.inl rl) v = Dcut ∨
          D U.poly (Sum.inl rk) v + D U.poly (Sum.inl rl) v = Dcut + 1 := by omega
      rcases hsum_case with hsumD | hsumD1
      · -- `v` is a convex combination of `pl` and `pk`:
        have hD_pos_r : (0 : ℝ) < (Dcut : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < Dcut)
        let ta : ℝ := (D U.poly (Sum.inl rk) v : ℝ) / (Dcut : ℝ)
        let tb : ℝ := (D U.poly (Sum.inl rl) v : ℝ) / (Dcut : ℝ)
        have hta : 0 ≤ ta := div_nonneg (by exact_mod_cast ha) (le_of_lt hD_pos_r)
        have htb : 0 ≤ tb := div_nonneg (by exact_mod_cast hb) (le_of_lt hD_pos_r)
        have htab : ta + tb = 1 := by
          dsimp [ta, tb]; rw [← add_div]
          have hnum : (D U.poly (Sum.inl rk) v : ℝ) + (D U.poly (Sum.inl rl) v : ℝ) = (Dcut : ℝ) := by
            exact_mod_cast hsumD
          rw [hnum, div_self (ne_of_gt hD_pos_r)]
        have hv_comb : toReal v = ta • toReal pl + tb • toReal pk := by
          rw [hv_exp, hpl_eq, hpk_eq]
          ext idx
          simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
            ta, tb]
          have hne : (Dcut : ℝ) ≠ 0 := ne_of_gt hD_pos_r
          have ha_eq : (D U.poly (Sum.inl rk) v : ℝ) = (Dcut : ℝ) - (D U.poly (Sum.inl rl) v : ℝ) := by
            have hnum : (D U.poly (Sum.inl rk) v : ℝ) + (D U.poly (Sum.inl rl) v : ℝ) = (Dcut : ℝ) := by
              exact_mod_cast hsumD
            linarith
          rw [ha_eq]; field_simp [hne]; ring
        rw [hv_comb, pairing_add_right, pairing_smul_right, pairing_smul_right] at htight
        have hlt : ta * pairing (toReal (F.ray r)) (toReal pl) +
            tb * pairing (toReal (F.ray r)) (toReal pk) < (U.poly.h r : ℝ) := by
          rcases hta.eq_or_lt with hta0 | hta_pos
          · have htb1 : tb = 1 := by linarith
            rw [← hta0, htb1]; linarith
          · have h1 := mul_lt_mul_of_pos_left hst_pl hta_pos
            have h2 := mul_le_mul_of_nonneg_left (le_of_lt hst_pk) htb
            calc ta * pairing (toReal (F.ray r)) (toReal pl) +
                  tb * pairing (toReal (F.ray r)) (toReal pk)
                < ta * (U.poly.h r : ℝ) + tb * (U.poly.h r : ℝ) := add_lt_add_of_lt_of_le h1 h2
              _ = (ta + tb) * (U.poly.h r : ℝ) := (add_mul ta tb _).symm
              _ = (U.poly.h r : ℝ) := by rw [htab, one_mul]
        linarith
      · -- `v` is a convex combination of `U.poly.vertex τ'` and `U.poly.vertex τ`:
        have hD1_pos_r : (0 : ℝ) < ((Dcut + 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (0 : ℤ) < Dcut + 1)
        let ta : ℝ := (D U.poly (Sum.inl rk) v : ℝ) / ((Dcut + 1 : ℤ) : ℝ)
        let tb : ℝ := (D U.poly (Sum.inl rl) v : ℝ) / ((Dcut + 1 : ℤ) : ℝ)
        have hta : 0 ≤ ta := div_nonneg (by exact_mod_cast ha) (le_of_lt hD1_pos_r)
        have htb : 0 ≤ tb := div_nonneg (by exact_mod_cast hb) (le_of_lt hD1_pos_r)
        have htab : ta + tb = 1 := by
          dsimp [ta, tb]; rw [← add_div]
          have hnum : (D U.poly (Sum.inl rk) v : ℝ) + (D U.poly (Sum.inl rl) v : ℝ)
              = ((Dcut + 1 : ℤ) : ℝ) := by exact_mod_cast hsumD1
          rw [hnum, div_self (ne_of_gt hD1_pos_r)]
        have hτ_eq : U.poly.vertex τ = p_virt + (Dcut + 1) • el := by
          have h1 : U.poly.vertex τ = pk + A • F.edgeStep ck l := U.poly.vertex_adj_eq ck l
          rw [h1, hA_eq1, heck_l, hpk_eq]
          ext idx; simp; ring
        have hτ'_eq : U.poly.vertex τ' = p_virt + (Dcut + 1) • ek := by
          have h1 : U.poly.vertex τ' = pl + U.poly.edgeLength cl k • F.edgeStep cl k :=
            U.poly.vertex_adj_eq cl k
          rw [h1, hℓ', hecl_k, hpl_eq]
          ext idx; simp; ring
        have hv_comb : toReal v = ta • toReal (U.poly.vertex τ') + tb • toReal (U.poly.vertex τ) := by
          rw [hv_exp, hτ'_eq, hτ_eq]
          ext idx
          simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
            ta, tb]
          have hne : (Dcut : ℝ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hD1_pos_r
          have ha_eq : (D U.poly (Sum.inl rk) v : ℝ) = (Dcut : ℝ) + 1 - (D U.poly (Sum.inl rl) v : ℝ) := by
            have hnum : (D U.poly (Sum.inl rk) v : ℝ) + (D U.poly (Sum.inl rl) v : ℝ)
                = (Dcut : ℝ) + 1 := by exact_mod_cast hsumD1
            linarith
          push_cast
          rw [ha_eq]; field_simp [hne]; ring
        rw [hv_comb, pairing_add_right, pairing_smul_right, pairing_smul_right] at htight
        have hlt : ta * pairing (toReal (F.ray r)) (toReal (U.poly.vertex τ')) +
            tb * pairing (toReal (F.ray r)) (toReal (U.poly.vertex τ)) < (U.poly.h r : ℝ) := by
          rcases hta.eq_or_lt with hta0 | hta_pos
          · have htb1 : tb = 1 := by linarith
            rw [← hta0, htb1]; linarith
          · have h1 := mul_lt_mul_of_pos_left hst_τ' hta_pos
            have h2 := mul_le_mul_of_nonneg_left (le_of_lt hst_τ) htb
            calc ta * pairing (toReal (F.ray r)) (toReal (U.poly.vertex τ')) +
                  tb * pairing (toReal (F.ray r)) (toReal (U.poly.vertex τ))
                < ta * (U.poly.h r : ℝ) + tb * (U.poly.h r : ℝ) := add_lt_add_of_lt_of_le h1 h2
              _ = (ta + tb) * (U.poly.h r : ℝ) := (add_mul ta tb _).symm
              _ = (U.poly.h r : ℝ) := by rw [htab, one_mul]
        linarith
    -- Contradiction: `F.RayIdx = F₀.RayIdx ⊕ {σ' // U.cut σ' = true}` has `card ≥ 4 + 1 = 5 > 4`!
    have hcard_le4 : Fintype.card F.RayIdx ≤ 4 := by
      let f : Fin 4 → F.RayIdx := ![Sum.inl rk, Sum.inl rl, rcut, w]
      have hsurj : Function.Surjective f := fun r => by
        rcases hall_in_4 r with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      simpa using Fintype.card_le_of_surjective f hsurj
    have hcard_ge5 : 5 ≤ Fintype.card F.RayIdx := by
      have hsum : Fintype.card F.RayIdx =
          Fintype.card F₀.RayIdx + Fintype.card {σ' : F₀.ConeIdx // U.cut σ' = true} :=
        Fintype.card_sum
      have hcut_pos : 1 ≤ Fintype.card {σ' : F₀.ConeIdx // U.cut σ' = true} :=
        Fintype.card_pos_iff.mpr ⟨⟨σ, hU⟩⟩
      omega
    omega
  -- Translate `{ek, el}` back to `{e0, e1}`:
  refine ⟨InP.vert U.poly ck, ?_, ?_, ?_⟩
  · fin_cases k
    · exact hpk_ek
    · exact hpk_el
  · fin_cases k
    · exact hpk_el
    · exact hpk_ek
  · fin_cases k
    · exact hfar
    · have heq : pk + e0 + e1 = pk + ek + el := by
        dsimp [ek, el, e0, e1, l, other2]; abel
      rwa [heq]

/-- **Part 2 of Lemma `planar` (`|F₀| ≥ 4`):**
    Boundary targets split on exposed edges; interior targets either exit early on a
    one-sided cut ray with slack `1` or decompose via `CommonFan.weighted_local_criterion`
    on the common refinement `commonFan U V`. -/
theorem planar_ge_four_rays {F₀ : SmoothFanD 2} (hcard : 4 ≤ Fintype.card F₀.RayIdx)
    (U V : OptionalInsertPolygon F₀) (z : Fin 2 → ℤ)
    (hz : toReal z ∈ U.toSet + V.toSet) :
    SplitOpt U V z := by
  let F := commonFan U V
  let M := sumPolytope U V
  have hzM : InP M z := by
    rw [inP_iff, sumPolytope_toSet]; exact hz
  -- 1. Boundary targets split on exposed edges by interval addition:
  by_cases hbdry : ∃ r : F.RayIdx, D M r z = 0
  · obtain ⟨r, hr⟩ := hbdry
    exact boundary_split U V z hzM r hr
  push Not at hbdry
  have hpos : ∀ r : F.RayIdx, 1 ≤ D M r z := fun r => by
    have := hzM r; have := hbdry r; omega
  -- 2. Early exit if any one-sided cut cone has cut slack `1`:
  by_cases hearlyU : ∃ (σ : F₀.ConeIdx) (hU : U.cut σ = true),
      V.cut σ = false ∧ D M (Sum.inr ⟨σ, cut_le_commonCut_left U V σ hU⟩) z = 1
  · obtain ⟨σ, hU, hV, hcut1⟩ := hearlyU
    have ha := hpos (Sum.inl (F₀.coneRays σ 0))
    have hb := hpos (Sum.inl (F₀.coneRays σ 1))
    exact one_sided_cut_early_split U V σ hU hV z ha hb (by
      simp only [M, D, sumPolytope, liftH, hU, hV, Bool.false_eq_true, ↓reduceDIte,
        commonFan, subdivideFan, subRay] at hcut1
      linarith)
  by_cases hearlyV : ∃ (σ : F₀.ConeIdx) (hV : V.cut σ = true),
      U.cut σ = false ∧ D M (Sum.inr ⟨σ, cut_le_commonCut_right U V σ hV⟩) z = 1
  · obtain ⟨σ, hV, hU, hcut1⟩ := hearlyV
    have ha := hpos (Sum.inl (F₀.coneRays σ 0))
    have hb := hpos (Sum.inl (F₀.coneRays σ 1))
    refine (one_sided_cut_early_split V U σ hV hU z ?_ ?_ ?_).flip
    · simpa [M, D, sumPolytope, liftH, commonFan, subdivideFan, subRay, add_comm] using ha
    · simpa [M, D, sumPolytope, liftH, commonFan, subdivideFan, subRay, add_comm] using hb
    · simp only [M, D, sumPolytope, liftH, hU, hV, Bool.false_eq_true, ↓reduceDIte,
        commonFan, subdivideFan, subRay] at hcut1
      linarith
  push Not at hearlyU hearlyV
  -- 3. Both `U`'s fan and `V`'s fan have `≥ 4` rays, so every smooth corner has its unit square:
  have hcardU : 4 ≤ Fintype.card (subdivideFan F₀ U.cut).RayIdx := by
    have hsum : Fintype.card (subdivideFan F₀ U.cut).RayIdx =
        Fintype.card F₀.RayIdx + Fintype.card {σ : F₀.ConeIdx // U.cut σ = true} :=
      Fintype.card_sum
    omega
  have hcardV : 4 ≤ Fintype.card (subdivideFan F₀ V.cut).RayIdx := by
    have hsum : Fintype.card (subdivideFan F₀ V.cut).RayIdx =
        Fintype.card F₀.RayIdx + Fintype.card {σ : F₀.ConeIdx // V.cut σ = true} :=
      Fintype.card_sum
    omega
  -- 4. Set up `CommonFan.weighted_local_criterion` on `F = commonFan U V`:
  let p_amb : F.ConeIdx → Fin 2 → ℝ :=
    fun τ => toReal (U.liftVert (commonCut U V) (cut_le_commonCut_left U V) τ)
  let q_amb : F.ConeIdx → Fin 2 → ℝ :=
    fun τ => toReal (V.liftVert (commonCut U V) (cut_le_commonCut_right U V) τ)
  let v : F.ConeIdx → Fin 2 → Fin 2 → ℤ := fun τ =>
    if U.cut τ.1.1 = V.cut τ.1.1 then F.edgeStep τ else F₀.edgeStep τ.1.1
  have hrank : ∀ τ : F.ConeIdx, CommonFan.RankCondition (fun i => toReal (v τ i)) (fun _ => 1) := by
    intro τ
    apply basis_rank
    dsimp only [v]
    split_ifs
    · exact edgeBasis_real_det_ne_zero F τ
    · exact edgeBasis_real_det_ne_zero F₀ τ.1.1
  -- Helper: check 4 corners of a 2D lattice box in a convex set `K`.
  have hbox_from_4 : ∀ {K : Set (Fin 2 → ℝ)}, Convex ℝ K →
      ∀ (base : Fin 2 → ℤ) (e : Fin 2 → Fin 2 → ℤ),
      toReal base ∈ K → toReal (base + e 0) ∈ K →
      toReal (base + e 1) ∈ K → toReal (base + e 0 + e 1) ∈ K →
      ∀ (b : Fin 2 → ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
        toReal base + ∑ i : Fin 2, b i • toReal (e i) ∈ K := by
    intro K hK base e h00 h10 h01 h11 b hb
    refine translate_latticeBox_subset_of_corners_gen hK (toReal base) e (fun S => ?_) b hb
    have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
      have hsub : S ⊆ ({0, 1} : Finset (Fin 2)) := by
        intro x _; fin_cases x <;> simp
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
    rcases hS with rfl | rfl | rfl | rfl
    · simpa using h00
    · simpa [toReal_add] using h10
    · simpa [toReal_add] using h01
    · have : ∑ i ∈ ({0, 1} : Finset (Fin 2)), toReal (e i) = toReal (e 0) + toReal (e 1) := by
        rw [Finset.sum_pair (by decide)]
      rw [this, ← add_assoc, ← toReal_add, ← toReal_add]
      exact h11
  -- Verify box containment on both `U` and `V` for every refined cone `τ`:
  have hboxes : ∀ τ (b : Fin 2 → ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
      p_amb τ + ∑ i : Fin 2, b i • toReal (v τ i) ∈ U.toSet ∧
      q_amb τ + ∑ i : Fin 2, b i • toReal (v τ i) ∈ V.toSet := by
    intro τ b hb
    rcases τ with ⟨⟨σ, k⟩, hk⟩
    cases hU : U.cut σ <;> cases hV : V.cut σ
    · -- Both uncut: `v = F.edgeStep = F₀.edgeStep = U's edgeStep = V's edgeStep`
      have hcm : commonCut U V σ = false := by simp [commonCut, hU, hV]
      have hv_eq : v ⟨(σ, k), hk⟩ = F₀.edgeStep σ := by
        dsimp [v]; simp only [hU, hV, ↓reduceIte]
        ext j m; exact congrFun (subdivideFan_edgeStep_uncut F₀ (commonCut U V) ⟨(σ, k), hk⟩ hcm j) m
      let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
      let cV : (subdivideFan F₀ V.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
      have heU : (subdivideFan F₀ U.cut).edgeStep cU = F₀.edgeStep σ := by
        ext j m; exact congrFun (subdivideFan_edgeStep_uncut F₀ U.cut cU hU j) m
      have heV : (subdivideFan F₀ V.cut).edgeStep cV = F₀.edgeStep σ := by
        ext j m; exact congrFun (subdivideFan_edgeStep_uncut F₀ V.cut cV hV j) m
      rw [hv_eq]
      constructor
      · simp only [p_amb, liftVert, hU, Bool.false_eq_true, ↓reduceDIte]
        exact hbox_from_4 U.poly.convex_toSet (U.poly.vertex cU) (F₀.edgeStep σ)
          (U.poly.vertex_mem cU)
          (by rw [← heU]; exact U.poly.first_step_mem cU 0)
          (by rw [← heU]; exact U.poly.first_step_mem cU 1)
          (by rw [← heU]; exact inP_iff.mp (unit_square_of_four_rays hcardU U.poly cU)) b hb
      · simp only [q_amb, liftVert, hV, Bool.false_eq_true, ↓reduceDIte]
        exact hbox_from_4 V.poly.convex_toSet (V.poly.vertex cV) (F₀.edgeStep σ)
          (V.poly.vertex_mem cV)
          (by rw [← heV]; exact V.poly.first_step_mem cV 0)
          (by rw [← heV]; exact V.poly.first_step_mem cV 1)
          (by rw [← heV]; exact inP_iff.mp (unit_square_of_four_rays hcardV V.poly cV)) b hb
    · -- Only `V` cuts `σ`: `v = F₀.edgeStep σ`; unit square on `U`, `one_sided_cut_square` on `V`
      have hv_eq : v ⟨(σ, k), hk⟩ = F₀.edgeStep σ := by
        dsimp [v]; rw [hU, hV]; simp
      let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
      have heU : (subdivideFan F₀ U.cut).edgeStep cU = F₀.edgeStep σ := by
        ext j m; exact congrFun (subdivideFan_edgeStep_uncut F₀ U.cut cU hU j) m
      obtain ⟨h00, h10, h01, h11⟩ := one_sided_cut_square hcard V σ hV k
      rw [hv_eq]
      constructor
      · simp only [p_amb, liftVert, hU, Bool.false_eq_true, ↓reduceDIte]
        exact hbox_from_4 U.poly.convex_toSet (U.poly.vertex cU) (F₀.edgeStep σ)
          (U.poly.vertex_mem cU)
          (by rw [← heU]; exact U.poly.first_step_mem cU 0)
          (by rw [← heU]; exact U.poly.first_step_mem cU 1)
          (by rw [← heU]; exact inP_iff.mp (unit_square_of_four_rays hcardU U.poly cU)) b hb
      · simp only [q_amb, liftVert, hV, ↓reduceDIte]
        exact hbox_from_4 V.poly.convex_toSet _ (F₀.edgeStep σ)
          (inP_iff.mp h00) (inP_iff.mp h10) (inP_iff.mp h01) (inP_iff.mp h11) b hb
    · -- Only `U` cuts `σ`: `v = F₀.edgeStep σ`; `one_sided_cut_square` on `U`, unit square on `V`
      have hv_eq : v ⟨(σ, k), hk⟩ = F₀.edgeStep σ := by
        dsimp [v]; rw [hU, hV]; simp
      let cV : (subdivideFan F₀ V.cut).ConeIdx := ⟨(σ, 0), fun _ => rfl⟩
      have heV : (subdivideFan F₀ V.cut).edgeStep cV = F₀.edgeStep σ := by
        ext j m; exact congrFun (subdivideFan_edgeStep_uncut F₀ V.cut cV hV j) m
      obtain ⟨h00, h10, h01, h11⟩ := one_sided_cut_square hcard U σ hU k
      rw [hv_eq]
      constructor
      · simp only [p_amb, liftVert, hU, ↓reduceDIte]
        exact hbox_from_4 U.poly.convex_toSet _ (F₀.edgeStep σ)
          (inP_iff.mp h00) (inP_iff.mp h10) (inP_iff.mp h01) (inP_iff.mp h11) b hb
      · simp only [q_amb, liftVert, hV, Bool.false_eq_true, ↓reduceDIte]
        exact hbox_from_4 V.poly.convex_toSet (V.poly.vertex cV) (F₀.edgeStep σ)
          (V.poly.vertex_mem cV)
          (by rw [← heV]; exact V.poly.first_step_mem cV 0)
          (by rw [← heV]; exact V.poly.first_step_mem cV 1)
          (by rw [← heV]; exact inP_iff.mp (unit_square_of_four_rays hcardV V.poly cV)) b hb
    · -- Both cut `σ`: `v = F.edgeStep = U's edgeStep = V's edgeStep`
      have hcm : commonCut U V σ = true := by simp [commonCut, hU]
      let cU : (subdivideFan F₀ U.cut).ConeIdx := ⟨(σ, k), fun hf => by rw [hU] at hf; contradiction⟩
      let cV : (subdivideFan F₀ V.cut).ConeIdx := ⟨(σ, k), fun hf => by rw [hV] at hf; contradiction⟩
      have hv_eq : v ⟨(σ, k), hk⟩ = F.edgeStep ⟨(σ, k), hk⟩ := by
        dsimp [v]; simp only [hU, hV, ↓reduceIte]
      have heU : F.edgeStep ⟨(σ, k), hk⟩ = (subdivideFan F₀ U.cut).edgeStep cU := by
        ext j m
        rcases fin2_eq_or k j with hj | hj
        · rw [hj]
          change (subdivideFan F₀ (commonCut U V)).edgeStep ⟨(σ, k), hk⟩ k m
            = (subdivideFan F₀ U.cut).edgeStep cU k m
          rw [subdivideFan_edgeStep_cut_keep F₀ (commonCut U V) ⟨(σ, k), hk⟩ hcm,
              subdivideFan_edgeStep_cut_keep F₀ U.cut cU hU]
        · rw [hj]
          change (subdivideFan F₀ (commonCut U V)).edgeStep ⟨(σ, k), hk⟩ (other2 k) m
            = (subdivideFan F₀ U.cut).edgeStep cU (other2 k) m
          rw [subdivideFan_edgeStep_cut_sum F₀ (commonCut U V) ⟨(σ, k), hk⟩ hcm,
              subdivideFan_edgeStep_cut_sum F₀ U.cut cU hU]
      have heV : F.edgeStep ⟨(σ, k), hk⟩ = (subdivideFan F₀ V.cut).edgeStep cV := by
        ext j m
        rcases fin2_eq_or k j with hj | hj
        · rw [hj]
          change (subdivideFan F₀ (commonCut U V)).edgeStep ⟨(σ, k), hk⟩ k m
            = (subdivideFan F₀ V.cut).edgeStep cV k m
          rw [subdivideFan_edgeStep_cut_keep F₀ (commonCut U V) ⟨(σ, k), hk⟩ hcm,
              subdivideFan_edgeStep_cut_keep F₀ V.cut cV hV]
        · rw [hj]
          change (subdivideFan F₀ (commonCut U V)).edgeStep ⟨(σ, k), hk⟩ (other2 k) m
            = (subdivideFan F₀ V.cut).edgeStep cV (other2 k) m
          rw [subdivideFan_edgeStep_cut_sum F₀ (commonCut U V) ⟨(σ, k), hk⟩ hcm,
              subdivideFan_edgeStep_cut_sum F₀ V.cut cV hV]
      rw [hv_eq]
      constructor
      · simp only [p_amb, liftVert, hU, ↓reduceDIte]
        rw [heU]
        exact hbox_from_4 U.poly.convex_toSet (U.poly.vertex cU) ((subdivideFan F₀ U.cut).edgeStep cU)
          (U.poly.vertex_mem cU)
          (U.poly.first_step_mem cU 0)
          (U.poly.first_step_mem cU 1)
          (inP_iff.mp (unit_square_of_four_rays hcardU U.poly cU)) b hb
      · simp only [q_amb, liftVert, hV, ↓reduceDIte]
        rw [heV]
        exact hbox_from_4 V.poly.convex_toSet (V.poly.vertex cV) ((subdivideFan F₀ V.cut).edgeStep cV)
          (V.poly.vertex_mem cV)
          (V.poly.first_step_mem cV 0)
          (V.poly.first_step_mem cV 1)
          (inP_iff.mp (unit_square_of_four_rays hcardV V.poly cV)) b hb
  -- Verify the depth inequality on every cone `τ` and ray `j` of `F`:
  have hdepth : ∀ τ (j : Fin 2),
      -pairing (toReal (F.ray (F.coneRays τ j))) (∑ i : Fin 2, (1 : ℝ) • toReal (v τ i))
        ≤ pairing (toReal (F.ray (F.coneRays τ j))) (p_amb τ)
          + pairing (toReal (F.ray (F.coneRays τ j))) (q_amb τ)
          - pairing (toReal (F.ray (F.coneRays τ j))) (toReal z) := by
    intro τ j
    have hvsum : ∑ i : Fin 2, (1 : ℝ) • toReal (v τ i) = toReal (v τ 0 + v τ 1) := by
      simp [Fin.sum_univ_two, toReal_add]
    rw [hvsum, pairing_toReal, pairing_toReal, pairing_toReal, pairing_toReal]
    have hpq : intPairing (F.ray (F.coneRays τ j))
          (U.liftVert (commonCut U V) (cut_le_commonCut_left U V) τ) +
        intPairing (F.ray (F.coneRays τ j))
          (V.liftVert (commonCut U V) (cut_le_commonCut_right U V) τ) -
        intPairing (F.ray (F.coneRays τ j)) z = D M (F.coneRays τ j) z := by
      rw [U.liftH_tight, V.liftH_tight]; rfl
    suffices hint : -intPairing (F.ray (F.coneRays τ j)) (v τ 0 + v τ 1)
        ≤ D M (F.coneRays τ j) z by
      have hcast : ((-intPairing (F.ray (F.coneRays τ j)) (v τ 0 + v τ 1) : ℤ) : ℝ)
          ≤ ((D M (F.coneRays τ j) z : ℤ) : ℝ) := by exact_mod_cast hint
      have hpq_r : ((intPairing (F.ray (F.coneRays τ j))
            (U.liftVert (commonCut U V) (cut_le_commonCut_left U V) τ) +
          intPairing (F.ray (F.coneRays τ j))
            (V.liftVert (commonCut U V) (cut_le_commonCut_right U V) τ) -
          intPairing (F.ray (F.coneRays τ j)) z : ℤ) : ℝ)
          = ((D M (F.coneRays τ j) z : ℤ) : ℝ) := by exact_mod_cast hpq
      push_cast at hcast hpq_r
      linarith
    by_cases heq : U.cut τ.1.1 = V.cut τ.1.1
    · have hv_eq : v τ = F.edgeStep τ := by
        dsimp [v]; simp only [heq, ↓reduceIte]
      rw [hv_eq, intPairing_add_right, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      have h1 := hpos (F.coneRays τ j)
      fin_cases j <;> simp at h1 ⊢ <;> omega
    · rcases τ with ⟨⟨σ, k⟩, hk⟩
      have hv_eq : v ⟨(σ, k), hk⟩ = F₀.edgeStep σ := by
        dsimp [v]; simp only [heq, ↓reduceIte]
      have hcm : commonCut U V σ = true := by
        cases hU : U.cut σ <;> cases hV : V.cut σ <;> simp_all [commonCut]
      rw [hv_eq]
      by_cases hjk : j = k
      · -- Original ray `inl (F₀.coneRays σ k)`: cost is `1 ≤ D M _ z`
        have hray : F.coneRays ⟨(σ, k), hk⟩ j = Sum.inl (F₀.coneRays σ j) := by
          simp [F, commonFan, subdivideFan, subConeRays, hcm, hjk]
        have h1 := hpos (F.coneRays ⟨(σ, k), hk⟩ j)
        rw [hray]
        change -intPairing (F₀.ray (F₀.coneRays σ j)) (F₀.edgeStep σ 0 + F₀.edgeStep σ 1) ≤ _
        rw [intPairing_add_right, F₀.intPairing_coneRay_edgeStep, F₀.intPairing_coneRay_edgeStep]
        rw [hray] at h1
        fin_cases j <;> simp at h1 ⊢ <;> omega
      · -- Inserted cut ray `inr ⟨σ, hcm⟩`: cost is `2 ≤ D M _ z` (since `≠ 1` by `hearlyU`/`hearlyV`)
        have hray : F.coneRays ⟨(σ, k), hk⟩ j = Sum.inr ⟨σ, hcm⟩ := by
          simp [F, commonFan, subdivideFan, subConeRays, hcm, hjk]
        have h1 := hpos (Sum.inr ⟨σ, hcm⟩)
        have hne1 : D M (Sum.inr ⟨σ, hcm⟩) z ≠ 1 := by
          cases hU : U.cut σ <;> cases hV : V.cut σ
          · exact absurd (hU.trans hV.symm) heq
          · exact hearlyV σ hV hU
          · exact hearlyU σ hU hV
          · exact absurd (hU.trans hV.symm) heq
        rw [hray]
        change -intPairing (F₀.ray (F₀.coneRays σ 0) + F₀.ray (F₀.coneRays σ 1))
          (F₀.edgeStep σ 0 + F₀.edgeStep σ 1) ≤ _
        rw [intPairing_add_left, intPairing_add_right, intPairing_add_right,
          F₀.intPairing_coneRay_edgeStep, F₀.intPairing_coneRay_edgeStep,
          F₀.intPairing_coneRay_edgeStep, F₀.intPairing_coneRay_edgeStep]
        omega
  -- Invoke `CommonFan.weighted_local_criterion` at `x = 0`:
  have hlocal := weighted_local_criterion U.toSet V.toSet U.poly.convex_toSet V.poly.convex_toSet
    (toReal z) p_amb q_amb (fun τ j => toReal (F.ray (F.coneRays τ j))) F.complete
    v (fun _ _ => 1) (fun _ _ => zero_le_one) hrank hboxes hdepth 0
  obtain ⟨m, y, hyU, hyV, hm⟩ := hlocal
  have hy_eq : y = toReal (-m) := by
    rw [toReal_neg]
    ext k
    have hk := congrFun hm k
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hk ⊢
    linarith
  refine ⟨-m, z - (-m), by rwa [← hy_eq], ?_, by abel⟩
  rw [toReal_sub, ← hy_eq]
  exact hyV

end FourOrMoreRays

/-! ### 5. Main Theorem — Lemma `planar` (Appendix A.4) -/

/-- **Lemma `planar` (Appendix A.4 of `Oda_4D_Simplified.tex`):**
    Let `U, V` be lattice polygons whose normal fans are obtained from a common smooth
    complete 2D fan `F₀` by optionally inserting the sum of the two primitive boundary
    generators in each 2-cone. Then `(U + V) ∩ ℤ² = (U ∩ ℤ²) + (V ∩ ℤ²)`. -/
theorem planar {F₀ : SmoothFanD 2} (U V : OptionalInsertPolygon F₀) (z : Fin 2 → ℤ) :
    toReal z ∈ U.toSet + V.toSet ↔
      ∃ p q : Fin 2 → ℤ, toReal p ∈ U.toSet ∧ toReal q ∈ V.toSet ∧ p + q = z := by
  constructor
  · intro hz
    have hge3 := fan2d_card_ge_three F₀
    by_cases h3 : Fintype.card F₀.RayIdx = 3
    · exact planar_three_rays h3 U V z hz
    · exact planar_ge_four_rays (by omega) U V z hz
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨toReal p, hp, toReal q, hq, (toReal_add p q).symm⟩

end Oda4D
