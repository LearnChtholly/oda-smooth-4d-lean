/-
  Verify4D.lean
  Axiom audit (`#print axioms`) for all major theorems in `Oda4D`, plus a concrete
  non-vacuity witness constructing the standard 4-simplex `Δ_4 : SmoothPolytopeD fanDelta4`
  and applying `Oda4D.oda_4d_common_fan` to it.
-/
import Oda4D

/-! ### 1. Axiom Audit of All Major Theorems -/

#print axioms Oda4D.oda_4d_common_fan
#print axioms Oda4D.oda_4d_common_fan_set_eq
#print axioms Oda4D.oda_4d_common_fan_int_set_eq
#print axioms Oda4D.smooth_4d_idp
#print axioms Oda4D.smooth_4d_idp_dilate
#print axioms Oda4D.oda_4d_common_fan_list
#print axioms Oda4D.SmoothPolytopeD.add_toSet_eq
#print axioms Oda4D.SmoothPolytopeD.smul_toSet_eq
#print axioms Oda4D.box_criterion_chart
#print axioms Oda4D.depth_zero_split_4d
#print axioms Oda4D.two_planes_split_4d
#print axioms Oda4D.narrow_sum_two_split_4d
#print axioms Oda4D.narrow_simplex_middle_split_4d
#print axioms Oda4D.planar
#print axioms Oda4D.several_height_criteria
#print axioms Oda4D.two_layer_group_criterion
#print axioms Oda4D.two_prescribed_masses
#print axioms Oda4D.unmarked_vertex_box_or_split
#print axioms Oda4D.marked_tetrahedron_box_or_split
#print axioms Oda4D.complementary_marks_box_or_split
#print axioms Oda4D.TriConfig.single_mark_positive_box_or_split
#print axioms Oda4D.TriConfig.single_mark_zero_box_or_split

/-! ### 2. Concrete Non-Vacuity Witness: The Standard 4-Simplex `Δ_4` -/

namespace Verify4D

open scoped BigOperators Matrix
open Oda4D CommonFan

/-- Outer normal rays of the standard 4-simplex `Δ_4`:
    rays `0..3` are `-e_0, -e_1, -e_2, -e_3` and ray `4` is `(1, 1, 1, 1)`. -/
def delta4Ray (i : Fin 5) : Fin 4 → ℤ :=
  if i = 4 then fun _ => 1 else fun k => if k.val = i.val then -1 else 0

/-- Vertices of the standard 4-simplex `Δ_4`:
    cone `σ = 4` is the origin `0`, and cone `σ = k < 4` is the standard basis vector `e_k`. -/
def delta4Vert (σ : Fin 5) : Fin 4 → ℤ :=
  if σ = 4 then fun _ => 0 else fun k => if k.val = σ.val then 1 else 0

private lemma det_abs_one_fin4 {M : Matrix (Fin 4) (Fin 4) ℤ}
    (h : |M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2
        - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1
        + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1
        - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2
        + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0
        - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0
        + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1
        - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0
        + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0
        - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1
        + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0
        - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0| = 1) :
    |M.det| = 1 := by
  have hdet : M.det =
      M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2
      - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1
      + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1
      - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2
      + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0
      - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0
      + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1
      - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0
      + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0
      - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1
      + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0
      - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three]
    have hfin : (Fin.succ (0 : Fin 3) = (1 : Fin 4)) ∧
        (Fin.succ (1 : Fin 3) = (2 : Fin 4)) ∧
        (Fin.succ (2 : Fin 3) = (3 : Fin 4)) ∧
        ((0 : Fin 4).succAbove 0 = 1) ∧ ((0 : Fin 4).succAbove 1 = 2) ∧ ((0 : Fin 4).succAbove 2 = 3) ∧
        ((1 : Fin 4).succAbove 0 = 0) ∧ ((1 : Fin 4).succAbove 1 = 2) ∧ ((1 : Fin 4).succAbove 2 = 3) ∧
        ((2 : Fin 4).succAbove 0 = 0) ∧ ((2 : Fin 4).succAbove 1 = 1) ∧ ((2 : Fin 4).succAbove 2 = 3) ∧
        ((3 : Fin 4).succAbove 0 = 0) ∧ ((3 : Fin 4).succAbove 1 = 1) ∧ ((3 : Fin 4).succAbove 2 = 2) ∧
        ((0 : Fin 4).val = 0) ∧ ((1 : Fin 4).val = 1) ∧ ((2 : Fin 4).val = 2) ∧ ((3 : Fin 4).val = 3) := by
      decide
    simp only [hfin]
    ring
  rw [hdet]; exact h

private lemma neg_unimodInv_col_eq {M : Matrix (Fin 4) (Fin 4) ℤ} (hdet : |M.det| = 1)
    (j : Fin 4) (v : Fin 4 → ℤ)
    (hrow : ∀ a : Fin 4, ∑ b : Fin 4, M a b * v b = if a = j then -1 else 0) :
    (fun k => -(unimodInv M k j)) = v := by
  have hmul := unimodInv_mul hdet
  ext k
  calc -(unimodInv M k j)
      = ∑ a : Fin 4, unimodInv M k a * (if a = j then -1 else 0) := by simp
    _ = ∑ a : Fin 4, unimodInv M k a * (∑ b : Fin 4, M a b * v b) :=
        Finset.sum_congr rfl fun a _ => by rw [hrow a]
    _ = ∑ b : Fin 4, (∑ a : Fin 4, unimodInv M k a * M a b) * v b := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    _ = ∑ b : Fin 4, (if k = b then (1 : ℤ) else 0) * v b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hkb := congrFun (congrFun hmul k) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * v b) hkb
    _ = v k := by simp

private lemma delta4_cone_unimod (σ : Fin 5) :
    |(Matrix.of (fun j k : Fin 4 => delta4Ray (σ.succAbove j) k)).det| = 1 := by
  fin_cases σ <;> exact det_abs_one_fin4 (by decide)

/-- The complete smooth normal fan of the standard 4-simplex `Δ_4` (i.e., `ℙ⁴`). -/
def fanDelta4 : SmoothFanD 4 where
  RayIdx := Fin 5
  ConeIdx := Fin 5
  ray := delta4Ray
  coneRays σ j := σ.succAbove j
  cone_unimod := delta4_cone_unimod
  complete w := by
    obtain ⟨k₀, _, hk₀_max⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
    by_cases hpos : 0 ≤ w k₀
    · -- Cone omitting `k₀.castSucc`: rays are `-e_m` (`m ≠ k₀`) and `(1, 1, 1, 1)`.
      refine ⟨k₀.castSucc, fun j =>
          if h : (k₀.castSucc.succAbove j).val < 4 then
            w k₀ - w ⟨(k₀.castSucc.succAbove j).val, h⟩
          else w k₀, ?_, ?_⟩
      · intro j
        dsimp only
        split_ifs with hlt
        · exact sub_nonneg.mpr (hk₀_max _ (Finset.mem_univ _))
        · exact hpos
      · ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal]
        have hj3 : k₀.castSucc.succAbove (3 : Fin 4) = 4 := by
          fin_cases k₀ <;> decide
        have hsum_split : ∀ f : Fin 4 → ℝ,
            ∑ j : Fin 4, f j = f 3 + ∑ j ∈ Finset.univ.erase (3 : Fin 4), f j :=
          fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 3)).symm
        rw [hsum_split]
        have hterm3 : (if h : (k₀.castSucc.succAbove (3 : Fin 4)).val < 4 then
              w k₀ - w ⟨(k₀.castSucc.succAbove (3 : Fin 4)).val, h⟩ else w k₀) *
            (delta4Ray (k₀.castSucc.succAbove (3 : Fin 4)) k : ℝ) = w k₀ := by
          rw [hj3]; simp [delta4Ray]
        rw [hterm3]
        have hne4 : ∀ j ∈ Finset.univ.erase (3 : Fin 4), k₀.castSucc.succAbove j ≠ 4 := fun j hj => by
          intro h4
          have : j = 3 := Fin.succAbove_right_injective (h4.trans hj3.symm)
          exact (Finset.mem_erase.mp hj).1 this
        by_cases hkk₀ : k = k₀
        · subst hkk₀
          have hrest0 : ∑ j ∈ Finset.univ.erase (3 : Fin 4),
              (if h : (k.castSucc.succAbove j).val < 4 then
                w k - w ⟨(k.castSucc.succAbove j).val, h⟩ else w k) *
              (delta4Ray (k.castSucc.succAbove j) k : ℝ) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have h4 := hne4 j hj
              have hnek : (k.castSucc.succAbove j).val ≠ k.val := fun heq =>
                Fin.succAbove_ne k.castSucc j (Fin.ext heq)
              simp [delta4Ray, h4, hnek.symm]
          rw [hrest0, add_zero]
        · obtain ⟨j_k, hj_k⟩ := Fin.exists_succAbove_eq
            (show k.castSucc ≠ k₀.castSucc from fun h => hkk₀ (Fin.castSucc_injective 4 h))
          have hj_k_ne3 : j_k ≠ 3 := by
            intro h3; rw [h3, hj3] at hj_k
            have := congrArg Fin.val hj_k; simp at this; omega
          have hmem_jk : j_k ∈ Finset.univ.erase (3 : Fin 4) :=
            Finset.mem_erase.mpr ⟨hj_k_ne3, Finset.mem_univ j_k⟩
          rw [← Finset.add_sum_erase _ _ hmem_jk]
          have hrest0 : ∑ j ∈ (Finset.univ.erase (3 : Fin 4)).erase j_k,
              (if h : (k₀.castSucc.succAbove j).val < 4 then
                w k₀ - w ⟨(k₀.castSucc.succAbove j).val, h⟩ else w k₀) *
              (delta4Ray (k₀.castSucc.succAbove j) k : ℝ) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hj_ne_jk := (Finset.mem_erase.mp hj).1
              have h4 := hne4 j (Finset.mem_erase.mp hj).2
              have hnek : k.val ≠ (k₀.castSucc.succAbove j).val := fun heq =>
                hj_ne_jk (Fin.succAbove_right_injective (by
                  rw [hj_k]; exact Fin.ext heq.symm))
              simp [delta4Ray, h4, hnek]
          rw [hrest0, add_zero]
          have h4_jk := hne4 j_k hmem_jk
          have hval_jk : (k₀.castSucc.succAbove j_k).val = k.val := by rw [hj_k]; rfl
          have hlt_jk : (k₀.castSucc.succAbove j_k).val < 4 := hval_jk ▸ k.isLt
          rw [dite_eq_left hlt_jk]
          simp only [delta4Ray, h4_jk, ↓reduceIte, hval_jk, Fin.eta, Int.cast_neg, Int.cast_one]
          ring
    · -- All `w k ≤ 0`: use cone `σ = 4` (rays `-e_0, -e_1, -e_2, -e_3`).
      refine ⟨4, fun j => -w j, fun j => by linarith [hk₀_max j (Finset.mem_univ j)], ?_⟩
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal]
      have hterm : ∀ j : Fin 4, (-w j) * (delta4Ray ((4 : Fin 5).succAbove j) k : ℝ)
          = if j = k then w k else 0 := fun j => by
        have hne4 : (4 : Fin 5).succAbove j ≠ 4 := Fin.succAbove_ne 4 j
        have hval : ((4 : Fin 5).succAbove j).val = j.val := by fin_cases j <;> decide
        by_cases hjk : j = k
        · subst hjk; simp [delta4Ray, hne4, hval]
        · have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
          simp [delta4Ray, hne4, hval, hjk, hne]
      rw [Finset.sum_congr rfl fun j _ => hterm j]; simp
  ray_in_cone i := by fin_cases i <;> decide
  adj σ j := σ.succAbove j
  adj_shares σ j l hlj := by
    have hne : σ.succAbove l ≠ σ.succAbove j := fun h => hlj (Fin.succAbove_right_injective h)
    exact Fin.exists_succAbove_eq hne
  adj_not_mem σ j m := Fin.succAbove_ne (σ.succAbove j) m
  adj_opp_pairing σ j := by
    obtain ⟨opp, hopp⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne σ j).symm
    refine ⟨opp, fun l hl => Fin.succAbove_ne σ l (hl.trans hopp), ?_⟩
    rw [hopp]
    let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun a b => delta4Ray (σ.succAbove a) b)
    let v : Fin 4 → ℤ := delta4Vert (σ.succAbove j) - delta4Vert σ
    have hcol : (fun k => -(unimodInv M k j)) = v :=
      neg_unimodInv_col_eq (delta4_cone_unimod σ) j v fun a => by
        fin_cases σ <;> fin_cases j <;> fin_cases a <;> decide
    rw [hcol]
    fin_cases σ <;> fin_cases j <;> decide

/-- Support values of `Δ_4`: `h 4 = 1` and `h i = 0` for `i < 4`. -/
def delta4H (i : Fin 5) : ℤ :=
  if i = 4 then 1 else 0

/-- The standard unit 4-simplex `Δ_4 = {x ∈ ℝ⁴ | x ≥ 0, ∑ x ≤ 1}` as a `SmoothPolytopeD fanDelta4`. -/
def unitSimplex4 : SmoothPolytopeD fanDelta4 where
  h := delta4H
  vertex := delta4Vert
  vertex_le σ i := by fin_cases σ <;> fin_cases i <;> decide
  vertex_tight σ j := by fin_cases σ <;> fin_cases j <;> decide
  vertex_strict σ i hi := by
    have heq : (i : Fin 5) = σ := by
      by_contra hne
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      exact hi j hj
    subst heq
    fin_cases i <;> decide

/-- Non-vacuity check: applying `Oda4D.oda_4d_common_fan` to `Δ_4 + Δ_4`. -/
example (z : Fin 4 → ℤ) (hz : toReal z ∈ (unitSimplex4.add unitSimplex4).toSet) :
    ∃ p q : Fin 4 → ℤ, toReal p ∈ unitSimplex4.toSet ∧ toReal q ∈ unitSimplex4.toSet ∧ p + q = z :=
  oda_4d_common_fan unitSimplex4 unitSimplex4 z hz

/-- Non-vacuity check: applying `Oda4D.smooth_4d_idp` to `3 • Δ_4`. -/
example (z : Fin 4 → ℤ) (hz : toReal z ∈ (unitSimplex4.smul 3 (by decide)).toSet) :
    ∃ ps : Fin 3 → Fin 4 → ℤ, (∀ i, toReal (ps i) ∈ unitSimplex4.toSet) ∧ ∑ i, ps i = z :=
  smooth_4d_idp unitSimplex4 3 (by decide) z hz

end Verify4D
