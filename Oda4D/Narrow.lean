/-
  Oda4D/Narrow.lean
  Formalization of Proposition 4.1(1) (`narrow_sum_two_split_4d`) and Appendices A.1–A.3
  of `Oda_4D_Simplified.tex`:
  1. `NarrowSumTwo` and the width-2 opposite-face codimension `≥ 2` trigger
     (`narrow_sum_two_of_width_two_codim_ge_two`).
  2. Case `f = 0` (`|M| = 5`, `s = 4`): reduces to `TwoPlanes4D` (`two_planes_split_4d`).
  3. Appendix A.2, Lemma `identity` (`facet_identity`): facet identity
     `g + B_L - y_I = ∑_{h ∈ R} h` (`B_P = 1`, `0 < B_Q < C`, `B_{P+Q} = 1 + B_Q`),
     fiber minima `min_{L_a} g = max 0 (a_I - B_L)`, and pure-fiber vanishing for `|R| ≥ 2`.
  4. Appendix A.3, fiber dimension `f = 1` (`|M| = 4`, `s = 3`): integral splitting and
     1D interval addition.
  5. Appendix A.3, fiber dimension `f = 2` (`|M| = 3`, `s = 2`): pure fiber fans, common
     smooth 2D fan `Σ₀`, `OptionalInsertPolygon Σ₀` for all integral fibers, and reduction
     to `Oda4D.planar`.
  6. Master theorems `narrow_sum_two_split_4d`, `narrow_sum_two_split_4d_right`, and
     `width_two_codim_ge_two_split_4d`.
-/
import Oda4D.Defs
import Oda4D.Geometry
import Oda4D.LinkFan4D
import Oda4D.Planar
import Oda4D.Combinatorics
import Oda4D.Criteria

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  mem_convexHull_range_iff_exists_weights)

/-! ### 1. Definition of `NarrowSumTwo`, Width-2 Trigger, and Basic Mass-Sum Identities -/

/-- Proposition 4.1(1) hypothesis: at least three distinct primitive facet slacks on `P`
    have constant sum `2`. -/
def NarrowSumTwo {F : SmoothFanD 4} (P : SmoothPolytopeD F) : Prop :=
  ∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2

/-- **Appendix A.1 trigger:** If `P` has a facet `r0` of width `2` whose opposite face
    (`D P r0 = 2`) is contained in at least two distinct facets `r1 ≠ r2` (codimension `≥ 2`),
    then `NarrowSumTwo P` holds. -/
theorem narrow_sum_two_of_width_two_codim_ge_two {F : SmoothFanD 4} (P : SmoothPolytopeD F)
    (r0 : F.RayIdx)
    (hmax : ∀ σ : F.ConeIdx, D P r0 (P.vertex σ) ≤ 2)
    (hreach : ∃ σ : F.ConeIdx, D P r0 (P.vertex σ) = 2)
    (hcodim : ∃ r1 r2 : F.RayIdx, r1 ≠ r2 ∧
      ∀ σ : F.ConeIdx, D P r0 (P.vertex σ) = 2 →
        D P r1 (P.vertex σ) = 0 ∧ D P r2 (P.vertex σ) = 0) :
    NarrowSumTwo P := by
  classical
  obtain ⟨σ, hσ⟩ := hreach
  obtain ⟨r1, r2, hr12, hr_vanish⟩ := hcodim
  -- For every `j : Fin 4`, `c j = E F r0 (F.edgeStep σ j) ∈ {0, 1}`.
  let c : Fin 4 → ℤ := fun j => E F r0 (F.edgeStep σ j)
  have hc01 : ∀ j : Fin 4, c j = 0 ∨ c j = 1 := by
    intro j
    have hstep : D P r0 (P.vertex (F.adj σ j)) = 2 - P.edgeLength σ j * c j := by
      rw [P.vertex_adj_eq σ j, D_add, E_smul, hσ]
    have hnonneg : 0 ≤ D P r0 (P.vertex (F.adj σ j)) := InP.vert P (F.adj σ j) r0
    have hle2 : D P r0 (P.vertex (F.adj σ j)) ≤ 2 := hmax (F.adj σ j)
    have hlen : 1 ≤ P.edgeLength σ j := P.edgeLength_pos σ j
    have hc_ge0 : 0 ≤ c j := by nlinarith
    rcases eq_or_lt_of_le hc_ge0 with hc0 | hc_pos
    · left; exact hc0.symm
    · right
      have hmul_pos : 1 ≤ P.edgeLength σ j * c j := by nlinarith
      rcases (show D P r0 (P.vertex (F.adj σ j)) = 0 ∨ D P r0 (P.vertex (F.adj σ j)) = 1 by
        omega) with h0 | h1
      · have hopp : r0 = oppRay F σ j :=
          eq_oppRay_of_tight_adj (by omega : 0 < D P r0 (P.vertex σ)) h0
        simpa [c, hopp] using E_oppRay_edgeStep F σ j
      · nlinarith
  let T : Finset (Fin 4) := Finset.univ.filter fun j => c j = 1
  let M : Finset F.RayIdx := insert r0 (T.image (F.coneRays σ))
  have hr0_not_img : r0 ∉ T.image (F.coneRays σ) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have h0 := D_tight P σ j
    rw [hj, hσ] at h0
    omega
  -- Both `r1` and `r2` are cone rays of `σ` lying in `T`.
  have hr_in_T : ∀ r : F.RayIdx,
      (∀ τ : F.ConeIdx, D P r0 (P.vertex τ) = 2 → D P r (P.vertex τ) = 0) →
      ∃ j ∈ T, F.coneRays σ j = r := by
    intro r hr
    have h0 : D P r (P.vertex σ) = 0 := hr σ hσ
    obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero h0
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj⟩
    rcases hc01 j with hc0 | hc1
    · exfalso
      have hadj2 : D P r0 (P.vertex (F.adj σ j)) = 2 := by
        rw [P.vertex_adj_eq σ j, D_add, E_smul, hσ]
        change 2 - P.edgeLength σ j * c j = 2
        rw [hc0, mul_zero, sub_zero]
      have hrv0 : D P r (P.vertex (F.adj σ j)) = 0 := hr (F.adj σ j) hadj2
      have hlen : 1 ≤ P.edgeLength σ j := P.edgeLength_pos σ j
      have hrv_eq : D P r (P.vertex (F.adj σ j)) = P.edgeLength σ j := by
        rw [← hj]; rfl
      omega
    · exact hc1
  obtain ⟨j1, hj1T, hj1⟩ := hr_in_T r1 fun τ hτ => (hr_vanish τ hτ).1
  obtain ⟨j2, hj2T, hj2⟩ := hr_in_T r2 fun τ hτ => (hr_vanish τ hτ).2
  have hj12 : j1 ≠ j2 := fun heq => hr12 (hj1.symm.trans ((congrArg (F.coneRays σ) heq).trans hj2))
  have hT_card : 2 ≤ T.card := by
    have hsub : ({j1, j2} : Finset (Fin 4)) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hj1T
      · rwa [Finset.mem_singleton.mp hx']
    have hpair : ({j1, j2} : Finset (Fin 4)).card = 2 := Finset.card_pair hj12
    exact hpair ▸ Finset.card_le_card hsub
  refine ⟨M, ?_, fun x => ?_⟩
  · rw [Finset.card_insert_of_notMem hr0_not_img,
      Finset.card_image_of_injective T (F.coneRays_injective σ)]
    omega
  · rw [Finset.sum_insert hr0_not_img,
      Finset.sum_image (fun a _ b _ hab => F.coneRays_injective σ hab)]
    have hexp := D_expand_at_cone P σ r0 x
    rw [hσ] at hexp
    have hsum_eq : ∑ j : Fin 4, (-c j) * D P (F.coneRays σ j) x
        = -(∑ j ∈ T, D P (F.coneRays σ j) x) := by
      rw [← Finset.sum_neg_distrib]
      have h1 : ∑ j : Fin 4, (-c j) * D P (F.coneRays σ j) x
          = ∑ j : Fin 4, if j ∈ T then -D P (F.coneRays σ j) x else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ T
        · have hc1 : c j = 1 := (Finset.mem_filter.mp hj).2
          simp [hj, hc1]
        · have hc0 : c j = 0 := by
            rcases hc01 j with h0 | h1
            · exact h0
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩) hj
          simp [hj, hc0]
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    change D P r0 x = 2 + ∑ j : Fin 4, (-c j) * D P (F.coneRays σ j) x at hexp
    rw [hsum_eq] at hexp
    linarith

section MassSumHelpers

variable {F : SmoothFanD 4} {P : SmoothPolytopeD F} {M : Finset F.RayIdx}

lemma sum_h_eq_two (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2) :
    ∑ r ∈ M, P.h r = 2 := by
  have h0 := hsum 0
  simpa [D, intPairing] using h0

lemma sum_ray_eq_zero (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2) :
    ∑ r ∈ M, F.ray r = 0 := by
  have h0 := sum_h_eq_two hsum
  ext k
  have hk := hsum (Pi.single k 1)
  have hpair : ∀ r : F.RayIdx, intPairing (F.ray r) (Pi.single k 1) = F.ray r k := by
    intro r; simp [intPairing, Pi.single_apply]
  simp only [D, hpair, Finset.sum_sub_distrib, h0] at hk
  simp only [Finset.sum_apply, Pi.zero_apply]
  linarith

lemma sum_intPairing_eq_zero (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (v : Fin 4 → ℤ) :
    ∑ r ∈ M, intPairing (F.ray r) v = 0 := by
  have h0 := sum_ray_eq_zero hsum
  have h1 : ∑ r ∈ M, intPairing (F.ray r) v
      = ∑ k : Fin 4, (∑ r ∈ M, F.ray r k) * v k := by
    simp only [intPairing, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := congrFun h0 k
  simp only [Finset.sum_apply, Pi.zero_apply] at hk
  rw [hk, zero_mul]

lemma sum_E_eq_zero (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2) (v : Fin 4 → ℤ) :
    ∑ r ∈ M, E F r v = 0 :=
  sum_intPairing_eq_zero hsum v

lemma sum_D_eq_const (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (L : SmoothPolytopeD F) (x : Fin 4 → ℤ) :
    ∑ r ∈ M, D L r x = ∑ r ∈ M, L.h r := by
  simp only [D, Finset.sum_sub_distrib, sum_intPairing_eq_zero hsum x, sub_zero]

lemma sum_DR_eq_const (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (L : SmoothPolytopeD F) (x : Fin 4 → ℝ) :
    ∑ r ∈ M, DR L r x = ((∑ r ∈ M, L.h r : ℤ) : ℝ) := by
  have h0 := sum_ray_eq_zero hsum
  have hp : ∑ r ∈ M, pairing (toReal (F.ray r)) x = 0 := by
    have h1 : ∑ r ∈ M, pairing (toReal (F.ray r)) x
        = ∑ k : Fin 4, (∑ r ∈ M, (F.ray r k : ℝ)) * x k := by
      simp only [pairing, toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [h1]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrFun h0 k
    simp only [Finset.sum_apply, Pi.zero_apply] at hk
    have hkr : (∑ r ∈ M, (F.ray r k : ℝ)) = 0 := by exact_mod_cast hk
    rw [hkr, zero_mul]
  simp only [DR, Finset.sum_sub_distrib, hp, sub_zero, Int.cast_sum]

lemma D_le_two_of_mem (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    {r : F.RayIdx} (hr : r ∈ M) (σ : F.ConeIdx) :
    D P r (P.vertex σ) ≤ 2 := by
  have hle := Finset.single_le_sum (f := fun r' => D P r' (P.vertex σ))
    (fun r' _ => InP.vert P σ r') hr
  linarith [hsum (P.vertex σ)]

/-- At a pure `m`-vertex (`D P m (P.vertex σ) = 2`), every other `k ∈ M` vanishes. -/
lemma D_eq_zero_of_pure (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    {m k : F.RayIdx} (hm : m ∈ M) (hk : k ∈ M) (hkm : k ≠ m)
    {σ : F.ConeIdx} (hpure : D P m (P.vertex σ) = 2) :
    D P k (P.vertex σ) = 0 := by
  have htot := hsum (P.vertex σ)
  rw [← Finset.add_sum_erase _ _ hm, hpure] at htot
  have hsum0 : ∑ r ∈ M.erase m, D P r (P.vertex σ) = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => InP.vert P σ r).mp hsum0
  exact hall k (Finset.mem_erase.mpr ⟨hkm, hk⟩)

/-- At a pure `m`-vertex on `P`, `L` satisfies `D L m = ∑_{r ∈ M} L.h r` and `D L k = 0` (`k ≠ m`). -/
lemma D_pure_transfer (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (L : SmoothPolytopeD F) {m : F.RayIdx} (hm : m ∈ M) {σ : F.ConeIdx}
    (hpure : D P m (P.vertex σ) = 2) :
    D L m (L.vertex σ) = ∑ r ∈ M, L.h r ∧
    ∀ k ∈ M, k ≠ m → D L k (L.vertex σ) = 0 := by
  have hzeros : ∀ k ∈ M, k ≠ m → D L k (L.vertex σ) = 0 := fun k hk hkm =>
    tight_transfer (D_eq_zero_of_pure hsum hm hk hkm hpure) L
  refine ⟨?_, hzeros⟩
  have htot := sum_D_eq_const hsum L (L.vertex σ)
  rw [← Finset.add_sum_erase _ _ hm] at htot
  have hsum0 : ∑ r ∈ M.erase m, D L r (L.vertex σ) = 0 :=
    Finset.sum_eq_zero fun k hk => hzeros k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  omega

/-- Every `m ∈ M` reaching `2` gives a pure `m`-vertex (`D P m = 2`). -/
lemma exists_pure_of_reaches (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    {m : F.RayIdx} (hm : m ∈ M) (hr : Reaches4D P m) :
    ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2 := by
  obtain ⟨σ, hσ⟩ := hr
  exact ⟨σ, le_antisymm (D_le_two_of_mem hsum hm σ) hσ⟩

/-- If every `m ∈ M` reaches `2` (so `M` is nonempty and has pure vertices), then `|M| ≤ 5`. -/
lemma mass_card_le_five (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hne : M.Nonempty) (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2) :
    M.card ≤ 5 := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨σ, hσ⟩ := hpure m hm
  have hsub : M.erase m ⊆ Finset.univ.image (F.coneRays σ) := by
    intro k hk
    have h0 := D_eq_zero_of_pure hsum hm (Finset.mem_of_mem_erase hk)
      (Finset.ne_of_mem_erase hk) hσ
    obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero h0
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hcard1 := Finset.card_le_card hsub
  have hcard2 : (Finset.univ.image (F.coneRays σ)).card ≤ 4 :=
    (Finset.card_image_le).trans (by simp)
  rw [Finset.card_erase_of_mem hm] at hcard1
  have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨m, hm⟩
  omega

/-- **Case `f = 0` (`|M| = 5`, `s = 4`):** If every `m ∈ M` has a pure vertex, then every
    vertex of `P` is pure, so `TwoPlanes4D P r0` holds for any `r0 ∈ M`. -/
lemma twoPlanes4D_of_card_five (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hcard5 : M.card = 5)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {r0 : F.RayIdx} (hr0 : r0 ∈ M) :
    TwoPlanes4D P r0 := by
  classical
  refine ⟨2, by decide, fun σ => ?_⟩
  choose σ_pure hσ_pure using fun (m : M) => hpure m.1 m.2
  -- Pick `σ0 = σ_pure ⟨r0, hr0⟩`. All 4 rays of `σ0` belong to `M.erase r0`.
  let σ0 := σ_pure ⟨r0, hr0⟩
  have hσ0 : D P r0 (P.vertex σ0) = 2 := hσ_pure ⟨r0, hr0⟩
  have hsub : M.erase r0 ⊆ Finset.univ.image (F.coneRays σ0) := by
    intro k hk
    have h0 := D_eq_zero_of_pure hsum hr0 (Finset.mem_of_mem_erase hk)
      (Finset.ne_of_mem_erase hk) hσ0
    obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero h0
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have himg_eq : Finset.univ.image (F.coneRays σ0) = M.erase r0 := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_image_of_injective _ (F.coneRays_injective σ0),
        Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem hr0, hcard5]
  -- Express `toReal (P.vertex σ)` as a convex combination of `toReal (P.vertex (σ_pure m))`.
  let w : M → ℝ := fun m => (D P m.1 (P.vertex σ) : ℝ) / 2
  have hw_nonneg : ∀ m : M, 0 ≤ w m := fun m =>
    div_nonneg (by exact_mod_cast InP.vert P σ m.1) (by norm_num)
  have hw_sum : ∑ m : M, w m = 1 := by
    have hs : ∑ m : M, (D P m.1 (P.vertex σ) : ℝ) = 2 := by
      have h1 : ∑ m : M, D P m.1 (P.vertex σ) = 2 := by
        rw [Finset.sum_coe_sort M (fun r => D P r (P.vertex σ))]
        exact hsum (P.vertex σ)
      exact_mod_cast h1
    change ∑ m : M, (D P m.1 (P.vertex σ) : ℝ) / 2 = 1
    rw [← Finset.sum_div, hs]
    norm_num
  let y : Fin 4 → ℝ := ∑ m : M, w m • toReal (P.vertex (σ_pure m))
  have hy_eq : y = toReal (P.vertex σ) := by
    -- Match all 4 incident slacks at `σ0` (which are the 4 elements of `M.erase r0`).
    have hcoords : ∀ j : Fin 4, DR P (F.coneRays σ0 j) y = DR P (F.coneRays σ0 j) (toReal (P.vertex σ)) := by
      intro j
      have hj_mem : F.coneRays σ0 j ∈ M.erase r0 := by
        rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hjM : F.coneRays σ0 j ∈ M := Finset.mem_of_mem_erase hj_mem
      rw [DR_sum_convex Finset.univ P (F.coneRays σ0 j) w hw_sum, DR_toReal]
      have hterm : ∀ m : M, w m * DR P (F.coneRays σ0 j) (toReal (P.vertex (σ_pure m)))
          = if m.1 = F.coneRays σ0 j then (D P (F.coneRays σ0 j) (P.vertex σ) : ℝ) else 0 := by
        intro m
        rw [DR_toReal]
        by_cases hm : m.1 = F.coneRays σ0 j
        · rw [ite_eq_left hm, ← hm, hσ_pure m]
          dsimp [w]; ring
        · rw [ite_eq_right hm, D_eq_zero_of_pure hsum m.2 hjM (Ne.symm hm) (hσ_pure m)]
          simp
      rw [Finset.sum_congr rfl fun m _ => hterm m]
      have hsub_eq : (⟨F.coneRays σ0 j, hjM⟩ : M) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single (⟨F.coneRays σ0 j, hjM⟩ : M)]
      · simp
      · intro m _ hne
        have hne' : m.1 ≠ F.coneRays σ0 j := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro h; exact absurd hsub_eq h
    rw [← chartPtR_coords P σ0 y, ← chartPtR_coords P σ0 (toReal (P.vertex σ))]
    congr 1; ext j; exact hcoords j
  -- Pick any `m : M` with `w m > 0`; then `P.vertex (σ_pure m) = P.vertex σ`.
  have hex_pos : ∃ m : M, 0 < w m := by
    by_contra hno; push Not at hno
    have h0 : ∑ m : M, w m ≤ 0 := Finset.sum_nonpos fun m _ => hno m
    linarith
  obtain ⟨m, hm_pos⟩ := hex_pos
  have htight_m : ∀ j : Fin 4, DR P (F.coneRays σ j) (toReal (P.vertex (σ_pure m))) = 0 := by
    intro j
    have hsum0 : ∑ k : M, w k * DR P (F.coneRays σ j) (toReal (P.vertex (σ_pure k))) = 0 := by
      rw [← DR_sum_convex Finset.univ P (F.coneRays σ j) w hw_sum]
      change DR P (F.coneRays σ j) y = 0
      rw [hy_eq, DR_tight]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hw_nonneg k) (by rw [DR_toReal]; exact_mod_cast InP.vert P (σ_pure k) _)).mp hsum0
    have hkm := hall m (Finset.mem_univ m)
    exact (mul_eq_zero.mp hkm).resolve_left (ne_of_gt hm_pos)
  have hveq : toReal (P.vertex (σ_pure m)) = toReal (P.vertex σ) := by
    rw [← chartPtR_coords P σ (toReal (P.vertex (σ_pure m))),
        ← chartPtR_coords P σ (toReal (P.vertex σ))]
    congr 1; ext j; rw [htight_m j, DR_tight]
  have hveq_int : P.vertex (σ_pure m) = P.vertex σ := toReal_injective hveq
  by_cases hmr0 : m.1 = r0
  · right; rw [← hveq_int, ← hmr0]; exact hσ_pure m
  · left; rw [← hveq_int]; exact D_eq_zero_of_pure hsum m.2 hr0 (Ne.symm hmr0) (hσ_pure m)

/-- Constant mass sum `C_L = ∑_{r ∈ M} L.h r` is strictly positive whenever `M` has a pure vertex. -/
lemma sum_h_pos (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (L : SmoothPolytopeD F) (hne : M.Nonempty)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2) :
    1 ≤ ∑ r ∈ M, L.h r := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨σ, hσ⟩ := hpure m hm
  have hnot : ∀ j : Fin 4, F.coneRays σ j ≠ m := by
    intro j hj
    have h0 := D_tight P σ j
    rw [hj, hσ] at h0; omega
  have hlt := L.vertex_strict σ m hnot
  have htr := (D_pure_transfer hsum L hm hσ).1
  unfold D at htr
  omega

end MassSumHelpers

/-! ### 2. Vertex Classification & Appendix A.2 Lemma `identity` (`facet_identity`) -/

section FacetIdentity

variable {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {M : Finset F.RayIdx}

/-- Every vertex of `P` is either pure (`D P i = 2`) or crossing (`D P i = 1, D P j = 1`, `i ≠ j`). -/
lemma pure_or_crossing (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2) (σ : F.ConeIdx) :
    (∃ i ∈ M, D P i (P.vertex σ) = 2 ∧ ∀ k ∈ M, k ≠ i → D P k (P.vertex σ) = 0) ∨
    (∃ i ∈ M, ∃ j ∈ M, i ≠ j ∧
      D P i (P.vertex σ) = 1 ∧ D P j (P.vertex σ) = 1 ∧
      ∀ k ∈ M, k ≠ i → k ≠ j → D P k (P.vertex σ) = 0) := by
  classical
  have htot := hsum (P.vertex σ)
  let S := M.filter fun r => 0 < D P r (P.vertex σ)
  have hS_sum : ∑ r ∈ S, D P r (P.vertex σ) = 2 := by
    have hsplit : ∑ r ∈ M, D P r (P.vertex σ)
        = ∑ r ∈ S, D P r (P.vertex σ) + ∑ r ∈ M \ S, D P r (P.vertex σ) := by
      have := Finset.sum_sdiff (s₁ := S) (s₂ := M) (f := fun r => D P r (P.vertex σ))
        (Finset.filter_subset _ _)
      linarith
    have hzero : ∑ r ∈ M \ S, D P r (P.vertex σ) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrM : r ∈ M := (Finset.mem_sdiff.mp hr).1
      have hrnot : r ∉ S := (Finset.mem_sdiff.mp hr).2
      simp only [S, Finset.mem_filter, hrM, true_and, not_lt] at hrnot
      have hge := InP.vert P σ r
      omega
    linarith
  have hS_card_le : S.card ≤ 2 := by
    have h1 : (S.card : ℤ) ≤ ∑ r ∈ S, D P r (P.vertex σ) := by
      calc (S.card : ℤ) = ∑ _r ∈ S, (1 : ℤ) := by simp
        _ ≤ ∑ r ∈ S, D P r (P.vertex σ) := Finset.sum_le_sum fun r hr => by
            have := (Finset.mem_filter.mp hr).2; omega
    omega
  have hS_card_pos : 1 ≤ S.card := by
    by_contra h0
    have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hS_sum
    omega
  have hnotS : ∀ k ∈ M, k ∉ S → D P k (P.vertex σ) = 0 := by
    intro k hk hkn
    simp only [S, Finset.mem_filter, hk, true_and, not_lt] at hkn
    have hge := InP.vert P σ k
    omega
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h1 | h2
  · left
    obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp h1
    have hiM : i ∈ M := (Finset.mem_filter.mp (hiS ▸ Finset.mem_singleton_self i)).1
    have hi2 : D P i (P.vertex σ) = 2 := by rw [hiS, Finset.sum_singleton] at hS_sum; exact hS_sum
    refine ⟨i, hiM, hi2, fun k hk hki => hnotS k hk (by rw [hiS]; simp [hki])⟩
  · right
    obtain ⟨i, j, hij, hS_eq⟩ := Finset.card_eq_two.mp h2
    have hiS : i ∈ S := hS_eq ▸ Finset.mem_insert_self i {j}
    have hjS : j ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    have hiM : i ∈ M := (Finset.mem_filter.mp hiS).1
    have hjM : j ∈ M := (Finset.mem_filter.mp hjS).1
    have hi_pos : 0 < D P i (P.vertex σ) := (Finset.mem_filter.mp hiS).2
    have hj_pos : 0 < D P j (P.vertex σ) := (Finset.mem_filter.mp hjS).2
    rw [hS_eq, Finset.sum_pair hij] at hS_sum
    refine ⟨i, hiM, j, hjM, hij, by omega, by omega, fun k hk hki hkj =>
      hnotS k hk (by rw [hS_eq]; simp [hki, hkj])⟩

/-- At a crossing cone `σ` over `{i, j}`, any step releasing a non-mass ray fixes all `k ∈ M \ {i, j}`
    and changes `D P i` by `Δ ∈ {-1, 0, 1}` (with `Δ = 1` reaching pure `i` and `Δ = -1` reaching
    pure `j`). Moreover, both `Δ = 1` and `Δ = -1` occur among the non-mass steps at `σ`. -/
lemma crossing_steps_to_pure (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {σ : F.ConeIdx} {i j : F.RayIdx} (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j)
    (hDi : D P i (P.vertex σ) = 1) (hDj : D P j (P.vertex σ) = 1) :
    (∀ l : Fin 4, F.coneRays σ l ∉ M →
      (∀ k ∈ M, k ≠ i → k ≠ j → E F k (F.edgeStep σ l) = 0) ∧
      (-E F i (F.edgeStep σ l) = 1 → D P i (P.vertex (F.adj σ l)) = 2 ∧ P.edgeLength σ l = 1) ∧
      (-E F i (F.edgeStep σ l) = -1 → D P j (P.vertex (F.adj σ l)) = 2 ∧ P.edgeLength σ l = 1) ∧
      (-E F i (F.edgeStep σ l) = 0 ∨ -E F i (F.edgeStep σ l) = 1 ∨ -E F i (F.edgeStep σ l) = -1) ∧
      E F i (F.edgeStep σ l) + E F j (F.edgeStep σ l) = 0) ∧
    (∃ l1 : Fin 4, F.coneRays σ l1 ∉ M ∧ -E F i (F.edgeStep σ l1) = 1) ∧
    (∃ l2 : Fin 4, F.coneRays σ l2 ∉ M ∧ -E F i (F.edgeStep σ l2) = -1) := by
  have hzeros : ∀ k ∈ M, k ≠ i → k ≠ j → D P k (P.vertex σ) = 0 := by
    intro k hk hki hkj
    have htot := hsum (P.vertex σ)
    have hpair : ({i, j} : Finset F.RayIdx) ⊆ M := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · rwa [Finset.mem_singleton.mp hx']
    have hsplit := Finset.sum_sdiff (f := fun r => D P r (P.vertex σ)) hpair
    rw [Finset.sum_pair hij, hDi, hDj] at hsplit
    have hsum0 : ∑ r ∈ M \ {i, j}, D P r (P.vertex σ) = 0 := by omega
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => InP.vert P σ r).mp hsum0 k
      (Finset.mem_sdiff.mpr ⟨hk, by simp [hki, hkj]⟩)
  have htrich : ∀ l : Fin 4, F.coneRays σ l ∉ M →
      (∀ k ∈ M, k ≠ i → k ≠ j → E F k (F.edgeStep σ l) = 0) ∧
      (-E F i (F.edgeStep σ l) = 1 → D P i (P.vertex (F.adj σ l)) = 2 ∧ P.edgeLength σ l = 1) ∧
      (-E F i (F.edgeStep σ l) = -1 → D P j (P.vertex (F.adj σ l)) = 2 ∧ P.edgeLength σ l = 1) ∧
      (-E F i (F.edgeStep σ l) = 0 ∨ -E F i (F.edgeStep σ l) = 1 ∨ -E F i (F.edgeStep σ l) = -1) ∧
      E F i (F.edgeStep σ l) + E F j (F.edgeStep σ l) = 0 := by
    intro l hl_notM
    have hEk : ∀ k ∈ M, k ≠ i → k ≠ j → E F k (F.edgeStep σ l) = 0 := by
      intro k hk hki hkj
      obtain ⟨m, hm⟩ := exists_coneRay_of_D_eq_zero (hzeros k hk hki hkj)
      have hml : m ≠ l := fun heq => hl_notM (by rw [← heq, hm]; exact hk)
      rw [← hm]
      simpa [E, hml] using F.intPairing_coneRay_edgeStep σ m l
    have hEij : E F i (F.edgeStep σ l) + E F j (F.edgeStep σ l) = 0 := by
      have htot := sum_E_eq_zero hsum (F.edgeStep σ l)
      have hpair : ({i, j} : Finset F.RayIdx) ⊆ M := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi
        · rwa [Finset.mem_singleton.mp hx']
      have hsplit := Finset.sum_sdiff (f := fun r => E F r (F.edgeStep σ l)) hpair
      rw [Finset.sum_pair hij] at hsplit
      have hrest : ∑ r ∈ M \ {i, j}, E F r (F.edgeStep σ l) = 0 :=
        Finset.sum_eq_zero fun k hk =>
          hEk k (Finset.mem_sdiff.mp hk).1
            (fun h => (Finset.mem_sdiff.mp hk).2 (by simp [h]))
            (fun h => (Finset.mem_sdiff.mp hk).2 (by simp [h]))
      linarith
    have hDi_adj : D P i (P.vertex (F.adj σ l)) = 1 + P.edgeLength σ l * (-E F i (F.edgeStep σ l)) := by
      rw [P.vertex_adj_eq σ l, D_add, E_smul, hDi]; ring
    have hDj_adj : D P j (P.vertex (F.adj σ l)) = 1 + P.edgeLength σ l * (-E F j (F.edgeStep σ l)) := by
      rw [P.vertex_adj_eq σ l, D_add, E_smul, hDj]; ring
    have h0i : 0 ≤ D P i (P.vertex (F.adj σ l)) := InP.vert P (F.adj σ l) i
    have h2i : D P i (P.vertex (F.adj σ l)) ≤ 2 := D_le_two_of_mem hsum hi (F.adj σ l)
    have hlen : 1 ≤ P.edgeLength σ l := P.edgeLength_pos σ l
    have hbd : -E F i (F.edgeStep σ l) = 0 ∨ -E F i (F.edgeStep σ l) = 1 ∨ -E F i (F.edgeStep σ l) = -1 := by
      have hmul_le : P.edgeLength σ l * (-E F i (F.edgeStep σ l)) ≤ 1 := by omega
      have hmul_ge : -1 ≤ P.edgeLength σ l * (-E F i (F.edgeStep σ l)) := by omega
      have h1 : -E F i (F.edgeStep σ l) ≤ 1 := by nlinarith
      have h2 : -1 ≤ -E F i (F.edgeStep σ l) := by nlinarith
      omega
    refine ⟨hEk, ?_, ?_, hbd, hEij⟩
    · intro h1; rw [h1, mul_one] at hDi_adj; omega
    · intro hm1
      have hEj : -E F j (F.edgeStep σ l) = 1 := by omega
      rw [hEj, mul_one] at hDj_adj
      have h2j : D P j (P.vertex (F.adj σ l)) ≤ 2 := D_le_two_of_mem hsum hj (F.adj σ l)
      omega
  refine ⟨htrich, ?_, ?_⟩
  · -- Find `l1` with `F.coneRays σ l1 ∉ M` and `-E F i (F.edgeStep σ l1) = 1` by evaluating at pure `i`.
    obtain ⟨σi, hσi⟩ := hpure i hi
    have hexp := D_expand_at_cone P σ i (P.vertex σi)
    rw [hσi, hDi] at hexp
    have hex : ∃ l : Fin 4, 0 < (-E F i (F.edgeStep σ l)) * D P (F.coneRays σ l) (P.vertex σi) := by
      by_contra hno; push Not at hno
      have hle0 : ∑ l : Fin 4, (-E F i (F.edgeStep σ l)) * D P (F.coneRays σ l) (P.vertex σi) ≤ 0 :=
        Finset.sum_nonpos fun l _ => hno l
      omega
    obtain ⟨l1, hl1_pos⟩ := hex
    have hl1_notM : F.coneRays σ l1 ∉ M := by
      intro hl1M
      have hne_i : F.coneRays σ l1 ≠ i := fun heq => by
        have := D_tight P σ l1; rw [heq, hDi] at this; omega
      have h0 := D_eq_zero_of_pure hsum hi hl1M hne_i hσi
      rw [h0, mul_zero] at hl1_pos; omega
    have hD_nonneg : 0 ≤ D P (F.coneRays σ l1) (P.vertex σi) := InP.vert P σi _
    have hcoeff_pos : 0 < -E F i (F.edgeStep σ l1) := by nlinarith
    rcases (htrich l1 hl1_notM).2.2.2.1 with h | h | h <;> try omega
    exact ⟨l1, hl1_notM, h⟩
  · -- Find `l2` with `F.coneRays σ l2 ∉ M` and `-E F i (F.edgeStep σ l2) = -1` by evaluating at pure `j`.
    obtain ⟨σj, hσj⟩ := hpure j hj
    have hexp := D_expand_at_cone P σ j (P.vertex σj)
    rw [hσj, hDj] at hexp
    have hex : ∃ l : Fin 4, 0 < (-E F j (F.edgeStep σ l)) * D P (F.coneRays σ l) (P.vertex σj) := by
      by_contra hno; push Not at hno
      have hle0 : ∑ l : Fin 4, (-E F j (F.edgeStep σ l)) * D P (F.coneRays σ l) (P.vertex σj) ≤ 0 :=
        Finset.sum_nonpos fun l _ => hno l
      omega
    obtain ⟨l2, hl2_pos⟩ := hex
    have hl2_notM : F.coneRays σ l2 ∉ M := by
      intro hl2M
      have hne_j : F.coneRays σ l2 ≠ j := fun heq => by
        have := D_tight P σ l2; rw [heq, hDj] at this; omega
      have h0 := D_eq_zero_of_pure hsum hj hl2M hne_j hσj
      rw [h0, mul_zero] at hl2_pos; omega
    have hD_nonneg : 0 ≤ D P (F.coneRays σ l2) (P.vertex σj) := InP.vert P σj _
    have hcoeff_pos : 0 < -E F j (F.edgeStep σ l2) := by nlinarith
    have hEij := (htrich l2 hl2_notM).2.2.2.2
    rcases (htrich l2 hl2_notM).2.2.2.1 with h | h | h <;> try omega
    exact ⟨l2, hl2_notM, h⟩

/-- Pure fiber labels in `M` missed by facet `g` on `P`. -/
def missedPure (M : Finset F.RayIdx) (P : SmoothPolytopeD F) (g : F.RayIdx) : Finset F.RayIdx :=
  M.filter fun i => ∀ σ : F.ConeIdx, D P i (P.vertex σ) = 2 → D P g (P.vertex σ) ≠ 0

lemma mem_missedPure_iff {i g : F.RayIdx} :
    i ∈ missedPure M P g ↔ i ∈ M ∧ ∀ σ : F.ConeIdx, D P i (P.vertex σ) = 2 → D P g (P.vertex σ) ≠ 0 :=
  Finset.mem_filter

lemma mem_sdiff_missedPure_iff {j g : F.RayIdx} :
    j ∈ M \ missedPure M P g ↔ j ∈ M ∧ ∃ σ : F.ConeIdx, D P j (P.vertex σ) = 2 ∧ D P g (P.vertex σ) = 0 := by
  simp only [Finset.mem_sdiff, missedPure, Finset.mem_filter, not_and, not_forall, Classical.not_not]
  constructor
  · rintro ⟨hjM, h⟩; rcases h hjM with ⟨σ, h1, h2⟩; exact ⟨hjM, σ, h1, h2⟩
  · rintro ⟨hjM, σ, h1, h2⟩; exact ⟨hjM, fun _ => ⟨σ, h1, h2⟩⟩

/-- Every facet `g` meets at least one pure fiber, so `missedPure M P g ⊂ M`. -/
lemma missedPure_ssubset (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {g : F.RayIdx} (_hg : g ∉ M) :
    missedPure M P g ⊂ M := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
  obtain ⟨σ, lg, hlg⟩ := F.ray_in_cone g
  have hg0 : D P g (P.vertex σ) = 0 := by rw [← hlg]; exact D_tight P σ lg
  rcases pure_or_crossing hsum σ with ⟨i, hiM, hi2, _⟩ | ⟨i, hiM, j, hjM, hij, hDi, hDj, _⟩
  · have hiI : i ∈ missedPure M P g := heq.symm ▸ hiM
    exact (mem_missedPure_iff.mp hiI).2 σ hi2 hg0
  · obtain ⟨htrich, ⟨l1, hl1_notM, hl1⟩, ⟨l2, hl2_notM, hl2⟩⟩ :=
      crossing_steps_to_pure hsum hpure hiM hjM hij hDi hDj
    have hl12 : l1 ≠ l2 := fun h => by rw [h] at hl1; omega
    by_cases h1 : l1 = lg
    · have h2 : lg ≠ l2 := by omega
      obtain ⟨m, hm⟩ := F.adj_shares σ l2 lg h2
      have hg_adj : D P g (P.vertex (F.adj σ l2)) = 0 := by
        rw [← hlg, ← hm]; exact D_tight P (F.adj σ l2) m
      have hj2 := ((htrich l2 hl2_notM).2.2.1 hl2).1
      exact (mem_missedPure_iff.mp (heq.symm ▸ hjM)).2 (F.adj σ l2) hj2 hg_adj
    · obtain ⟨m, hm⟩ := F.adj_shares σ l1 lg (Ne.symm h1)
      have hg_adj : D P g (P.vertex (F.adj σ l1)) = 0 := by
        rw [← hlg, ← hm]; exact D_tight P (F.adj σ l1) m
      have hi2 := ((htrich l1 hl1_notM).2.1 hl1).1
      exact (mem_missedPure_iff.mp (heq.symm ▸ hiM)).2 (F.adj σ l1) hi2 hg_adj

/-- On `g = 0`, we always have `y_I ≤ 1`. -/
lemma sum_missedPure_le_one_on_facet (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {g : F.RayIdx} {σ : F.ConeIdx} (hg0 : D P g (P.vertex σ) = 0) :
    ∑ i ∈ missedPure M P g, D P i (P.vertex σ) ≤ 1 := by
  obtain ⟨lg, hlg⟩ := exists_coneRay_of_D_eq_zero hg0
  rcases pure_or_crossing hsum σ with ⟨i, hiM, hi2, hrest⟩ | ⟨i, hiM, j, hjM, hij, hDi, hDj, hrest⟩
  · have hi_notI : i ∉ missedPure M P g := fun hiI => (mem_missedPure_iff.mp hiI).2 σ hi2 hg0
    have h0 : ∑ k ∈ missedPure M P g, D P k (P.vertex σ) = 0 :=
      Finset.sum_eq_zero fun k hk =>
        hrest k (Finset.filter_subset _ _ hk) (fun h => hi_notI (h ▸ hk))
    omega
  · -- At most one of `i, j` belongs to `missedPure M P g`.
    have hnot_both : ¬ (i ∈ missedPure M P g ∧ j ∈ missedPure M P g) := by
      rintro ⟨hiI, hjI⟩
      obtain ⟨htrich, ⟨l1, hl1_notM, hl1⟩, ⟨l2, hl2_notM, hl2⟩⟩ :=
        crossing_steps_to_pure hsum hpure hiM hjM hij hDi hDj
      have hl12 : l1 ≠ l2 := fun h => by rw [h] at hl1; omega
      by_cases h1 : l1 = lg
      · have h2 : lg ≠ l2 := by omega
        obtain ⟨m, hm⟩ := F.adj_shares σ l2 lg h2
        have hg_adj : D P g (P.vertex (F.adj σ l2)) = 0 := by
          rw [← hlg, ← hm]; exact D_tight P (F.adj σ l2) m
        exact (mem_missedPure_iff.mp hjI).2 (F.adj σ l2) ((htrich l2 hl2_notM).2.2.1 hl2).1 hg_adj
      · obtain ⟨m, hm⟩ := F.adj_shares σ l1 lg (Ne.symm h1)
        have hg_adj : D P g (P.vertex (F.adj σ l1)) = 0 := by
          rw [← hlg, ← hm]; exact D_tight P (F.adj σ l1) m
        exact (mem_missedPure_iff.mp hiI).2 (F.adj σ l1) ((htrich l1 hl1_notM).2.1 hl1).1 hg_adj
    have hsum_eq : ∑ k ∈ missedPure M P g, D P k (P.vertex σ)
        = (if i ∈ missedPure M P g then 1 else 0) + (if j ∈ missedPure M P g then 1 else 0) := by
      have hterm : ∀ k ∈ missedPure M P g,
          D P k (P.vertex σ) = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        intro k hk
        by_cases hki : k = i
        · subst hki; simp [hDi, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hDj, hki]
          · simp [hki, hkj, hrest k (Finset.filter_subset _ _ hk) hki hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [hsum_eq]
    by_cases hiI : i ∈ missedPure M P g <;> by_cases hjI : j ∈ missedPure M P g
    · exact absurd ⟨hiI, hjI⟩ hnot_both
    · simp [hiI, hjI]
    · simp [hiI, hjI]
    · simp [hiI, hjI]

/-- For every `i ∈ I` and `j ∈ M \ I`, releasing `i` at a pure `j`-vertex of `G` yields a crossing
    cone `σ_{ij}` over `{i, j}` on `G`. -/
lemma exists_crossing_on_facet (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {g : F.RayIdx} (hg : g ∉ M)
    {i j : F.RayIdx} (hi : i ∈ missedPure M P g) (hj : j ∈ M \ missedPure M P g) :
    ∃ σ : F.ConeIdx, D P g (P.vertex σ) = 0 ∧
      D P i (P.vertex σ) = 1 ∧ D P j (P.vertex σ) = 1 ∧
      ∀ k ∈ M, k ≠ i → k ≠ j → D P k (P.vertex σ) = 0 := by
  have hiM : i ∈ M := (mem_missedPure_iff.mp hi).1
  obtain ⟨hjM, σj, hσj2, hσjg⟩ := mem_sdiff_missedPure_iff.mp hj
  have hij : i ≠ j := fun heq => (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)
  have hi0 : D P i (P.vertex σj) = 0 := D_eq_zero_of_pure hsum hjM hiM hij hσj2
  obtain ⟨li, hli⟩ := exists_coneRay_of_D_eq_zero hi0
  obtain ⟨lg, hlg⟩ := exists_coneRay_of_D_eq_zero hσjg
  have hlig : lg ≠ li := fun heq => hg (by rw [← hlg, heq, hli]; exact hiM)
  let σ := F.adj σj li
  obtain ⟨mg, hmg⟩ := F.adj_shares σj li lg hlig
  have hσg : D P g (P.vertex σ) = 0 := by rw [← hlg, ← hmg]; exact D_tight P σ mg
  have hσk : ∀ k ∈ M, k ≠ i → k ≠ j → D P k (P.vertex σ) = 0 := by
    intro k hk hki hkj
    have hk0 : D P k (P.vertex σj) = 0 := D_eq_zero_of_pure hsum hjM hk hkj hσj2
    obtain ⟨lk, hlk⟩ := exists_coneRay_of_D_eq_zero hk0
    have hlki : lk ≠ li := fun heq => hki (by rw [← hlk, heq, hli])
    obtain ⟨mk, hmk⟩ := F.adj_shares σj li lk hlki
    rw [← hlk, ← hmk]; exact D_tight P σ mk
  have hDi_pos : 1 ≤ D P i (P.vertex σ) := by
    have hlen := P.edgeLength_pos σj li
    have heq : D P i (P.vertex σ) = P.edgeLength σj li := by rw [← hli]; rfl
    omega
  have hDi_le1 : D P i (P.vertex σ) ≤ 1 := by
    have hle1 := sum_missedPure_le_one_on_facet hsum hpure hσg
    have hle := Finset.single_le_sum (f := fun r => D P r (P.vertex σ))
      (fun r _ => InP.vert P σ r) hi
    omega
  have hDi1 : D P i (P.vertex σ) = 1 := by omega
  have hDj1 : D P j (P.vertex σ) = 1 := by
    have htot := hsum (P.vertex σ)
    have hpair : ({i, j} : Finset F.RayIdx) ⊆ M := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiM
      · rwa [Finset.mem_singleton.mp hx']
    have hsplit := Finset.sum_sdiff (f := fun r => D P r (P.vertex σ)) hpair
    rw [Finset.sum_pair hij, hDi1] at hsplit
    have hrest : ∑ r ∈ M \ {i, j}, D P r (P.vertex σ) = 0 :=
      Finset.sum_eq_zero fun k hk =>
        hσk k (Finset.mem_sdiff.mp hk).1
          (fun h => (Finset.mem_sdiff.mp hk).2 (by simp [h]))
          (fun h => (Finset.mem_sdiff.mp hk).2 (by simp [h]))
    omega
  exact ⟨σ, hσg, hDi1, hDj1, hσk⟩

/-- **Core algebraic content of Appendix A.2, Lemma `identity`:**
    For any non-mass facet `g ∉ M` with `I := missedPure M P g` nonempty, there exists a
    nonempty set `R : Finset F.RayIdx` (disjoint from `M`, `g ∉ R`, `1 ≤ |R| ≤ 5 - |M|`)
    such that on EVERY `L : SmoothPolytopeD F`, letting `B L := ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g`:
    - `D L g x + B L - ∑ i ∈ I, D L i x = ∑ h ∈ R, D L h x`, with `B P = 1` and `0 < B L < C_L`;
    - `F.ray g - ∑ i ∈ I, F.ray i = ∑ h ∈ R, F.ray h`;
    - every `h ∈ R` vanishes at every crossing vertex `σ_{ij}` on `G`;
    - for every `i ∈ I`, there is a pure `i`-cone where all `h ∈ R` vanish;
    - if `2 ≤ R.card`, every `h ∈ R` has `missedPure M P h = ∅`. -/
theorem facet_identity_struct (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {g : F.RayIdx} (hg : g ∉ M) (hIne : (missedPure M P g).Nonempty) :
    let I := missedPure M P g
    let J := M \ I
    ∃ R : Finset F.RayIdx,
      Disjoint R M ∧ g ∉ R ∧ 1 ≤ R.card ∧ R.card ≤ 5 - M.card ∧
      (F.ray g - ∑ i ∈ I, F.ray i = ∑ h ∈ R, F.ray h) ∧
      (∀ (L : SmoothPolytopeD F) (x : Fin 4 → ℤ),
        D L g x + (∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g) - ∑ i ∈ I, D L i x
          = ∑ h ∈ R, D L h x) ∧
      (∑ i ∈ I, P.h i + ∑ h ∈ R, P.h h - P.h g = 1) ∧
      (∀ (L : SmoothPolytopeD F),
        1 ≤ ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g ∧
        ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g ≤ (∑ m ∈ M, L.h m) - 1) ∧
      (∀ (L : SmoothPolytopeD F) (σ : F.ConeIdx) (i j : F.RayIdx),
        i ∈ I → j ∈ J → D P g (P.vertex σ) = 0 →
        D P i (P.vertex σ) = 1 → D P j (P.vertex σ) = 1 →
        (∀ h ∈ R, D L h (L.vertex σ) = 0) ∧
        D L i (L.vertex σ) = ∑ r ∈ I, L.h r + ∑ h ∈ R, L.h h - L.h g ∧
        D L j (L.vertex σ) = (∑ m ∈ M, L.h m) - (∑ r ∈ I, L.h r + ∑ h ∈ R, L.h h - L.h g)) ∧
      (∀ i ∈ I, ∃ σ : F.ConeIdx, D P i (P.vertex σ) = 2 ∧ ∀ h ∈ R, D P h (P.vertex σ) = 0) ∧
      (2 ≤ R.card → ∀ h ∈ R, missedPure M P h = ∅) := by
  classical
  intro I J
  have hIsub : I ⊆ M := Finset.filter_subset _ _
  have hJne : J.Nonempty := by
    have hss := missedPure_ssubset hsum hpure hg
    exact Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hss)
  obtain ⟨i0, hi0I⟩ := hIne
  obtain ⟨j0, hj0J⟩ := hJne
  have hi0M : i0 ∈ M := hIsub hi0I
  have hj0M : j0 ∈ M := (Finset.mem_sdiff.mp hj0J).1
  have hij0 : i0 ≠ j0 := fun h => (Finset.mem_sdiff.mp hj0J).2 (h ▸ hi0I)
  obtain ⟨σ0, hσ0g, hσ0i, hσ0j, hσ0k⟩ := exists_crossing_on_facet hsum hpure hg hi0I hj0J
  obtain ⟨lg, hlg⟩ := exists_coneRay_of_D_eq_zero hσ0g
  -- Define `a l` = coefficient of `D P (F.coneRays σ0 l)` in `φ(x) = D P g x + 1 - ∑_{r ∈ I} D P r x`.
  let δ : Fin 4 → ℤ := fun l => ∑ r ∈ I, (-E F r (F.edgeStep σ0 l))
  let a : Fin 4 → ℤ := fun l => (-E F g (F.edgeStep σ0 l)) - δ l
  have hφ_expand : ∀ x : Fin 4 → ℤ,
      D P g x + 1 - ∑ r ∈ I, D P r x = ∑ l : Fin 4, a l * D P (F.coneRays σ0 l) x := by
    intro x
    have hval0 : ∑ r ∈ I, D P r (P.vertex σ0) = 1 := by
      rw [Finset.sum_eq_single i0]
      · exact hσ0i
      · intro k hkI hki
        have hkM := hIsub hkI
        have hkj : k ≠ j0 := fun h => (Finset.mem_sdiff.mp hj0J).2 (h ▸ hkI)
        exact hσ0k k hkM hki hkj
      · intro h; exact absurd hi0I h
    have hexp_g := D_expand_at_cone P σ0 g x
    rw [hσ0g, zero_add] at hexp_g
    have hexp_I : ∑ r ∈ I, D P r x = 1 + ∑ l : Fin 4, δ l * D P (F.coneRays σ0 l) x := by
      have h1 : ∑ r ∈ I, D P r x
          = ∑ r ∈ I, (D P r (P.vertex σ0) + ∑ l : Fin 4, (-E F r (F.edgeStep σ0 l)) * D P (F.coneRays σ0 l) x) :=
        Finset.sum_congr rfl fun r _ => D_expand_at_cone P σ0 r x
      rw [h1, Finset.sum_add_distrib, hval0, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_mul]
    rw [hexp_g, hexp_I]
    have hdiff : ∑ l : Fin 4, (-E F g (F.edgeStep σ0 l)) * D P (F.coneRays σ0 l) x -
        ∑ l : Fin 4, δ l * D P (F.coneRays σ0 l) x
        = ∑ l : Fin 4, a l * D P (F.coneRays σ0 l) x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by dsimp [a]; ring
    linarith
  -- Compute `a l` for every `l : Fin 4`:
  obtain ⟨htrich, ⟨l1, hl1_notM, hl1⟩, _⟩ :=
    crossing_steps_to_pure hsum hpure hi0M hj0M hij0 hσ0i hσ0j
  -- For any `l` with `F.coneRays σ0 l ∉ M`, `δ l = -E F i0 (F.edgeStep σ0 l)`.
  have hδ_nonM : ∀ l : Fin 4, F.coneRays σ0 l ∉ M → δ l = -E F i0 (F.edgeStep σ0 l) := by
    intro l hl_notM
    dsimp [δ]
    rw [Finset.sum_eq_single i0]
    · intro k hkI hki
      have hkj : k ≠ j0 := fun h => (Finset.mem_sdiff.mp hj0J).2 (h ▸ hkI)
      rw [(htrich l hl_notM).1 k (hIsub hkI) hki hkj, neg_zero]
    · intro h; exact absurd hi0I h
  -- Any `l ≠ lg` with `F.coneRays σ0 l ∉ M` cannot have `-E F i0 = 1` (else `g` meets pure `i0`).
  have hne_lg_not_one : ∀ l : Fin 4, F.coneRays σ0 l ∉ M → l ≠ lg →
      -E F i0 (F.edgeStep σ0 l) = 0 ∨ -E F i0 (F.edgeStep σ0 l) = -1 := by
    intro l hl_notM hllg
    rcases (htrich l hl_notM).2.2.2.1 with h0 | h1 | hm1
    · exact Or.inl h0
    · exfalso
      obtain ⟨m, hm⟩ := F.adj_shares σ0 l lg hllg.symm
      have hg_adj : D P g (P.vertex (F.adj σ0 l)) = 0 := by
        rw [← hlg, ← hm]; exact D_tight P (F.adj σ0 l) m
      exact (mem_missedPure_iff.mp hi0I).2 (F.adj σ0 l) ((htrich l hl_notM).2.1 h1).1 hg_adj
    · exact Or.inr hm1
  -- Therefore `l1 = lg`, so `δ lg = 1` and `a lg = 0`.
  have hl1_eq_lg : l1 = lg := by
    by_contra hne
    rcases hne_lg_not_one l1 hl1_notM hne with h0 | hm1 <;> omega
  have ha_lg : a lg = 0 := by
    have hEg : -E F g (F.edgeStep σ0 lg) = 1 := by
      rw [← hlg]; simp [E, F.intPairing_coneRay_edgeStep]
    have hδg : δ lg = 1 := by rw [hδ_nonM lg (by rw [hlg]; exact hg), ← hl1_eq_lg, hl1]
    dsimp [a]; omega
  -- For every `l ≠ lg`, `-E F g (F.edgeStep σ0 l) = 0`.
  have hEg_ne : ∀ l : Fin 4, l ≠ lg → -E F g (F.edgeStep σ0 l) = 0 := by
    intro l hllg
    rw [← hlg]
    have h := F.intPairing_coneRay_edgeStep σ0 lg l
    simp [E, hllg.symm] at h ⊢
    exact h
  -- For EVERY `l : Fin 4`, `a l ≥ 0`!
  have ha_nonneg : ∀ l : Fin 4, 0 ≤ a l := by
    intro l
    by_cases hllg : l = lg
    · rw [hllg, ha_lg]
    · by_cases hlM : F.coneRays σ0 l ∈ M
      · -- `F.adj σ0 l` still has `D P g = 0`, so `∑_{r ∈ I} D P r ≤ 1`, hence `δ l ≤ 0`.
        obtain ⟨m, hm⟩ := F.adj_shares σ0 l lg (Ne.symm hllg)
        have hg_adj : D P g (P.vertex (F.adj σ0 l)) = 0 := by
          rw [← hlg, ← hm]; exact D_tight P (F.adj σ0 l) m
        have hle1 := sum_missedPure_le_one_on_facet hsum hpure hg_adj
        have hval_adj : ∑ r ∈ I, D P r (P.vertex (F.adj σ0 l)) = 1 + P.edgeLength σ0 l * δ l := by
          have h0 : ∑ r ∈ I, D P r (P.vertex σ0) = 1 := by
            rw [Finset.sum_eq_single i0]
            · exact hσ0i
            · intro k hkI hki
              exact hσ0k k (hIsub hkI) hki (fun h => (Finset.mem_sdiff.mp hj0J).2 (h ▸ hkI))
            · intro h; exact absurd hi0I h
          have hstep : ∀ r ∈ I, D P r (P.vertex (F.adj σ0 l))
              = D P r (P.vertex σ0) + P.edgeLength σ0 l * (-E F r (F.edgeStep σ0 l)) := by
            intro r _
            rw [P.vertex_adj_eq σ0 l, D_add, E_smul]; ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, h0, ← Finset.mul_sum]
        have hlen := P.edgeLength_pos σ0 l
        have hδle0 : δ l ≤ 0 := by nlinarith
        dsimp [a]; rw [hEg_ne l hllg]; omega
      · rcases hne_lg_not_one l hlM hllg with h0 | hm1
        · dsimp [a]; rw [hEg_ne l hllg, hδ_nonM l hlM, h0]; omega
        · dsimp [a]; rw [hEg_ne l hllg, hδ_nonM l hlM, hm1]; omega
  -- For every `l` with `F.coneRays σ0 l ∈ M`, `a l = 0`!
  have ha_mass : ∀ l : Fin 4, F.coneRays σ0 l ∈ M → a l = 0 := by
    intro l hlM
    let k := F.coneRays σ0 l
    have hki0 : k ≠ i0 := fun heq => by
      have h0 : D P k (P.vertex σ0) = 0 := D_tight P σ0 l
      rw [heq, hσ0i] at h0; omega
    have hkj0 : k ≠ j0 := fun heq => by
      have h0 : D P k (P.vertex σ0) = 0 := D_tight P σ0 l
      rw [heq, hσ0j] at h0; omega
    -- Find a crossing vertex `σ'` on `G` with `∑_{r ∈ I} D P r = 1` and `D P k = 1`.
    have hex_w : ∃ σ' : F.ConeIdx,
        D P g (P.vertex σ') = 0 ∧ (∑ r ∈ I, D P r (P.vertex σ') = 1) ∧ D P k (P.vertex σ') = 1 := by
      by_cases hkI : k ∈ I
      · obtain ⟨σ', hσ'g, hσ'k, hσ'j, hσ'rest⟩ := exists_crossing_on_facet hsum hpure hg hkI hj0J
        refine ⟨σ', hσ'g, ?_, hσ'k⟩
        rw [Finset.sum_eq_single k]
        · exact hσ'k
        · intro r hrI hrk
          exact hσ'rest r (hIsub hrI) hrk (fun h => (Finset.mem_sdiff.mp hj0J).2 (h ▸ hrI))
        · intro h; exact absurd hkI h
      · have hkJ : k ∈ J := Finset.mem_sdiff.mpr ⟨hlM, hkI⟩
        obtain ⟨σ', hσ'g, hσ'i, hσ'k, hσ'rest⟩ := exists_crossing_on_facet hsum hpure hg hi0I hkJ
        refine ⟨σ', hσ'g, ?_, hσ'k⟩
        rw [Finset.sum_eq_single i0]
        · exact hσ'i
        · intro r hrI hri
          exact hσ'rest r (hIsub hrI) hri (fun h => hkI (h ▸ hrI))
        · intro h; exact absurd hi0I h
    obtain ⟨σ', hσ'g, hσ'I, hσ'k⟩ := hex_w
    have hφ0 := hφ_expand (P.vertex σ')
    rw [hσ'g, hσ'I] at hφ0
    have hsum0 : ∑ m : Fin 4, a m * D P (F.coneRays σ0 m) (P.vertex σ') = 0 := by omega
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
      mul_nonneg (ha_nonneg m) (InP.vert P σ' _)).mp hsum0
    have hl0 := hall l (Finset.mem_univ l)
    change a l * D P k (P.vertex σ') = 0 at hl0
    rw [hσ'k, mul_one] at hl0
    exact hl0
  -- Hence for EVERY `l : Fin 4`, `a l ∈ {0, 1}`, and `a l = 1` implies `F.coneRays σ0 l ∉ M` and `l ≠ lg`.
  have ha_01 : ∀ l : Fin 4, a l = 0 ∨ a l = 1 := by
    intro l
    by_cases hllg : l = lg
    · left; rw [hllg, ha_lg]
    · by_cases hlM : F.coneRays σ0 l ∈ M
      · left; exact ha_mass l hlM
      · rcases hne_lg_not_one l hlM hllg with h0 | hm1
        · left; dsimp [a]; rw [hEg_ne l hllg, hδ_nonM l hlM, h0]; omega
        · right; dsimp [a]; rw [hEg_ne l hllg, hδ_nonM l hlM, hm1]; omega
  let T : Finset (Fin 4) := Finset.univ.filter fun l => a l = 1
  let R : Finset F.RayIdx := T.image (F.coneRays σ0)
  have hT_nonM : ∀ l ∈ T, F.coneRays σ0 l ∉ M ∧ l ≠ lg := by
    intro l hlT
    have ha1 : a l = 1 := (Finset.mem_filter.mp hlT).2
    refine ⟨fun hlM => by have := ha_mass l hlM; omega, fun hllg => by rw [hllg, ha_lg] at ha1; omega⟩
  have hR_disj : Disjoint R M := by
    rw [Finset.disjoint_left]
    intro r hrR hrM
    rcases Finset.mem_image.mp hrR with ⟨l, hlT, rfl⟩
    exact (hT_nonM l hlT).1 hrM
  have hg_notR : g ∉ R := by
    intro hgR
    rcases Finset.mem_image.mp hgR with ⟨l, hlT, hle⟩
    exact (hT_nonM l hlT).2 (F.coneRays_injective σ0 (hle.trans hlg.symm))
  -- Identity on `P`:
  have hP_id : ∀ x : Fin 4 → ℤ, D P g x + 1 - ∑ r ∈ I, D P r x = ∑ h ∈ R, D P h x := by
    intro x
    rw [hφ_expand x, Finset.sum_image (fun u _ v _ huv => F.coneRays_injective σ0 huv)]
    have h1 : ∑ l : Fin 4, a l * D P (F.coneRays σ0 l) x
        = ∑ l : Fin 4, if l ∈ T then D P (F.coneRays σ0 l) x else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hlT : l ∈ T
      · have ha1 : a l = 1 := (Finset.mem_filter.mp hlT).2; simp [hlT, ha1]
      · have ha0 : a l = 0 := (ha_01 l).resolve_right fun h1 =>
          hlT (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h1⟩)
        simp [hlT, ha0]
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  -- `1 ≤ R.card`: evaluate `hP_id` at a pure `j0`-vertex on `G`.
  have hR_ge1 : 1 ≤ R.card := by
    obtain ⟨_, σj, hσj2, hσjg⟩ := mem_sdiff_missedPure_iff.mp hj0J
    have h0I : ∑ r ∈ I, D P r (P.vertex σj) = 0 :=
      Finset.sum_eq_zero fun r hrI =>
        D_eq_zero_of_pure hsum hj0M (hIsub hrI)
          (fun h => (Finset.mem_sdiff.mp hj0J).2 (h ▸ hrI)) hσj2
    have h1 := hP_id (P.vertex σj)
    rw [hσjg, h0I] at h1
    by_contra hlt
    have hemp : R = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at h1
    omega
  -- `R.card ≤ 5 - M.card`: `T` is disjoint from `{lg}` and from the `M.card - 2` slots of `M \ {i0, j0}`.
  have hR_le : R.card ≤ 5 - M.card := by
    let S_used : Finset F.RayIdx := insert g ((M.erase i0).erase j0)
    have hS_sub : S_used ⊆ Finset.univ.image (F.coneRays σ0) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrM
      · exact Finset.mem_image.mpr ⟨lg, Finset.mem_univ lg, hlg⟩
      · have hr_ne_j : r ≠ j0 := Finset.ne_of_mem_erase hrM
        have hr1 := Finset.mem_of_mem_erase hrM
        have hr_ne_i : r ≠ i0 := Finset.ne_of_mem_erase hr1
        have hr_in_M : r ∈ M := Finset.mem_of_mem_erase hr1
        obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero (hσ0k r hr_in_M hr_ne_i hr_ne_j)
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩
    have hR_sub : R ⊆ Finset.univ.image (F.coneRays σ0) :=
      Finset.image_subset_image (Finset.subset_univ T)
    have hdisj_RS : Disjoint R S_used := by
      rw [Finset.disjoint_right]
      intro r hrS hrR
      rcases Finset.mem_insert.mp hrS with rfl | hrM
      · exact hg_notR hrR
      · exact Finset.disjoint_left.mp hR_disj hrR
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrM))
    have hunion := Finset.card_le_card (Finset.union_subset hR_sub hS_sub)
    rw [Finset.card_union_of_disjoint hdisj_RS,
        Finset.card_image_of_injective (s := Finset.univ) (F.coneRays_injective σ0),
        Finset.card_univ, Fintype.card_fin] at hunion
    have hg_not_er : g ∉ (M.erase i0).erase j0 := fun h =>
      hg (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hS_card : S_used.card = M.card - 1 := by
      dsimp [S_used]
      rw [Finset.card_insert_of_notMem hg_not_er,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij0.symm, hj0M⟩),
          Finset.card_erase_of_mem hi0M]
      have hge2 : 2 ≤ M.card := by
        have hsub : ({i0, j0} : Finset F.RayIdx) ⊆ M := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi0M
          · rwa [Finset.mem_singleton.mp hx']
        exact (Finset.card_pair hij0) ▸ Finset.card_le_card hsub
      omega
    omega
  -- Constant `B P = 1` and ray identity `F.ray g - ∑ i ∈ I, F.ray i = ∑ h ∈ R, F.ray h`:
  have hBP : ∑ i ∈ I, P.h i + ∑ h ∈ R, P.h h - P.h g = 1 := by
    have h0 := hP_id 0
    simp only [D, intPairing, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h0
    linarith
  have hray_id : F.ray g - ∑ i ∈ I, F.ray i = ∑ h ∈ R, F.ray h := by
    ext k
    have hk := hP_id (Pi.single k 1)
    have hpair : ∀ r : F.RayIdx, intPairing (F.ray r) (Pi.single k 1) = F.ray r k := by
      intro r; simp [intPairing, Pi.single_apply]
    simp only [D, hpair, Finset.sum_sub_distrib] at hk
    simp only [Pi.sub_apply, Finset.sum_apply]
    linarith
  -- Identity on EVERY `L : SmoothPolytopeD F`:
  have hL_id : ∀ (L : SmoothPolytopeD F) (x : Fin 4 → ℤ),
      D L g x + (∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g) - ∑ i ∈ I, D L i x
        = ∑ h ∈ R, D L h x := by
    intro L x
    have hpair_eq : intPairing (F.ray g) x - ∑ i ∈ I, intPairing (F.ray i) x
        = ∑ h ∈ R, intPairing (F.ray h) x := by
      have h1 : ∀ s : Finset F.RayIdx,
          ∑ r ∈ s, intPairing (F.ray r) x = ∑ k : Fin 4, (∑ r ∈ s, F.ray r k) * x k := by
        intro s; simp only [intPairing, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [h1 I, h1 R, intPairing, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun hray_id k
      simp only [Pi.sub_apply, Finset.sum_apply] at hk
      rw [← sub_mul, hk]
    simp only [D, Finset.sum_sub_distrib]
    linarith
  -- Vanishing of `R` and mass values on `L` at ANY crossing cone `σ` over `{i, j}` on `G`:
  have hcross : ∀ (L : SmoothPolytopeD F) (σ : F.ConeIdx) (i j : F.RayIdx),
      i ∈ I → j ∈ J → D P g (P.vertex σ) = 0 →
      D P i (P.vertex σ) = 1 → D P j (P.vertex σ) = 1 →
      (∀ h ∈ R, D L h (L.vertex σ) = 0) ∧
      D L i (L.vertex σ) = ∑ r ∈ I, L.h r + ∑ h ∈ R, L.h h - L.h g ∧
      D L j (L.vertex σ) = (∑ m ∈ M, L.h m) - (∑ r ∈ I, L.h r + ∑ h ∈ R, L.h h - L.h g) := by
    intro L σ i j hiI hjJ hσg hσi hσj
    have hiM := hIsub hiI
    have hjM := (Finset.mem_sdiff.mp hjJ).1
    have hij : i ≠ j := fun h => (Finset.mem_sdiff.mp hjJ).2 (h ▸ hiI)
    have hzerosP : ∀ k ∈ M, k ≠ i → k ≠ j → D P k (P.vertex σ) = 0 := by
      intro k hk hki hkj
      have htot := hsum (P.vertex σ)
      have hpair : ({i, j} : Finset F.RayIdx) ⊆ M := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hiM
        · rwa [Finset.mem_singleton.mp hx']
      have hsplit := Finset.sum_sdiff (f := fun r => D P r (P.vertex σ)) hpair
      rw [Finset.sum_pair hij, hσi, hσj] at hsplit
      have hsum0 : ∑ r ∈ M \ {i, j}, D P r (P.vertex σ) = 0 := by omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => InP.vert P σ r).mp hsum0 k
        (Finset.mem_sdiff.mpr ⟨hk, by simp [hki, hkj]⟩)
    have hI_valP : ∑ r ∈ I, D P r (P.vertex σ) = 1 := by
      rw [Finset.sum_eq_single i]
      · exact hσi
      · intro k hkI hki
        exact hzerosP k (hIsub hkI) hki (fun h => (Finset.mem_sdiff.mp hjJ).2 (h ▸ hkI))
      · intro h; exact absurd hiI h
    have hR0P : ∀ h ∈ R, D P h (P.vertex σ) = 0 := by
      have h1 := hP_id (P.vertex σ)
      rw [hσg, hI_valP] at h1
      have hsum0 : ∑ h ∈ R, D P h (P.vertex σ) = 0 := by omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun h _ => InP.vert P σ h).mp hsum0
    have hR0L : ∀ h ∈ R, D L h (L.vertex σ) = 0 := fun h hh => tight_transfer (hR0P h hh) L
    have hLg : D L g (L.vertex σ) = 0 := tight_transfer hσg L
    have hzerosL : ∀ k ∈ M, k ≠ i → k ≠ j → D L k (L.vertex σ) = 0 :=
      fun k hk hki hkj => tight_transfer (hzerosP k hk hki hkj) L
    have hI_valL : ∑ r ∈ I, D L r (L.vertex σ) = D L i (L.vertex σ) := by
      rw [Finset.sum_eq_single i]
      · intro k hkI hki
        exact hzerosL k (hIsub hkI) hki (fun h => (Finset.mem_sdiff.mp hjJ).2 (h ▸ hkI))
      · intro h; exact absurd hiI h
    have hIdL := hL_id L (L.vertex σ)
    rw [hLg, hI_valL, Finset.sum_eq_zero hR0L] at hIdL
    have hDiL : D L i (L.vertex σ) = ∑ r ∈ I, L.h r + ∑ h ∈ R, L.h h - L.h g := by omega
    have htotL := sum_D_eq_const hsum L (L.vertex σ)
    have hpair : ({i, j} : Finset F.RayIdx) ⊆ M := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiM
      · rwa [Finset.mem_singleton.mp hx']
    have hsplitL := Finset.sum_sdiff (f := fun r => D L r (L.vertex σ)) hpair
    rw [Finset.sum_pair hij] at hsplitL
    have hrestL : ∑ r ∈ M \ {i, j}, D L r (L.vertex σ) = 0 :=
      Finset.sum_eq_zero fun k hk =>
        hzerosL k (Finset.mem_sdiff.mp hk).1
          (fun h => (Finset.mem_sdiff.mp hk).2 (by simp [h]))
          (fun h => (Finset.mem_sdiff.mp hk).2 (by simp [h]))
    refine ⟨hR0L, hDiL, by omega⟩
  -- `0 < B L < C_L`:
  have hBL_bounds : ∀ L : SmoothPolytopeD F,
      1 ≤ ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g ∧
      ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g ≤ (∑ m ∈ M, L.h m) - 1 := by
    intro L
    obtain ⟨_, hDiL, hDjL⟩ := hcross L σ0 i0 j0 hi0I hj0J hσ0g hσ0i hσ0j
    have hni : ∀ l : Fin 4, F.coneRays σ0 l ≠ i0 := fun l hl => by
      have := D_tight P σ0 l; rw [hl, hσ0i] at this; omega
    have hnj : ∀ l : Fin 4, F.coneRays σ0 l ≠ j0 := fun l hl => by
      have := D_tight P σ0 l; rw [hl, hσ0j] at this; omega
    have hlti := L.vertex_strict σ0 i0 hni
    have hltj := L.vertex_strict σ0 j0 hnj
    unfold D at hDiL hDjL
    omega
  -- For every `i ∈ I`, releasing `g` at `σ_{i, j0}` gives a pure `i`-cone where all `h ∈ R` vanish.
  have hpure_R : ∀ i ∈ I, ∃ σ : F.ConeIdx, D P i (P.vertex σ) = 2 ∧ ∀ h ∈ R, D P h (P.vertex σ) = 0 := by
    intro i hiI
    have hiM := hIsub hiI
    have hij : i ≠ j0 := fun h => (Finset.mem_sdiff.mp hj0J).2 (h ▸ hiI)
    obtain ⟨σ, hσg, hσi, hσj, _⟩ := exists_crossing_on_facet hsum hpure hg hiI hj0J
    obtain ⟨hR0, _, _⟩ := hcross P σ i j0 hiI hj0J hσg hσi hσj
    obtain ⟨lg', hlg'⟩ := exists_coneRay_of_D_eq_zero hσg
    obtain ⟨htrich', ⟨l1', hl1'_notM, hl1'⟩, _⟩ :=
      crossing_steps_to_pure hsum hpure hiM hj0M hij hσi hσj
    have hl1'_eq : l1' = lg' := by
      by_contra hne
      obtain ⟨m, hm⟩ := F.adj_shares σ l1' lg' (Ne.symm hne)
      have hg_adj : D P g (P.vertex (F.adj σ l1')) = 0 := by
        rw [← hlg', ← hm]; exact D_tight P (F.adj σ l1') m
      exact (mem_missedPure_iff.mp hiI).2 (F.adj σ l1') ((htrich' l1' hl1'_notM).2.1 hl1').1 hg_adj
    refine ⟨F.adj σ lg', ?_, fun h hhR => ?_⟩
    · rw [← hl1'_eq]; exact ((htrich' l1' hl1'_notM).2.1 hl1').1
    · obtain ⟨lh, hlh⟩ := exists_coneRay_of_D_eq_zero (hR0 h hhR)
      have hne : lh ≠ lg' := fun heq => hg_notR (by rw [← hlg', ← heq, hlh]; exact hhR)
      obtain ⟨m, hm⟩ := F.adj_shares σ lg' lh hne
      rw [← hlh, ← hm]; exact D_tight P (F.adj σ lg') m
  -- If `2 ≤ R.card`, every `h ∈ R` vanishes on EVERY pure fiber `m ∈ M` (`missedPure M P h = ∅`).
  have hR_ge2 : 2 ≤ R.card → ∀ h ∈ R, missedPure M P h = ∅ := by
    intro hcard2 h hhR
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm_miss
    have hmM : m ∈ M := (mem_missedPure_iff.mp hm_miss).1
    by_cases hmI : m ∈ I
    · obtain ⟨σ, hσ2, hσR⟩ := hpure_R m hmI
      exact (mem_missedPure_iff.mp hm_miss).2 σ hσ2 (hσR h hhR)
    · have hmJ : m ∈ J := Finset.mem_sdiff.mpr ⟨hmM, hmI⟩
      have him : i0 ≠ m := fun heq => hmI (heq ▸ hi0I)
      obtain ⟨σ, hσg, hσi, hσm, _⟩ := exists_crossing_on_facet hsum hpure hg hi0I hmJ
      obtain ⟨hR0, _, _⟩ := hcross P σ i0 m hi0I hmJ hσg hσi hσm
      -- Pick `h' ∈ R` with `h' ≠ h`.
      have hne_er : (R.erase h).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hhR]; omega)
      obtain ⟨h', hh'er⟩ := hne_er
      have hh'ne : h' ≠ h := Finset.ne_of_mem_erase hh'er
      have hh'R : h' ∈ R := Finset.mem_of_mem_erase hh'er
      obtain ⟨lh, hlh⟩ := exists_coneRay_of_D_eq_zero (hR0 h hhR)
      obtain ⟨lh', hlh'⟩ := exists_coneRay_of_D_eq_zero (hR0 h' hh'R)
      have hll : lh ≠ lh' := fun heq => hh'ne (by rw [← hlh', ← heq, hlh])
      have hh'_notM : F.coneRays σ lh' ∉ M := by rw [hlh']; exact Finset.disjoint_left.mp hR_disj hh'R
      -- Evaluate `hP_id` on `F.adj σ lh'`: since `h'` increases by `L ≥ 1` while `g` and other `R` stay `0`,
      -- `y_I` decreases, so `-E F i0 (F.edgeStep σ lh') = -1`, reaching pure `m`!
      obtain ⟨htrich', _, _⟩ := crossing_steps_to_pure hsum hpure hi0M hmM him hσi hσm
      obtain ⟨lg', hlg'⟩ := exists_coneRay_of_D_eq_zero hσg
      have hne_g : lg' ≠ lh' := fun heq => hg_notR (by rw [← hlg', heq, hlh']; exact hh'R)
      obtain ⟨mg, hmg⟩ := F.adj_shares σ lh' lg' hne_g
      have hg_adj : D P g (P.vertex (F.adj σ lh')) = 0 := by rw [← hlg', ← hmg]; exact D_tight P (F.adj σ lh') mg
      -- `∑_{r ∈ R} D P r (P.vertex (F.adj σ lh')) ≥ D P h' = edgeLength ≥ 1`.
      have hsumR_pos : 1 ≤ ∑ r ∈ R, D P r (P.vertex (F.adj σ lh')) := by
        have h1 : D P h' (P.vertex (F.adj σ lh')) ≤ ∑ r ∈ R, D P r (P.vertex (F.adj σ lh')) :=
          Finset.single_le_sum (fun r _ => InP.vert P (F.adj σ lh') r) hh'R
        have hlen := P.edgeLength_pos σ lh'
        have heq : D P h' (P.vertex (F.adj σ lh')) = P.edgeLength σ lh' := by rw [← hlh']; rfl
        omega
      have hI_adj : ∑ r ∈ I, D P r (P.vertex (F.adj σ lh')) = 0 := by
        have hid := hP_id (P.vertex (F.adj σ lh'))
        rw [hg_adj] at hid
        have hge0 : 0 ≤ ∑ r ∈ I, D P r (P.vertex (F.adj σ lh')) :=
          Finset.sum_nonneg fun r _ => InP.vert P (F.adj σ lh') r
        omega
      have hDi_adj0 : D P i0 (P.vertex (F.adj σ lh')) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ => InP.vert P (F.adj σ lh') r).mp hI_adj i0 hi0I
      have hm1 : -E F i0 (F.edgeStep σ lh') = -1 := by
        have hstep : D P i0 (P.vertex (F.adj σ lh')) = 1 + P.edgeLength σ lh' * (-E F i0 (F.edgeStep σ lh')) := by
          rw [P.vertex_adj_eq σ lh', D_add, E_smul, hσi]; ring
        have hlen := P.edgeLength_pos σ lh'
        rcases (htrich' lh' hh'_notM).2.2.2.1 with h0 | h1 | hm1 <;> nlinarith
      have hm2 := ((htrich' lh' hh'_notM).2.2.1 hm1).1
      obtain ⟨mh, hmh⟩ := F.adj_shares σ lh' lh hll
      have hh_adj : D P h (P.vertex (F.adj σ lh')) = 0 := by rw [← hlh, ← hmh]; exact D_tight P (F.adj σ lh') mh
      exact (mem_missedPure_iff.mp hm_miss).2 (F.adj σ lh') hm2 hh_adj
  exact ⟨R, hR_disj, hg_notR, hR_ge1, hR_le, hray_id, hL_id, hBP, hBL_bounds, hcross, hpure_R, hR_ge2⟩

/-- Real version of the facet identity on any `L : SmoothPolytopeD F`. -/
lemma facet_identity_real {g : F.RayIdx} {I R : Finset F.RayIdx}
    (hray : F.ray g - ∑ i ∈ I, F.ray i = ∑ h ∈ R, F.ray h)
    (L : SmoothPolytopeD F) (x : Fin 4 → ℝ) :
    DR L g x + ((∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g : ℤ) : ℝ) - ∑ i ∈ I, DR L i x
      = ∑ h ∈ R, DR L h x := by
  have hpair : pairing (toReal (F.ray g)) x - ∑ i ∈ I, pairing (toReal (F.ray i)) x
      = ∑ h ∈ R, pairing (toReal (F.ray h)) x := by
    have h1 : ∀ s : Finset F.RayIdx,
        ∑ r ∈ s, pairing (toReal (F.ray r)) x = ∑ k : Fin 4, (∑ r ∈ s, (F.ray r k : ℝ)) * x k := by
      intro s; simp only [pairing, toReal, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [h1 I, h1 R, pairing, ← Finset.sum_sub_distrib]
    dsimp only [toReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := congrFun hray k
    simp only [Pi.sub_apply, Finset.sum_apply] at hk
    have hkr : (F.ray g k : ℝ) - ∑ i ∈ I, (F.ray i k : ℝ) = ∑ h ∈ R, (F.ray h k : ℝ) := by
      exact_mod_cast hk
    rw [← sub_mul, hkr]
  simp only [DR, Finset.sum_sub_distrib]
  push_cast
  linarith

/-- **Fiber minimum attainment (Lemma `identity`, part 2):**
    For `g ∉ M` with `I = missedPure M P g`, on EVERY real mass fiber `a` of `L` (`a ≥ 0`,
    `∑_{m ∈ M} a m = C_L`), the minimum of `DR L g` on the fiber is `0` when `I = ∅` and
    `max 0 (a_I - B_L)` when `I ≠ ∅`. -/
lemma fiber_min_attain_empty (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    (hne : M.Nonempty) (L : SmoothPolytopeD F)
    {g : F.RayIdx} (hI0 : missedPure M P g = ∅)
    (a : F.RayIdx → ℝ) (ha0 : ∀ m ∈ M, 0 ≤ a m)
    (hasum : ∑ m ∈ M, a m = ((∑ m ∈ M, L.h m : ℤ) : ℝ)) :
    ∃ x ∈ L.toSet, (∀ m ∈ M, DR L m x = a m) ∧ DR L g x = 0 := by
  classical
  let C : ℤ := ∑ m ∈ M, L.h m
  have hCpos : (0 : ℝ) < (C : ℝ) := by
    have h1 := sum_h_pos hsum L hne hpure
    have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h1
    linarith
  have hex : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2 ∧ D P g (P.vertex σ) = 0 := by
    intro m hm
    have hnotI : m ∉ missedPure M P g := by rw [hI0]; simp
    exact (mem_sdiff_missedPure_iff.mp (Finset.mem_sdiff.mpr ⟨hm, hnotI⟩)).2
  choose σm hσm using fun (m : M) => hex m.1 m.2
  let w : M → ℝ := fun m => a m.1 / (C : ℝ)
  have hw0 : ∀ m : M, 0 ≤ w m := fun m => div_nonneg (ha0 m.1 m.2) (le_of_lt hCpos)
  have hw1 : ∑ m : M, w m = 1 := by
    change ∑ m : M, a m.1 / (C : ℝ) = 1
    rw [← Finset.sum_div]
    have hs : ∑ m : M, a m.1 = (C : ℝ) := by
      rw [Finset.sum_coe_sort M a]; exact hasum
    rw [hs, div_self (ne_of_gt hCpos)]
  let x : Fin 4 → ℝ := ∑ m : M, w m • toReal (L.vertex (σm m))
  refine ⟨x, L.convex_toSet.sum_mem (fun m _ => hw0 m) hw1 (fun m _ => L.vertex_mem (σm m)), ?_, ?_⟩
  · intro m hm
    rw [DR_sum_convex Finset.univ L m w hw1]
    have hterm : ∀ k : M, w k * DR L m (toReal (L.vertex (σm k))) = if k.1 = m then a m else 0 := by
      intro k
      rw [DR_toReal]
      have htr := D_pure_transfer hsum L k.2 (hσm k).1
      by_cases hkm : k.1 = m
      · rw [ite_eq_left hkm, ← hkm, htr.1]
        dsimp [w]
        change a k.1 / (C : ℝ) * (C : ℝ) = a k.1
        exact div_mul_cancel₀ _ (ne_of_gt hCpos)
      · rw [ite_eq_right hkm, htr.2 m hm (Ne.symm hkm)]; simp
    rw [Finset.sum_congr rfl fun k _ => hterm k,
        Finset.sum_eq_single (⟨m, hm⟩ : M)]
    · simp
    · intro k _ hne'; simp [show k.1 ≠ m from fun h => hne' (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [DR_sum_convex Finset.univ L g w hw1]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [DR_toReal, tight_transfer (hσm k).2 L]; simp

lemma fiber_min_attain_nonempty (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    (L : SmoothPolytopeD F) {g : F.RayIdx} (hg : g ∉ M)
    (_hIne : (missedPure M P g).Nonempty)
    {R : Finset F.RayIdx}
    (hray : F.ray g - ∑ i ∈ missedPure M P g, F.ray i = ∑ h ∈ R, F.ray h)
    (hBL_bd : 1 ≤ ∑ i ∈ missedPure M P g, L.h i + ∑ h ∈ R, L.h h - L.h g ∧
              ∑ i ∈ missedPure M P g, L.h i + ∑ h ∈ R, L.h h - L.h g ≤ (∑ m ∈ M, L.h m) - 1)
    (hcross : ∀ (σ : F.ConeIdx) (i j : F.RayIdx),
      i ∈ missedPure M P g → j ∈ M \ missedPure M P g →
      D P g (P.vertex σ) = 0 → D P i (P.vertex σ) = 1 → D P j (P.vertex σ) = 1 →
      (∀ h ∈ R, D L h (L.vertex σ) = 0) ∧
      D L i (L.vertex σ) = ∑ r ∈ missedPure M P g, L.h r + ∑ h ∈ R, L.h h - L.h g ∧
      D L j (L.vertex σ) = (∑ m ∈ M, L.h m) - (∑ r ∈ missedPure M P g, L.h r + ∑ h ∈ R, L.h h - L.h g))
    (hpure_R : ∀ i ∈ missedPure M P g, ∃ σ : F.ConeIdx, D P i (P.vertex σ) = 2 ∧ ∀ h ∈ R, D P h (P.vertex σ) = 0)
    (a : F.RayIdx → ℝ) (ha0 : ∀ m ∈ M, 0 ≤ a m)
    (hasum : ∑ m ∈ M, a m = ((∑ m ∈ M, L.h m : ℤ) : ℝ)) :
    let I := missedPure M P g
    let B : ℤ := ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g
    (∀ x ∈ L.toSet, (∀ m ∈ M, DR L m x = a m) → max 0 ((∑ i ∈ I, a i) - (B : ℝ)) ≤ DR L g x) ∧
    (∃ x ∈ L.toSet, (∀ m ∈ M, DR L m x = a m) ∧ DR L g x = max 0 ((∑ i ∈ I, a i) - (B : ℝ))) := by
  classical
  intro I B
  let J := M \ I
  let C : ℤ := ∑ m ∈ M, L.h m
  have hIsub : I ⊆ M := Finset.filter_subset _ _
  have hJsub : J ⊆ M := Finset.sdiff_subset
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBL_bd.1
    linarith
  have hCBpos : (0 : ℝ) < (C : ℝ) - (B : ℝ) := by
    have : (1 : ℝ) ≤ (C : ℝ) - (B : ℝ) := by
      have h1 : (1 : ℤ) ≤ C - B := by dsimp [C, B, I]; omega
      exact_mod_cast h1
    linarith
  have hCpos : (0 : ℝ) < (C : ℝ) := by linarith
  have ha_split : (∑ i ∈ I, a i) + (∑ j ∈ J, a j) = (C : ℝ) := by
    have := Finset.sum_sdiff (f := a) hIsub
    linarith
  let aI : ℝ := ∑ i ∈ I, a i
  let aJ : ℝ := ∑ j ∈ J, a j
  -- Lower bound:
  have hlow : ∀ x ∈ L.toSet, (∀ m ∈ M, DR L m x = a m) → max 0 (aI - (B : ℝ)) ≤ DR L g x := by
    intro x hx hxm
    apply max_le
    · exact mem_toSet_iff_DR.mp hx g
    · have hid := facet_identity_real hray L x
      have hsumI : ∑ i ∈ I, DR L i x = aI :=
        Finset.sum_congr rfl fun i hi => hxm i (hIsub hi)
      have hsumR : 0 ≤ ∑ h ∈ R, DR L h x :=
        Finset.sum_nonneg fun h _ => mem_toSet_iff_DR.mp hx h
      change DR L g x + (B : ℝ) - ∑ i ∈ I, DR L i x = ∑ h ∈ R, DR L h x at hid
      linarith
  refine ⟨hlow, ?_⟩
  -- Pick crossing cones `σ_c i j` for all `i ∈ I, j ∈ J`:
  choose σ_c hσ_c using fun (p : I × J) => exists_crossing_on_facet hsum hpure hg p.1.2 p.2.2
  -- For any `p = (i, j)`, compute `DR L m` at `L.vertex (σ_c p)`:
  have hcross_DR : ∀ (p : I × J) (m : F.RayIdx), m ∈ M →
      DR L m (toReal (L.vertex (σ_c p))) =
        if m = p.1.1 then (B : ℝ) else if m = p.2.1 then (C : ℝ) - (B : ℝ) else 0 := by
    intro p m hmM
    rw [DR_toReal]
    have hcr := hcross (σ_c p) p.1.1 p.2.1 p.1.2 p.2.2 (hσ_c p).1 (hσ_c p).2.1 (hσ_c p).2.2.1
    by_cases hmi : m = p.1.1
    · rw [ite_eq_left hmi, hmi, hcr.2.1]
    · by_cases hmj : m = p.2.1
      · rw [ite_eq_right hmi, ite_eq_left hmj, hmj, hcr.2.2]
        dsimp [C, B, I]; push_cast; ring
      · rw [ite_eq_right hmi, ite_eq_right hmj, tight_transfer ((hσ_c p).2.2.2 m hmM hmi hmj) L, Int.cast_zero]
  rcases le_or_gt aI (B : ℝ) with hle | hgt
  · -- Case 1: `aI ≤ B`, so `max 0 (aI - B) = 0`. Combine `w_{ij}` and pure `j`-vertices on `G`.
    have hmax0 : max 0 (aI - (B : ℝ)) = 0 := max_eq_left (by linarith)
    rw [hmax0]
    have haJ_pos : 0 < aJ := by linarith
    choose σ_j hσ_j using fun (j : J) => (mem_sdiff_missedPure_iff.mp j.2).2
    let idxType := (I × J) ⊕ J
    let pts : idxType → Fin 4 → ℝ
      | Sum.inl p => toReal (L.vertex (σ_c p))
      | Sum.inr j => toReal (L.vertex (σ_j j))
    let w : idxType → ℝ
      | Sum.inl p => (a p.1.1 / (B : ℝ)) * (a p.2.1 / aJ)
      | Sum.inr j => (1 - aI / (B : ℝ)) * (a j.1 / aJ)
    have hw0 : ∀ t : idxType, 0 ≤ w t := by
      rintro (p | j)
      · exact mul_nonneg (div_nonneg (ha0 p.1.1 (hIsub p.1.2)) (le_of_lt hBpos))
          (div_nonneg (ha0 p.2.1 (hJsub p.2.2)) (le_of_lt haJ_pos))
      · have hle1 : aI / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr hle
        exact mul_nonneg (by linarith) (div_nonneg (ha0 j.1 (hJsub j.2)) (le_of_lt haJ_pos))
    have hsum_aI : ∑ i : I, a i.1 = aI := Finset.sum_coe_sort I a
    have hsum_aJ : ∑ j : J, a j.1 = aJ := Finset.sum_coe_sort J a
    have hw1 : ∑ t : idxType, w t = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hleft : ∑ i : I, ∑ j : J, (a i.1 / (B : ℝ)) * (a j.1 / aJ) = aI / (B : ℝ) := by
        calc ∑ i : I, ∑ j : J, (a i.1 / (B : ℝ)) * (a j.1 / aJ)
            = ∑ i : I, (a i.1 / (B : ℝ)) * (∑ j : J, a j.1 / aJ) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ i : I, a i.1 / (B : ℝ)) * ((∑ j : J, a j.1) / aJ) := by
              rw [← Finset.sum_div, ← Finset.sum_mul]
          _ = (aI / (B : ℝ)) * 1 := by
              rw [← Finset.sum_div, hsum_aI, hsum_aJ, div_self (ne_of_gt haJ_pos)]
          _ = aI / (B : ℝ) := mul_one _
      have hright : ∑ j : J, (1 - aI / (B : ℝ)) * (a j.1 / aJ) = 1 - aI / (B : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, hsum_aJ, div_self (ne_of_gt haJ_pos), mul_one]
      change (∑ i : I, ∑ j : J, (a i.1 / (B : ℝ)) * (a j.1 / aJ)) +
             (∑ j : J, (1 - aI / (B : ℝ)) * (a j.1 / aJ)) = 1
      rw [hleft, hright]; ring
    let x : Fin 4 → ℝ := ∑ t : idxType, w t • pts t
    have hx_mem : x ∈ L.toSet := L.convex_toSet.sum_mem (fun t _ => hw0 t) hw1 fun t _ => by
      rcases t with p | j <;> exact L.vertex_mem _
    refine ⟨x, hx_mem, ?_, ?_⟩
    · intro m hmM
      rw [DR_sum_convex Finset.univ L m w hw1, Fintype.sum_sum_type, Fintype.sum_prod_type]
      by_cases hmI : m ∈ I
      · have hright0 : ∑ j : J, w (Sum.inr j) * DR L m (pts (Sum.inr j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          dsimp [pts]; rw [DR_toReal]
          have hne : m ≠ j.1 := fun h => (Finset.mem_sdiff.mp j.2).2 (h ▸ hmI)
          rw [(D_pure_transfer hsum L (hJsub j.2) (hσ_j j).1).2 m hmM hne]; simp
        have hleft : ∑ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j))) = a m := by
          rw [Finset.sum_eq_single (⟨m, hmI⟩ : I)]
          · have hterm : ∀ j : J, w (Sum.inl (⟨m, hmI⟩, j)) * DR L m (pts (Sum.inl (⟨m, hmI⟩, j)))
                = a m * (a j.1 / aJ) := by
              intro j
              dsimp [w, pts]
              rw [hcross_DR (⟨m, hmI⟩, j) m hmM, ite_eq_left rfl]
              field_simp [ne_of_gt hBpos]
            rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, ← Finset.sum_div,
                hsum_aJ, div_self (ne_of_gt haJ_pos), mul_one]
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ => ?_
            dsimp [pts]; rw [hcross_DR (i, j) m hmM]
            have hmi : m ≠ i.1 := fun h => hne (Subtype.ext h.symm)
            have hmj : m ≠ j.1 := fun h => (Finset.mem_sdiff.mp j.2).2 (h ▸ hmI)
            simp [hmi, hmj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hleft, hright0, add_zero]
      · have hmJ : m ∈ J := Finset.mem_sdiff.mpr ⟨hmM, hmI⟩
        have hleft : ∑ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j)))
            = (aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) * (a m / aJ) := by
          have hinner : ∀ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j)))
              = (a i.1 / (B : ℝ)) * (a m / aJ) * ((C : ℝ) - (B : ℝ)) := by
            intro i
            rw [Finset.sum_eq_single (⟨m, hmJ⟩ : J)]
            · dsimp [w, pts]
              have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
              rw [hcross_DR (i, ⟨m, hmJ⟩) m hmM, ite_eq_right hmi, ite_eq_left rfl]
            · intro j _ hne
              dsimp [pts]; rw [hcross_DR (i, j) m hmM]
              have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
              have hmj : m ≠ j.1 := fun h => hne (Subtype.ext h.symm)
              simp [hmi, hmj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun i _ => hinner i]
          calc ∑ i : I, (a i.1 / (B : ℝ)) * (a m / aJ) * ((C : ℝ) - (B : ℝ))
              = (∑ i : I, a i.1 / (B : ℝ)) * ((a m / aJ) * ((C : ℝ) - (B : ℝ))) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = (aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) * (a m / aJ) := by
                rw [← Finset.sum_div, hsum_aI]; ring
        have hright : ∑ j : J, w (Sum.inr j) * DR L m (pts (Sum.inr j))
            = (1 - aI / (B : ℝ)) * (C : ℝ) * (a m / aJ) := by
          rw [Finset.sum_eq_single (⟨m, hmJ⟩ : J)]
          · dsimp [w, pts]; rw [DR_toReal, (D_pure_transfer hsum L hmM (hσ_j ⟨m, hmJ⟩).1).1]; ring
          · intro j _ hne
            dsimp [pts]; rw [DR_toReal]
            have hmj : m ≠ j.1 := fun h => hne (Subtype.ext h.symm)
            rw [(D_pure_transfer hsum L (hJsub j.2) (hσ_j j).1).2 m hmM hmj]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hleft, hright]
        have hC_eq : (aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) + (1 - aI / (B : ℝ)) * (C : ℝ) = aJ := by
          have : (aI / (B : ℝ)) * (B : ℝ) = aI := div_mul_cancel₀ _ (ne_of_gt hBpos)
          linarith
        calc (aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) * (a m / aJ) + (1 - aI / (B : ℝ)) * (C : ℝ) * (a m / aJ)
            = ((aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) + (1 - aI / (B : ℝ)) * (C : ℝ)) * (a m / aJ) := by ring
          _ = aJ * (a m / aJ) := by rw [hC_eq]
          _ = a m := mul_div_cancel₀ _ (ne_of_gt haJ_pos)
    · rw [DR_sum_convex Finset.univ L g w hw1]
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases t with p | j
      · dsimp [pts]; rw [DR_toReal, tight_transfer (hσ_c p).1 L]; simp
      · dsimp [pts]; rw [DR_toReal, tight_transfer (hσ_j j).2 L]; simp
  · -- Case 2: `B < aI`, so `max 0 (aI - B) = aI - B`. Combine `w_{ij}` and pure `i`-vertices on `R = 0`.
    have hmax_pos : max 0 (aI - (B : ℝ)) = aI - (B : ℝ) := max_eq_right (by linarith)
    rw [hmax_pos]
    have haI_pos : 0 < aI := by linarith
    have haJ_le : aJ ≤ (C : ℝ) - (B : ℝ) := by linarith
    choose σ_i hσ_i using fun (i : I) => hpure_R i.1 i.2
    let idxType := (I × J) ⊕ I
    let pts : idxType → Fin 4 → ℝ
      | Sum.inl p => toReal (L.vertex (σ_c p))
      | Sum.inr i => toReal (L.vertex (σ_i i))
    let w : idxType → ℝ
      | Sum.inl p => (a p.2.1 / ((C : ℝ) - (B : ℝ))) * (a p.1.1 / aI)
      | Sum.inr i => (1 - aJ / ((C : ℝ) - (B : ℝ))) * (a i.1 / aI)
    have hw0 : ∀ t : idxType, 0 ≤ w t := by
      rintro (p | i)
      · exact mul_nonneg (div_nonneg (ha0 p.2.1 (hJsub p.2.2)) (le_of_lt hCBpos))
          (div_nonneg (ha0 p.1.1 (hIsub p.1.2)) (le_of_lt haI_pos))
      · have hle1 : aJ / ((C : ℝ) - (B : ℝ)) ≤ 1 := (div_le_one hCBpos).mpr haJ_le
        exact mul_nonneg (by linarith) (div_nonneg (ha0 i.1 (hIsub i.2)) (le_of_lt haI_pos))
    have hsum_aI : ∑ i : I, a i.1 = aI := Finset.sum_coe_sort I a
    have hsum_aJ : ∑ j : J, a j.1 = aJ := Finset.sum_coe_sort J a
    have hw1 : ∑ t : idxType, w t = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hleft : ∑ i : I, ∑ j : J, (a j.1 / ((C : ℝ) - (B : ℝ))) * (a i.1 / aI)
          = aJ / ((C : ℝ) - (B : ℝ)) := by
        calc ∑ i : I, ∑ j : J, (a j.1 / ((C : ℝ) - (B : ℝ))) * (a i.1 / aI)
            = ∑ i : I, (∑ j : J, a j.1 / ((C : ℝ) - (B : ℝ))) * (a i.1 / aI) :=
              Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
          _ = (aJ / ((C : ℝ) - (B : ℝ))) * (∑ i : I, a i.1 / aI) := by
              rw [← Finset.sum_div, hsum_aJ, ← Finset.mul_sum]
          _ = (aJ / ((C : ℝ) - (B : ℝ))) * 1 := by
              rw [← Finset.sum_div, hsum_aI, div_self (ne_of_gt haI_pos)]
          _ = aJ / ((C : ℝ) - (B : ℝ)) := mul_one _
      have hright : ∑ i : I, (1 - aJ / ((C : ℝ) - (B : ℝ))) * (a i.1 / aI)
          = 1 - aJ / ((C : ℝ) - (B : ℝ)) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, hsum_aI, div_self (ne_of_gt haI_pos), mul_one]
      change (∑ i : I, ∑ j : J, (a j.1 / ((C : ℝ) - (B : ℝ))) * (a i.1 / aI)) +
             (∑ i : I, (1 - aJ / ((C : ℝ) - (B : ℝ))) * (a i.1 / aI)) = 1
      rw [hleft, hright]; ring
    let x : Fin 4 → ℝ := ∑ t : idxType, w t • pts t
    have hx_mem : x ∈ L.toSet := L.convex_toSet.sum_mem (fun t _ => hw0 t) hw1 fun t _ => by
      rcases t with p | i <;> exact L.vertex_mem _
    have hx_mass : ∀ m ∈ M, DR L m x = a m := by
      intro m hmM
      rw [DR_sum_convex Finset.univ L m w hw1, Fintype.sum_sum_type, Fintype.sum_prod_type]
      by_cases hmI : m ∈ I
      · have hleft : ∑ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j)))
            = (aJ / ((C : ℝ) - (B : ℝ))) * (B : ℝ) * (a m / aI) := by
          rw [Finset.sum_eq_single (⟨m, hmI⟩ : I)]
          · have hterm : ∀ j : J, w (Sum.inl (⟨m, hmI⟩, j)) * DR L m (pts (Sum.inl (⟨m, hmI⟩, j)))
                = (a j.1 / ((C : ℝ) - (B : ℝ))) * ((B : ℝ) * (a m / aI)) := by
              intro j; dsimp [w, pts]
              rw [hcross_DR (⟨m, hmI⟩, j) m hmM, ite_eq_left rfl]; ring
            rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, ← Finset.sum_div, hsum_aJ]; ring
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ => ?_
            dsimp [pts]; rw [hcross_DR (i, j) m hmM]
            have hmi : m ≠ i.1 := fun h => hne (Subtype.ext h.symm)
            have hmj : m ≠ j.1 := fun h => (Finset.mem_sdiff.mp j.2).2 (h ▸ hmI)
            simp [hmi, hmj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hright : ∑ i : I, w (Sum.inr i) * DR L m (pts (Sum.inr i))
            = (1 - aJ / ((C : ℝ) - (B : ℝ))) * (C : ℝ) * (a m / aI) := by
          rw [Finset.sum_eq_single (⟨m, hmI⟩ : I)]
          · dsimp [w, pts]; rw [DR_toReal, (D_pure_transfer hsum L hmM (hσ_i ⟨m, hmI⟩).1).1]; ring
          · intro i _ hne
            dsimp [pts]; rw [DR_toReal]
            have hmi : m ≠ i.1 := fun h => hne (Subtype.ext h.symm)
            rw [(D_pure_transfer hsum L (hIsub i.2) (hσ_i i).1).2 m hmM hmi]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hleft, hright]
        have hC_eq : (aJ / ((C : ℝ) - (B : ℝ))) * (B : ℝ) + (1 - aJ / ((C : ℝ) - (B : ℝ))) * (C : ℝ) = aI := by
          have : (aJ / ((C : ℝ) - (B : ℝ))) * ((C : ℝ) - (B : ℝ)) = aJ :=
            div_mul_cancel₀ _ (ne_of_gt hCBpos)
          linarith
        calc (aJ / ((C : ℝ) - (B : ℝ))) * (B : ℝ) * (a m / aI) +
                (1 - aJ / ((C : ℝ) - (B : ℝ))) * (C : ℝ) * (a m / aI)
            = ((aJ / ((C : ℝ) - (B : ℝ))) * (B : ℝ) + (1 - aJ / ((C : ℝ) - (B : ℝ))) * (C : ℝ)) * (a m / aI) := by ring
          _ = aI * (a m / aI) := by rw [hC_eq]
          _ = a m := mul_div_cancel₀ _ (ne_of_gt haI_pos)
      · have hmJ : m ∈ J := Finset.mem_sdiff.mpr ⟨hmM, hmI⟩
        have hright0 : ∑ i : I, w (Sum.inr i) * DR L m (pts (Sum.inr i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          dsimp [pts]; rw [DR_toReal]
          have hne : m ≠ i.1 := fun h => hmI (h ▸ i.2)
          rw [(D_pure_transfer hsum L (hIsub i.2) (hσ_i i).1).2 m hmM hne]; simp
        have hleft : ∑ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j))) = a m := by
          have hinner : ∀ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j)))
              = a m * (a i.1 / aI) := by
            intro i
            rw [Finset.sum_eq_single (⟨m, hmJ⟩ : J)]
            · dsimp [w, pts]
              have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
              rw [hcross_DR (i, ⟨m, hmJ⟩) m hmM, ite_eq_right hmi, ite_eq_left rfl]
              field_simp [ne_of_gt hCBpos]
            · intro j _ hne
              dsimp [pts]; rw [hcross_DR (i, j) m hmM]
              have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
              have hmj : m ≠ j.1 := fun h => hne (Subtype.ext h.symm)
              simp [hmi, hmj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum, ← Finset.sum_div,
              hsum_aI, div_self (ne_of_gt haI_pos), mul_one]
        rw [hleft, hright0, add_zero]
    refine ⟨x, hx_mem, hx_mass, ?_⟩
    have hid := facet_identity_real hray L x
    have hsumI : ∑ i ∈ I, DR L i x = aI := Finset.sum_congr rfl fun i hi => hx_mass i (hIsub hi)
    have hsumR0 : ∑ h ∈ R, DR L h x = 0 := by
      refine Finset.sum_eq_zero fun h hhR => ?_
      rw [DR_sum_convex Finset.univ L h w hw1]
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases t with p | i
      · dsimp [pts]; rw [DR_toReal,
          (hcross (σ_c p) p.1.1 p.2.1 p.1.2 p.2.2 (hσ_c p).1 (hσ_c p).2.1 (hσ_c p).2.2.1).1 h hhR]
        simp
      · dsimp [pts]; rw [DR_toReal, tight_transfer ((hσ_i i).2 h hhR) L]; simp
    change DR L g x + (B : ℝ) - ∑ i ∈ I, DR L i x = ∑ h ∈ R, DR L h x at hid
    linarith

/-- The elementary `≤ 1` excess inequality from Appendix A.3:
    for `0 ≤ aI ≤ 2` and any integers `bI, BQ`,
    `max 0 (aI - 1) + max 0 (bI - BQ) ≤ max 0 (aI + bI - 1 - BQ) + 1`. -/
lemma excess_le_one {aI bI BQ : ℤ} (ha0 : 0 ≤ aI) (ha2 : aI ≤ 2) :
    max 0 (aI - 1) + max 0 (bI - BQ) ≤ max 0 (aI + bI - 1 - BQ) + 1 := by
  omega

/-- Combined interior-slack lower bound for any non-mass facet `g ∉ M`:
    for any integral mass split `Z = a + b` (`0 ≤ a ≤ Z`, `∑ a = 2`),
    the sum of fiber minimum gaps on `P_a` and `Q_b` is at most `D (P.add Q) g z`. -/
lemma gap_sum_le_D_interior
    {z : Fin 4 → ℤ} (hz_int : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    {g : F.RayIdx}
    (a b : F.RayIdx → ℤ) (ha0 : ∀ m ∈ M, 0 ≤ a m) (hasum : ∑ m ∈ M, a m = 2)
    (hab : ∀ m ∈ M, a m + b m = D (P.add Q) m z)
    {R : Finset F.RayIdx} (hR1 : 1 ≤ R.card)
    (hBP : ∑ i ∈ missedPure M P g, P.h i + ∑ h ∈ R, P.h h - P.h g = 1)
    (hPQ_id : D (P.add Q) g z +
        (∑ i ∈ missedPure M P g, (P.add Q).h i + ∑ h ∈ R, (P.add Q).h h - (P.add Q).h g) -
        ∑ i ∈ missedPure M P g, D (P.add Q) i z = ∑ h ∈ R, D (P.add Q) h z) :
    let I := missedPure M P g
    let BQ : ℤ := ∑ i ∈ I, Q.h i + ∑ h ∈ R, Q.h h - Q.h g
    max 0 ((∑ i ∈ I, a i) - 1) + max 0 ((∑ i ∈ I, b i) - BQ) ≤ D (P.add Q) g z := by
  intro I BQ
  have hIsub : I ⊆ M := Finset.filter_subset _ _
  have haI0 : 0 ≤ ∑ i ∈ I, a i := Finset.sum_nonneg fun i hi => ha0 i (hIsub hi)
  have haI2 : ∑ i ∈ I, a i ≤ 2 := by
    rw [← hasum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hIsub fun m hm _ => ha0 m hm
  have hZI : ∑ i ∈ I, D (P.add Q) i z = (∑ i ∈ I, a i) + (∑ i ∈ I, b i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (hab i (hIsub hi)).symm
  have hBPQ : ∑ i ∈ I, (P.add Q).h i + ∑ h ∈ R, (P.add Q).h h - (P.add Q).h g = 1 + BQ := by
    have h1 : ∑ i ∈ I, (P.add Q).h i = (∑ i ∈ I, P.h i) + (∑ i ∈ I, Q.h i) :=
      Finset.sum_add_distrib
    have h2 : ∑ h ∈ R, (P.add Q).h h = (∑ h ∈ R, P.h h) + (∑ h ∈ R, Q.h h) :=
      Finset.sum_add_distrib
    change ∑ i ∈ I, (P.add Q).h i + ∑ h ∈ R, (P.add Q).h h - (P.h g + Q.h g) = 1 + BQ
    dsimp [BQ]; linarith
  have hsumR_ge1 : 1 ≤ ∑ h ∈ R, D (P.add Q) h z := by
    have hle : (R.card : ℤ) ≤ ∑ h ∈ R, D (P.add Q) h z := by
      calc (R.card : ℤ) = ∑ _h ∈ R, (1 : ℤ) := by simp
        _ ≤ ∑ h ∈ R, D (P.add Q) h z := Finset.sum_le_sum fun h _ => hz_int h
    omega
  have hg_ge : max 0 ((∑ i ∈ I, a i) + (∑ i ∈ I, b i) - 1 - BQ) + 1 ≤ D (P.add Q) g z := by
    have h1 := hz_int g
    rw [hBPQ, hZI] at hPQ_id
    omega
  exact (excess_le_one haI0 haI2).trans hg_ge

end FacetIdentity

/-! ### 3. Case `f = 1` (`|M| = 4`, `s = 3`): 1D Fiber Splitting -/

section FiberDimOne

variable {F : SmoothFanD 4}

/-- Split the target integer mass vector `Z m = D (P.add Q) m z` into `a + b` with
    `0 ≤ a m`, `0 ≤ b m`, `∑ a = 2`, `∑ b = C`. -/
lemma split_mass_vec {P Q : SmoothPolytopeD F} {M : Finset F.RayIdx}
    (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hne : M.Nonempty)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) :
    ∃ a b : F.RayIdx → ℤ,
      (∀ m ∈ M, 0 ≤ a m) ∧ (∀ m ∈ M, 0 ≤ b m) ∧
      (∀ m ∈ M, a m + b m = D (P.add Q) m z) ∧
      (∑ m ∈ M, a m = 2) ∧ (∑ m ∈ M, b m = ∑ m ∈ M, Q.h m) := by
  have hZ_sum : ∑ m ∈ M, D (P.add Q) m z = 2 + ∑ m ∈ M, Q.h m := by
    have h1 := sum_D_eq_const hsum (P.add Q) z
    have h2 : ∑ m ∈ M, (P.add Q).h m = (∑ m ∈ M, P.h m) + (∑ m ∈ M, Q.h m) := Finset.sum_add_distrib
    rw [h1, h2, sum_h_eq_two hsum]
  have hC_pos := sum_h_pos hsum Q hne hpure
  obtain ⟨a, ha_bd, ha_sum⟩ := greedy_int_alloc M (fun m => D (P.add Q) m z)
    (fun m _ => hz m) 2 (by omega) (by omega)
  refine ⟨a, fun m => D (P.add Q) m z - a m,
    fun m hm => (ha_bd m hm).1,
    fun m hm => by dsimp only; have := (ha_bd m hm).2; omega,
    fun m _ => by dsimp only; omega,
    ha_sum, ?_⟩
  rw [Finset.sum_sub_distrib, hZ_sum, ha_sum]; omega

/-- **Appendix A.3 (`f = 1`, `|M| = 4`, `s = 3`):**
    If `|M| = 4`, every `m ∈ M` has a pure vertex on `P`, and `z` is interior to `P + Q`,
    then `Split P Q z`. -/
theorem narrow_fiber_dim_one {P Q : SmoothPolytopeD F} {M : Finset F.RayIdx}
    (hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2)
    (hcard4 : M.card = 4)
    (hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2)
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (hz_int : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) :
    Split P Q z := by
  classical
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  rcases hMne with ⟨m0, hm0⟩
  have hMne : M.Nonempty := ⟨m0, hm0⟩
  obtain ⟨σ0, hσ0⟩ := hpure m0 hm0
  -- Exactly 3 of the 4 cone rays of `σ0` belong to `M.erase m0`, leaving one kernel slot `jK`.
  have hM_in_σ0 : ∀ m ∈ M.erase m0, ∃ j : Fin 4, F.coneRays σ0 j = m := by
    intro m hm
    exact exists_coneRay_of_D_eq_zero
      (D_eq_zero_of_pure hsum hm0 (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm) hσ0)
  let massSlots : Finset (Fin 4) := Finset.univ.filter fun j => F.coneRays σ0 j ∈ M
  have hmass_img : massSlots.image (F.coneRays σ0) = M.erase m0 := by
    ext r
    simp only [Finset.mem_image, massSlots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨j, hjM, rfl⟩
      refine ⟨fun heq => ?_, hjM⟩
      have := D_tight P σ0 j; rw [heq, hσ0] at this; omega
    · rintro ⟨hne, hrM⟩
      obtain ⟨j, hj⟩ := hM_in_σ0 r (Finset.mem_erase.mpr ⟨hne, hrM⟩)
      exact ⟨j, hj ▸ hrM, hj⟩
  have hmass_card : massSlots.card = 3 := by
    have h1 := congrArg Finset.card hmass_img
    rw [Finset.card_image_of_injective _ (F.coneRays_injective σ0),
        Finset.card_erase_of_mem hm0, hcard4] at h1
    exact h1
  have hker_card : (Finset.univ \ massSlots).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hmass_card]
  obtain ⟨jK, hjK_eq⟩ := Finset.card_eq_one.mp hker_card
  have hjK_notM : F.coneRays σ0 jK ∉ M := by
    have hmem : jK ∈ Finset.univ \ massSlots := hjK_eq ▸ Finset.mem_singleton_self jK
    simpa [massSlots] using (Finset.mem_sdiff.mp hmem).2
  have hother_M : ∀ j : Fin 4, j ≠ jK → F.coneRays σ0 j ∈ M := by
    intro j hj
    by_contra hnot
    have hmem : j ∈ Finset.univ \ massSlots :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [massSlots, hnot]⟩
    rw [hjK_eq, Finset.mem_singleton] at hmem
    exact hj hmem
  let kerStep : Fin 4 → ℤ := F.edgeStep σ0 jK
  -- Every mass ray `m ∈ M` pairs to `0` with `kerStep`.
  have hEm_ker : ∀ m ∈ M, E F m kerStep = 0 := by
    intro m hm
    by_cases hmm0 : m = m0
    · subst hmm0
      have htot := sum_E_eq_zero hsum kerStep
      rw [← Finset.add_sum_erase _ _ hm] at htot
      have hrest : ∑ k ∈ M.erase m, E F k kerStep = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        obtain ⟨j, hj⟩ := hM_in_σ0 k hk
        have hjk : j ≠ jK := fun heq => hjK_notM (by rw [← heq, hj]; exact Finset.mem_of_mem_erase hk)
        rw [← hj]; simpa [E, kerStep, hjk] using F.intPairing_coneRay_edgeStep σ0 j jK
      omega
    · obtain ⟨j, hj⟩ := hM_in_σ0 m (Finset.mem_erase.mpr ⟨hmm0, hm⟩)
      have hjk : j ≠ jK := fun heq => hjK_notM (by rw [← heq, hj]; exact hm)
      rw [← hj]; simpa [E, kerStep, hjk] using F.intPairing_coneRay_edgeStep σ0 j jK
  -- The two opposite kernel directions: `rNeg` (`E = -1`) and `rPos` (`E = +1`).
  let rNeg : F.RayIdx := F.coneRays σ0 jK
  let rPos : F.RayIdx := oppRay F σ0 jK
  have hrNeg_notM : rNeg ∉ M := hjK_notM
  have hrPos_notM : rPos ∉ M := fun hM => by
    have h0 := hEm_ker rPos hM
    have h1 := E_oppRay_edgeStep F σ0 jK
    change E F rPos kerStep = 1 at h1
    omega
  have hE_rNeg : E F rNeg kerStep = -1 := by
    simpa [E, rNeg, kerStep] using F.intPairing_coneRay_edgeStep σ0 jK jK
  have hE_rPos : E F rPos kerStep = 1 := E_oppRay_edgeStep F σ0 jK
  -- Integral lifting/splitting at `σ0`:
  let liftL (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (u : ℤ) : Fin 4 → ℤ :=
    chartPt L σ0 fun j => if j = jK then u else a (F.coneRays σ0 j)
  let liftLR (L : SmoothPolytopeD F) (a : F.RayIdx → ℝ) (u : ℝ) : Fin 4 → ℝ :=
    chartPtR L σ0 fun j => if j = jK then u else a (F.coneRays σ0 j)
  -- For any `x : Fin 4 → ℝ` with `DR L m x = a m` (`m ∈ M`), `x = liftLR L a (DR L rNeg x)`.
  have hEq_liftLR : ∀ (L : SmoothPolytopeD F) (a : F.RayIdx → ℝ) (x : Fin 4 → ℝ),
      (∀ m ∈ M, DR L m x = a m) → x = liftLR L a (DR L rNeg x) := by
    intro L a x hxm
    rw [← chartPtR_coords L σ0 x]
    congr 1; ext j
    by_cases hj : j = jK
    · subst hj; simp [rNeg]
    · simp only [ite_eq_right hj]; exact hxm _ (hother_M j hj)
  -- Compute `DR L r (liftLR L a u)` as `H_L(a, r) - E F r kerStep * u`.
  let baseH (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (r : F.RayIdx) : ℤ :=
    D L r (L.vertex σ0) + ∑ j ∈ Finset.univ.erase jK, (-E F r (F.edgeStep σ0 j)) * a (F.coneRays σ0 j)
  have hDR_liftLR : ∀ (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (r : F.RayIdx) (u : ℝ),
      DR L r (liftLR L (fun m => (a m : ℝ)) u) = (baseH L a r : ℝ) - (E F r kerStep : ℝ) * u := by
    intro L a r u
    rw [DR_expand_at_cone L σ0 r]
    dsimp only [liftLR]
    simp only [DR_chartPtR_coneRay]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jK)]
    simp only [↓reduceIte]
    have hrest : ∑ l ∈ Finset.univ.erase jK,
          (-(E F r (F.edgeStep σ0 l)) : ℝ) * (if l = jK then u else (a (F.coneRays σ0 l) : ℝ))
        = ∑ l ∈ Finset.univ.erase jK, (-(E F r (F.edgeStep σ0 l)) : ℝ) * (a (F.coneRays σ0 l) : ℝ) := by
      refine Finset.sum_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
    rw [hrest]
    dsimp only [baseH, kerStep]
    push_cast
    ring
  have hD_liftL : ∀ (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (r : F.RayIdx) (u : ℤ),
      D L r (liftL L a u) = baseH L a r - E F r kerStep * u := by
    intro L a r u
    have h := hDR_liftLR L a r (u : ℝ)
    have hlift : toReal (liftL L a u) = liftLR L (fun m => (a m : ℝ)) (u : ℝ) := by
      dsimp only [liftL, liftLR]; rw [toReal_chartPt]; congr 1; ext j; split_ifs <;> rfl
    rw [← hlift, DR_toReal] at h
    exact_mod_cast h
  -- Split `Z = a + b` integrally!
  obtain ⟨a, b, ha0, hb0, hab, hasum, hbsum⟩ := split_mass_vec hsum hMne hpure hz
  have hasumP : ∑ m ∈ M, a m = ∑ m ∈ M, P.h m := by rw [hasum, sum_h_eq_two hsum]
  -- Helper: get the `P`-gap and `Q`-gap for a non-mass ray `r ∉ M`, with `gapP + gapQ ≤ D (P.add Q) r z`.
  have hgaps : ∀ r : F.RayIdx, r ∉ M →
      ∃ gapP gapQ : ℤ,
        (∀ x ∈ P.toSet, (∀ m ∈ M, DR P m x = (a m : ℝ)) → (gapP : ℝ) ≤ DR P r x) ∧
        (∃ x ∈ P.toSet, (∀ m ∈ M, DR P m x = (a m : ℝ)) ∧ DR P r x = (gapP : ℝ)) ∧
        (∀ x ∈ Q.toSet, (∀ m ∈ M, DR Q m x = (b m : ℝ)) → (gapQ : ℝ) ≤ DR Q r x) ∧
        (∃ x ∈ Q.toSet, (∀ m ∈ M, DR Q m x = (b m : ℝ)) ∧ DR Q r x = (gapQ : ℝ)) ∧
        gapP + gapQ ≤ D (P.add Q) r z := by
    intro r hr
    by_cases hI0 : missedPure M P r = ∅
    · obtain ⟨xP, hxP, hxPm, hxPr⟩ := fiber_min_attain_empty hsum hpure hMne P hI0
        (fun m => (a m : ℝ)) (fun m hm => by exact_mod_cast ha0 m hm) (by exact_mod_cast hasumP)
      obtain ⟨xQ, hxQ, hxQm, hxQr⟩ := fiber_min_attain_empty hsum hpure hMne Q hI0
        (fun m => (b m : ℝ)) (fun m hm => by exact_mod_cast hb0 m hm) (by exact_mod_cast hbsum)
      refine ⟨0, 0,
        fun x hx _ => by simpa using mem_toSet_iff_DR.mp hx r,
        ⟨xP, hxP, hxPm, by simpa using hxPr⟩,
        fun x hx _ => by simpa using mem_toSet_iff_DR.mp hx r,
        ⟨xQ, hxQ, hxQm, by simpa using hxQr⟩,
        by have := hz_int r; omega⟩
    · have hIne : (missedPure M P r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hI0
      obtain ⟨R, _, _, hR1, _, hray, hLid, hBP, hBL, hcross, hpure_R, _⟩ :=
        facet_identity_struct hsum hpure hr hIne
      let I := missedPure M P r
      let BQ : ℤ := ∑ i ∈ I, Q.h i + ∑ h ∈ R, Q.h h - Q.h r
      let gapP : ℤ := max 0 ((∑ i ∈ I, a i) - 1)
      let gapQ : ℤ := max 0 ((∑ i ∈ I, b i) - BQ)
      have hPfa := fiber_min_attain_nonempty hsum hpure P hr hIne hray (hBL P)
        (fun σ i j hi hj hg hi1 hj1 => hcross P σ i j hi hj hg hi1 hj1) hpure_R
        (fun m => (a m : ℝ)) (fun m hm => by exact_mod_cast ha0 m hm) (by exact_mod_cast hasumP)
      have hQfa := fiber_min_attain_nonempty hsum hpure Q hr hIne hray (hBL Q)
        (fun σ i j hi hj hg hi1 hj1 => hcross Q σ i j hi hj hg hi1 hj1) hpure_R
        (fun m => (b m : ℝ)) (fun m hm => by exact_mod_cast hb0 m hm) (by exact_mod_cast hbsum)
      have hPcast : (gapP : ℝ) = max 0 ((∑ i ∈ I, (a i : ℝ)) - ((∑ i ∈ I, P.h i + ∑ h ∈ R, P.h h - P.h r : ℤ) : ℝ)) := by
        rw [hBP]; dsimp [gapP]; push_cast; rfl
      have hQcast : (gapQ : ℝ) = max 0 ((∑ i ∈ I, (b i : ℝ)) - (BQ : ℝ)) := by
        dsimp [gapQ]; push_cast; rfl
      have hsum_le := gap_sum_le_D_interior hz_int a b ha0 hasum hab hR1 hBP (hLid (P.add Q) z)
      exact ⟨gapP, gapQ,
        fun x hx hxm => hPcast ▸ hPfa.1 x hx hxm,
        by rcases hPfa.2 with ⟨x, hx, hxm, hxr⟩; exact ⟨x, hx, hxm, hPcast.symm ▸ hxr⟩,
        fun x hx hxm => hQcast ▸ hQfa.1 x hx hxm,
        by rcases hQfa.2 with ⟨x, hx, hxm, hxr⟩; exact ⟨x, hx, hxm, hQcast.symm ▸ hxr⟩,
        hsum_le⟩
  obtain ⟨gPn, gQn, hgPn_le, ⟨xPn, hxPn, hxPnm, hxPnr⟩, hgQn_le, ⟨xQn, hxQn, hxQnm, hxQnr⟩, hsum_n⟩ :=
    hgaps rNeg hrNeg_notM
  obtain ⟨gPp, gQp, hgPp_le, ⟨xPp, hxPp, hxPpm, hxPpr⟩, hgQp_le, ⟨xQp, hxQp, hxQpm, hxQpr⟩, hsum_p⟩ :=
    hgaps rPos hrPos_notM
  have hbase_rNeg : ∀ (L : SmoothPolytopeD F) (c : F.RayIdx → ℤ), baseH L c rNeg = 0 := by
    intro L c
    dsimp only [baseH, rNeg]
    rw [D_tight, zero_add]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : jK ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h0 : E F (F.coneRays σ0 jK) (F.edgeStep σ0 j) = 0 := by
      simpa [E, hne] using F.intPairing_coneRay_edgeStep σ0 jK j
    rw [h0, neg_zero, zero_mul]
  -- Compute integer endpoints `loP, hiP` and `loQ, hiQ`:
  let loP : ℤ := gPn
  let hiP : ℤ := baseH P a rPos - gPp
  let loQ : ℤ := gQn
  let hiQ : ℤ := baseH Q b rPos - gQp
  have hxPn_eq : xPn = liftLR P (fun m => (a m : ℝ)) (loP : ℝ) := by
    have h1 := hEq_liftLR P (fun m => (a m : ℝ)) xPn hxPnm
    rwa [hxPnr] at h1
  have hxPp_eq : xPp = liftLR P (fun m => (a m : ℝ)) (hiP : ℝ) := by
    have h1 := hEq_liftLR P (fun m => (a m : ℝ)) xPp hxPpm
    have h2 := hDR_liftLR P a rPos (DR P rNeg xPp)
    rw [← h1, hxPpr, hE_rPos] at h2
    have hu : DR P rNeg xPp = (hiP : ℝ) := by dsimp [hiP]; push_cast at h2 ⊢; linarith
    rwa [hu] at h1
  have hxQn_eq : xQn = liftLR Q (fun m => (b m : ℝ)) (loQ : ℝ) := by
    have h1 := hEq_liftLR Q (fun m => (b m : ℝ)) xQn hxQnm
    rwa [hxQnr] at h1
  have hxQp_eq : xQp = liftLR Q (fun m => (b m : ℝ)) (hiQ : ℝ) := by
    have h1 := hEq_liftLR Q (fun m => (b m : ℝ)) xQp hxQpm
    have h2 := hDR_liftLR Q b rPos (DR Q rNeg xQp)
    rw [← h1, hxQpr, hE_rPos] at h2
    have hu : DR Q rNeg xQp = (hiQ : ℝ) := by dsimp [hiQ]; push_cast at h2 ⊢; linarith
    rwa [hu] at h1
  have hP_lo_hi : loP ≤ hiP := by
    have h1 := hgPn_le xPp hxPp hxPpm
    rw [hxPp_eq, hDR_liftLR P a rNeg (hiP : ℝ), hbase_rNeg, hE_rNeg] at h1
    have hr : (loP : ℝ) ≤ (hiP : ℝ) := by dsimp [loP]; push_cast at h1 ⊢; linarith
    exact_mod_cast hr
  have hQ_lo_hi : loQ ≤ hiQ := by
    have h1 := hgQn_le xQp hxQp hxQpm
    rw [hxQp_eq, hDR_liftLR Q b rNeg (hiQ : ℝ), hbase_rNeg, hE_rNeg] at h1
    have hr : (loQ : ℝ) ≤ (hiQ : ℝ) := by dsimp [loQ]; push_cast at h1 ⊢; linarith
    exact_mod_cast hr
  -- Relate `uZ := D (P.add Q) rNeg z` to `[loP + loQ, hiP + hiQ]`:
  let uZ : ℤ := D (P.add Q) rNeg z
  have hz_eq : z = liftL (P.add Q) (fun m => D (P.add Q) m z) uZ := by
    rw [← chartPt_coords (P.add Q) σ0 z]
    dsimp only [liftL]
    congr 1; ext j
    by_cases hj : j = jK
    · subst hj; simp [uZ, rNeg]
    · simp [hj]
  have hbase_add : ∀ r : F.RayIdx,
      baseH (P.add Q) (fun m => D (P.add Q) m z) r = baseH P a r + baseH Q b r := by
    intro r
    dsimp only [baseH]
    have hDv : D (P.add Q) r ((P.add Q).vertex σ0) = D P r (P.vertex σ0) + D Q r (Q.vertex σ0) := by
      simp [D, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hDv]
    have hsum_eq : ∑ j ∈ Finset.univ.erase jK, (-E F r (F.edgeStep σ0 j)) * D (P.add Q) (F.coneRays σ0 j) z
        = (∑ j ∈ Finset.univ.erase jK, (-E F r (F.edgeStep σ0 j)) * a (F.coneRays σ0 j)) +
          (∑ j ∈ Finset.univ.erase jK, (-E F r (F.edgeStep σ0 j)) * b (F.coneRays σ0 j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hab _ (hother_M j (Finset.ne_of_mem_erase hj))]; ring
    linarith
  have huZ_ge : loP + loQ ≤ uZ := by
    dsimp [loP, loQ, uZ]; omega
  have huZ_le : uZ ≤ hiP + hiQ := by
    have h1 := hD_liftL (P.add Q) (fun m => D (P.add Q) m z) rPos uZ
    rw [← hz_eq, hbase_add rPos, hE_rPos] at h1
    dsimp [hiP, hiQ]; omega
  -- Split `uZ = uP + uQ` with `loP ≤ uP ≤ hiP` and `loQ ≤ uQ ≤ hiQ`!
  let uP : ℤ := min hiP (uZ - loQ)
  let uQ : ℤ := uZ - uP
  have huP_bd : loP ≤ uP ∧ uP ≤ hiP := by dsimp [uP]; omega
  have huQ_bd : loQ ≤ uQ ∧ uQ ≤ hiQ := by dsimp [uQ, uP]; omega
  -- Convexity along `liftLR` gives `InP P (liftL P a uP)` and `InP Q (liftL Q b uQ)`!
  have hconv_lift : ∀ (L : SmoothPolytopeD F) (c : F.RayIdx → ℤ) (lo hi u : ℤ),
      liftLR L (fun m => (c m : ℝ)) (lo : ℝ) ∈ L.toSet →
      liftLR L (fun m => (c m : ℝ)) (hi : ℝ) ∈ L.toSet →
      lo ≤ u → u ≤ hi → InP L (liftL L c u) := by
    intro L c lo hi u hlo hhi h1 h2
    rw [inP_iff]
    have hlift_eq : toReal (liftL L c u) = liftLR L (fun m => (c m : ℝ)) (u : ℝ) := by
      dsimp only [liftL, liftLR]; rw [toReal_chartPt]; congr 1; ext j; split_ifs <;> rfl
    rw [hlift_eq]
    rcases eq_or_lt_of_le (h1.trans h2) with heq | hlt
    · have hu_eq : u = lo := by omega
      rwa [hu_eq]
    · let t : ℝ := ((u : ℝ) - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ))
      have hden : (0 : ℝ) < (hi : ℝ) - (lo : ℝ) := by
        have : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
        linarith
      have h1r : (lo : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
      have h2r : (u : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h2
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hcomb : liftLR L (fun m => (c m : ℝ)) (u : ℝ)
          = (1 - t) • liftLR L (fun m => (c m : ℝ)) (lo : ℝ) +
            t • liftLR L (fun m => (c m : ℝ)) (hi : ℝ) := by
        rw [← chartPtR_coords L σ0 ((1 - t) • _ + t • _)]
        dsimp only [liftLR]
        congr 1; ext j
        rw [DR_convex_comb L (F.coneRays σ0 j) (by ring : (1 - t) + t = 1),
            DR_chartPtR_coneRay, DR_chartPtR_coneRay]
        by_cases hj : j = jK
        · simp only [hj, ↓reduceIte, t]
          field_simp [ne_of_gt hden]; ring
        · simp only [hj, ↓reduceIte]; ring
      rw [hcomb]
      exact L.convex_toSet hlo hhi (by linarith) ht0 (by ring)
  refine ⟨liftL P a uP, liftL Q b uQ,
    hconv_lift P a loP hiP uP (hxPn_eq ▸ hxPn) (hxPp_eq ▸ hxPp) huP_bd.1 huP_bd.2,
    hconv_lift Q b loQ hiQ uQ (hxQn_eq ▸ hxQn) (hxQp_eq ▸ hxQp) huQ_bd.1 huQ_bd.2, ?_⟩
  rw [hz_eq]
  dsimp only [liftL, chartPt, SmoothPolytopeD.add]
  have hsum_add : (∑ j : Fin 4, (if j = jK then uP else a (F.coneRays σ0 j)) • F.edgeStep σ0 j) +
      (∑ j : Fin 4, (if j = jK then uQ else b (F.coneRays σ0 j)) • F.edgeStep σ0 j)
      = ∑ j : Fin 4, (if j = jK then uZ else D (P.add Q) (F.coneRays σ0 j) z) • F.edgeStep σ0 j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    by_cases hj : j = jK
    · simp only [hj, ↓reduceIte]; congr 1; dsimp [uQ]; ring
    · simp only [hj, ↓reduceIte, hab _ (hother_M j hj)]
  calc P.vertex σ0 + (∑ j : Fin 4, (if j = jK then uP else a (F.coneRays σ0 j)) • F.edgeStep σ0 j) +
        (Q.vertex σ0 + ∑ j : Fin 4, (if j = jK then uQ else b (F.coneRays σ0 j)) • F.edgeStep σ0 j)
      = (P.vertex σ0 + Q.vertex σ0) +
        ((∑ j : Fin 4, (if j = jK then uP else a (F.coneRays σ0 j)) • F.edgeStep σ0 j) +
         (∑ j : Fin 4, (if j = jK then uQ else b (F.coneRays σ0 j)) • F.edgeStep σ0 j)) := by abel
    _ = (P.vertex σ0 + Q.vertex σ0) +
        ∑ j : Fin 4, (if j = jK then uZ else D (P.add Q) (F.coneRays σ0 j) z) • F.edgeStep σ0 j := by
          rw [hsum_add]

end FiberDimOne

/-! ### 4. General 2D Fan, Cone, and Positive-Edge Polygon Helpers -/

section Helpers2D_Narrow

/-- No ray outside a maximal cone `τ` of `F2 : SmoothFanD 2` lies in the closed nonnegative cone of `τ`. -/
def NoRayInCone2D (F2 : SmoothFanD 2) : Prop :=
  ∀ (τ : F2.ConeIdx) (r : F2.RayIdx),
    (∀ j : Fin 2, F2.coneRays τ j ≠ r) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      toReal (F2.ray r) ≠
        a • toReal (F2.ray (F2.coneRays τ 0)) + b • toReal (F2.ray (F2.coneRays τ 1))

lemma noRayInCone2D_of_poly {F2 : SmoothFanD 2} (P2 : SmoothPolytopeD F2) :
    NoRayInCone2D F2 := by
  intro τ r hr a b ha hb heq
  have hlt := P2.vertex_strict τ r hr
  have hlt_r : (intPairing (F2.ray r) (P2.vertex τ) : ℝ) < (P2.h r : ℝ) := by exact_mod_cast hlt
  rw [← pairing_toReal, heq, pairing_add_left, pairing_smul_left, pairing_smul_left,
      pairing_toReal, pairing_toReal, P2.vertex_tight τ 0, P2.vertex_tight τ 1] at hlt_r
  obtain ⟨τ', j', hj'⟩ := F2.ray_in_cone r
  have htight : (P2.h r : ℝ) = pairing (toReal (F2.ray r)) (toReal (P2.vertex τ')) := by
    rw [pairing_toReal, ← hj', P2.vertex_tight τ' j']
  rw [heq, pairing_add_left, pairing_smul_left, pairing_smul_left,
      pairing_toReal, pairing_toReal] at htight
  have h0 : (intPairing (F2.ray (F2.coneRays τ 0)) (P2.vertex τ') : ℝ) ≤ (P2.h (F2.coneRays τ 0) : ℝ) := by
    exact_mod_cast P2.vertex_le τ' (F2.coneRays τ 0)
  have h1 : (intPairing (F2.ray (F2.coneRays τ 1)) (P2.vertex τ') : ℝ) ≤ (P2.h (F2.coneRays τ 1) : ℝ) := by
    exact_mod_cast P2.vertex_le τ' (F2.coneRays τ 1)
  have hle : a * (intPairing (F2.ray (F2.coneRays τ 0)) (P2.vertex τ') : ℝ) +
      b * (intPairing (F2.ray (F2.coneRays τ 1)) (P2.vertex τ') : ℝ)
      ≤ a * (P2.h (F2.coneRays τ 0) : ℝ) + b * (P2.h (F2.coneRays τ 1) : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h1 hb)
  linarith

lemma ray_injective_of_noRayInCone2D {F2 : SmoothFanD 2} (hno : NoRayInCone2D F2) :
    Function.Injective F2.ray := by
  intro r1 r2 heq
  by_contra hne
  obtain ⟨τ, j, hj⟩ := F2.ray_in_cone r1
  have hr2_not : ∀ l : Fin 2, F2.coneRays τ l ≠ r2 := by
    intro l hl
    by_cases hlj : l = j
    · exact hne (hj.symm.trans ((hlj ▸ hl)))
    · have hdet := F2.cone_unimod τ
      have hdet0 : (Matrix.of (fun a b => F2.ray (F2.coneRays τ a) b)).det = 0 :=
        Matrix.det_zero_of_row_eq hlj (by ext k; simp [hl, hj, heq])
      rw [hdet0] at hdet; norm_num at hdet
  rcases fin2_eq_or 0 j with rfl | rfl
  · exact hno τ r2 hr2_not 1 0 zero_le_one le_rfl (by simp [hj, heq])
  · change F2.coneRays τ 1 = r1 at hj
    exact hno τ r2 hr2_not 0 1 le_rfl zero_le_one (by simp [hj, heq])

/-- Determinant of a 2-vector integer pair `(u0, u1)`. -/
def det2 (u0 u1 : Fin 2 → ℤ) : ℤ := u0 0 * u1 1 - u0 1 * u1 0

lemma det2_eq_matrix_det (u0 u1 : Fin 2 → ℤ) :
    det2 u0 u1 = (Matrix.of (fun j k : Fin 2 => if j = 0 then u0 k else u1 k)).det := by
  simp [det2, Matrix.det_fin_two]

lemma det2_coneRays (F2 : SmoothFanD 2) (τ : F2.ConeIdx) :
    |det2 (F2.ray (F2.coneRays τ 0)) (F2.ray (F2.coneRays τ 1))| = 1 := by
  have h := F2.cone_unimod τ
  simpa [det2, Matrix.det_fin_two] using h

lemma unimod2_int_expand {u0 u1 : Fin 2 → ℤ} (hdet : |det2 u0 u1| = 1) (w : Fin 2 → ℤ) :
    ∃ α β : ℤ, w = α • u0 + β • u1 := by
  have hsq : det2 u0 u1 * det2 u0 u1 = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> simp [h]
  let d := det2 u0 u1
  refine ⟨d * (w 0 * u1 1 - w 1 * u1 0), d * (u0 0 * w 1 - u0 1 * w 0), ?_⟩
  ext k
  rcases fin2_eq_or 0 k with rfl | rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcalc : (d * (w 0 * u1 1 - w 1 * u1 0)) * u0 0 + (d * (u0 0 * w 1 - u0 1 * w 0)) * u1 0
        = (d * d) * w 0 := by dsimp [d, det2]; ring
    rw [hcalc, hsq, one_mul]
  · change w 1 = (d * (w 0 * u1 1 - w 1 * u1 0)) * u0 1 + (d * (u0 0 * w 1 - u0 1 * w 0)) * u1 1
    have hcalc : (d * (w 0 * u1 1 - w 1 * u1 0)) * u0 1 + (d * (u0 0 * w 1 - u0 1 * w 0)) * u1 1
        = (d * d) * w 1 := by dsimp [d, det2]; ring
    rw [hcalc, hsq, one_mul]

lemma unimod2_real_unique {u0 u1 : Fin 2 → ℤ} (hdet : |det2 u0 u1| = 1)
    {a b a' b' : ℝ}
    (heq : a • toReal u0 + b • toReal u1 = a' • toReal u0 + b' • toReal u1) :
    a = a' ∧ b = b' := by
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toReal] at h0 h1
  have hdet_ne : ((det2 u0 u1 : ℤ) : ℝ) ≠ 0 := by
    intro hz
    have hz' : det2 u0 u1 = 0 := by exact_mod_cast hz
    rw [hz'] at hdet; norm_num at hdet
  have hdet_r : (u0 0 : ℝ) * (u1 1 : ℝ) - (u0 1 : ℝ) * (u1 0 : ℝ) ≠ 0 := by
    simpa [det2] using hdet_ne
  have ha : (a - a') * ((u0 0 : ℝ) * (u1 1 : ℝ) - (u0 1 : ℝ) * (u1 0 : ℝ)) = 0 := by
    calc (a - a') * ((u0 0 : ℝ) * (u1 1 : ℝ) - (u0 1 : ℝ) * (u1 0 : ℝ))
        = (a * (u0 0 : ℝ) + b * (u1 0 : ℝ) - (a' * (u0 0 : ℝ) + b' * (u1 0 : ℝ))) * (u1 1 : ℝ) -
          (a * (u0 1 : ℝ) + b * (u1 1 : ℝ) - (a' * (u0 1 : ℝ) + b' * (u1 1 : ℝ))) * (u1 0 : ℝ) := by ring
      _ = 0 := by rw [h0, h1]; ring
  have hb : (b - b') * ((u0 0 : ℝ) * (u1 1 : ℝ) - (u0 1 : ℝ) * (u1 0 : ℝ)) = 0 := by
    calc (b - b') * ((u0 0 : ℝ) * (u1 1 : ℝ) - (u0 1 : ℝ) * (u1 0 : ℝ))
        = (a * (u0 1 : ℝ) + b * (u1 1 : ℝ) - (a' * (u0 1 : ℝ) + b' * (u1 1 : ℝ))) * (u0 0 : ℝ) -
          (a * (u0 0 : ℝ) + b * (u1 0 : ℝ) - (a' * (u0 0 : ℝ) + b' * (u1 0 : ℝ))) * (u0 1 : ℝ) := by ring
      _ = 0 := by rw [h0, h1]; ring
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hdet_r),
         sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hdet_r)⟩

lemma unimod2_ne_zero_left {u0 u1 : Fin 2 → ℤ} (hdet : |det2 u0 u1| = 1) : u0 ≠ 0 := by
  intro h; rw [h] at hdet; simp [det2] at hdet

lemma unimod2_ne_zero_right {u0 u1 : Fin 2 → ℤ} (hdet : |det2 u0 u1| = 1) : u1 ≠ 0 := by
  intro h; rw [h] at hdet; simp [det2] at hdet

/-- **2D unimodular cone disjointness / coincidence lemma:**
    If `(u0, u1)` and `(w0, w1)` are unimodular pairs in `ℤ²`, neither contains a boundary ray
    of the other in its open positive cone, and their open positive cones intersect, then
    `{w0, w1} = {u0, u1}`. -/
lemma unimod2_openCones_disjoint_or_eq {u0 u1 w0 w1 : Fin 2 → ℤ}
    (hu : |det2 u0 u1| = 1) (hw : |det2 w0 w1| = 1)
    (hw0_out : ∀ a b : ℝ, 0 < a → 0 < b → toReal w0 ≠ a • toReal u0 + b • toReal u1)
    (hw1_out : ∀ a b : ℝ, 0 < a → 0 < b → toReal w1 ≠ a • toReal u0 + b • toReal u1)
    (hu0_out : ∀ c d : ℝ, 0 < c → 0 < d → toReal u0 ≠ c • toReal w0 + d • toReal w1)
    (hu1_out : ∀ c d : ℝ, 0 < c → 0 < d → toReal u1 ≠ c • toReal w0 + d • toReal w1)
    {c d A B : ℝ} (hc : 0 < c) (hd : 0 < d) (hA : 0 < A) (hB : 0 < B)
    (hmeet : c • toReal w0 + d • toReal w1 = A • toReal u0 + B • toReal u1) :
    (w0 = u0 ∧ w1 = u1) ∨ (w0 = u1 ∧ w1 = u0) := by
  obtain ⟨α1, β1, hw0_eq⟩ := unimod2_int_expand hu w0
  obtain ⟨α2, β2, hw1_eq⟩ := unimod2_int_expand hu w1
  have hdet_mul : det2 w0 w1 = (α1 * β2 - β1 * α2) * det2 u0 u1 := by
    rw [hw0_eq, hw1_eq]; simp [det2]; ring
  have hdet_coeff : |α1 * β2 - β1 * α2| = 1 := by
    rw [hdet_mul, abs_mul, hu, mul_one] at hw; exact hw
  have hcomb : (c * (α1 : ℝ) + d * (α2 : ℝ)) • toReal u0 +
      (c * (β1 : ℝ) + d * (β2 : ℝ)) • toReal u1 = A • toReal u0 + B • toReal u1 := by
    rw [← hmeet, hw0_eq, hw1_eq, toReal_add, toReal_add, toReal_smul, toReal_smul, toReal_smul, toReal_smul]
    ext k; simp; ring
  obtain ⟨hEqA, hEqB⟩ := unimod2_real_unique hu hcomb
  have hw0_not : ¬ (0 < α1 ∧ 0 < β1) := by
    rintro ⟨h1, h2⟩
    apply hw0_out (α1 : ℝ) (β1 : ℝ) (by exact_mod_cast h1) (by exact_mod_cast h2)
    rw [hw0_eq, toReal_add, toReal_smul, toReal_smul]
  have hw1_not : ¬ (0 < α2 ∧ 0 < β2) := by
    rintro ⟨h1, h2⟩
    apply hw1_out (α2 : ℝ) (β2 : ℝ) (by exact_mod_cast h1) (by exact_mod_cast h2)
    rw [hw1_eq, toReal_add, toReal_smul, toReal_smul]
  have hor : 0 < α2 ∨ 0 < α1 := by
    by_contra hno; push Not at hno
    have h1 : (α1 : ℝ) ≤ 0 := by exact_mod_cast hno.2
    have h2 : (α2 : ℝ) ≤ 0 := by exact_mod_cast hno.1
    nlinarith
  rcases hor with hα2_pos | hα1_pos
  · -- Case `α2 > 0`: forces `w0 = u1, w1 = u0`.
    have hβ2_le : β2 ≤ 0 := by by_contra h; exact hw1_not ⟨hα2_pos, by omega⟩
    have hβ1_pos : 0 < β1 := by
      have hβ2_r : (β2 : ℝ) ≤ 0 := by exact_mod_cast hβ2_le
      have hβ1_r : 0 < (β1 : ℝ) := by nlinarith
      exact_mod_cast hβ1_r
    have hα1_le : α1 ≤ 0 := by by_contra h; exact hw0_not ⟨by omega, hβ1_pos⟩
    have hdet_neg : β1 * α2 - α1 * β2 = 1 := by
      have h1 : c * (-(α1 : ℝ)) < d * (α2 : ℝ) := by linarith
      have h2 : d * (-(β2 : ℝ)) < c * (β1 : ℝ) := by linarith
      have hnon1 : 0 ≤ c * (-(α1 : ℝ)) := mul_nonneg (le_of_lt hc) (neg_nonneg.mpr (by exact_mod_cast hα1_le))
      have hnon2 : 0 ≤ d * (-(β2 : ℝ)) := mul_nonneg (le_of_lt hd) (neg_nonneg.mpr (by exact_mod_cast hβ2_le))
      have hmul : (c * (-(α1 : ℝ))) * (d * (-(β2 : ℝ))) < (d * (α2 : ℝ)) * (c * (β1 : ℝ)) :=
        mul_lt_mul'' h1 h2 hnon1 hnon2
      have hcd : 0 < c * d := mul_pos hc hd
      have hlt_r : (α1 : ℝ) * (β2 : ℝ) < (β1 : ℝ) * (α2 : ℝ) := by nlinarith
      have hlt_i : α1 * β2 < β1 * α2 := by exact_mod_cast hlt_r
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet_coeff with h | h <;> omega
    have hu0_comb : toReal u0 = ((-β2 : ℤ) : ℝ) • toReal w0 + (β1 : ℝ) • toReal w1 := by
      rw [hw0_eq, hw1_eq, toReal_add, toReal_add, toReal_smul, toReal_smul, toReal_smul, toReal_smul]
      have hd_r : (β1 : ℝ) * (α2 : ℝ) - (α1 : ℝ) * (β2 : ℝ) = 1 := by exact_mod_cast hdet_neg
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
      calc toReal u0 k = ((β1 : ℝ) * (α2 : ℝ) - (α1 : ℝ) * (β2 : ℝ)) * toReal u0 k := by rw [hd_r, one_mul]
        _ = -(β2 : ℝ) * ((α1 : ℝ) * toReal u0 k + (β1 : ℝ) * toReal u1 k) +
            (β1 : ℝ) * ((α2 : ℝ) * toReal u0 k + (β2 : ℝ) * toReal u1 k) := by ring
    have hu1_comb : toReal u1 = (α2 : ℝ) • toReal w0 + ((-α1 : ℤ) : ℝ) • toReal w1 := by
      rw [hw0_eq, hw1_eq, toReal_add, toReal_add, toReal_smul, toReal_smul, toReal_smul, toReal_smul]
      have hd_r : (β1 : ℝ) * (α2 : ℝ) - (α1 : ℝ) * (β2 : ℝ) = 1 := by exact_mod_cast hdet_neg
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
      calc toReal u1 k = ((β1 : ℝ) * (α2 : ℝ) - (α1 : ℝ) * (β2 : ℝ)) * toReal u1 k := by rw [hd_r, one_mul]
        _ = (α2 : ℝ) * ((α1 : ℝ) * toReal u0 k + (β1 : ℝ) * toReal u1 k) +
            -(α1 : ℝ) * ((α2 : ℝ) * toReal u0 k + (β2 : ℝ) * toReal u1 k) := by ring
    have hβ2_0 : β2 = 0 := by
      by_contra hne
      exact hu0_out ((-β2 : ℤ) : ℝ) (β1 : ℝ) (by exact_mod_cast (by omega : 0 < -β2))
        (by exact_mod_cast hβ1_pos) hu0_comb
    have hα1_0 : α1 = 0 := by
      by_contra hne
      exact hu1_out (α2 : ℝ) ((-α1 : ℤ) : ℝ) (by exact_mod_cast hα2_pos)
        (by exact_mod_cast (by omega : 0 < -α1)) hu1_comb
    rw [hα1_0, hβ2_0, mul_zero, sub_zero] at hdet_neg
    have hβ1_1 : β1 = 1 := by nlinarith
    have hα2_1 : α2 = 1 := by nlinarith
    right
    exact ⟨by rw [hw0_eq, hα1_0, hβ1_1]; simp, by rw [hw1_eq, hα2_1, hβ2_0]; simp⟩
  · -- Case `α1 > 0`: forces `w0 = u0, w1 = u1`.
    have hβ1_le : β1 ≤ 0 := by by_contra h; exact hw0_not ⟨hα1_pos, by omega⟩
    have hβ2_pos : 0 < β2 := by
      have hβ1_r : (β1 : ℝ) ≤ 0 := by exact_mod_cast hβ1_le
      have hβ2_r : 0 < (β2 : ℝ) := by nlinarith
      exact_mod_cast hβ2_r
    have hα2_le : α2 ≤ 0 := by by_contra h; exact hw1_not ⟨by omega, hβ2_pos⟩
    have hdet_pos : α1 * β2 - β1 * α2 = 1 := by
      have h1 : d * (-(α2 : ℝ)) < c * (α1 : ℝ) := by linarith
      have h2 : c * (-(β1 : ℝ)) < d * (β2 : ℝ) := by linarith
      have hnon1 : 0 ≤ d * (-(α2 : ℝ)) := mul_nonneg (le_of_lt hd) (neg_nonneg.mpr (by exact_mod_cast hα2_le))
      have hnon2 : 0 ≤ c * (-(β1 : ℝ)) := mul_nonneg (le_of_lt hc) (neg_nonneg.mpr (by exact_mod_cast hβ1_le))
      have hmul : (d * (-(α2 : ℝ))) * (c * (-(β1 : ℝ))) < (c * (α1 : ℝ)) * (d * (β2 : ℝ)) :=
        mul_lt_mul'' h1 h2 hnon1 hnon2
      have hcd : 0 < c * d := mul_pos hc hd
      have hlt_r : (β1 : ℝ) * (α2 : ℝ) < (α1 : ℝ) * (β2 : ℝ) := by nlinarith
      have hlt_i : β1 * α2 < α1 * β2 := by exact_mod_cast hlt_r
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet_coeff with h | h <;> omega
    have hu0_comb : toReal u0 = (β2 : ℝ) • toReal w0 + ((-β1 : ℤ) : ℝ) • toReal w1 := by
      rw [hw0_eq, hw1_eq, toReal_add, toReal_add, toReal_smul, toReal_smul, toReal_smul, toReal_smul]
      have hd_r : (α1 : ℝ) * (β2 : ℝ) - (β1 : ℝ) * (α2 : ℝ) = 1 := by exact_mod_cast hdet_pos
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
      calc toReal u0 k = ((α1 : ℝ) * (β2 : ℝ) - (β1 : ℝ) * (α2 : ℝ)) * toReal u0 k := by rw [hd_r, one_mul]
        _ = (β2 : ℝ) * ((α1 : ℝ) * toReal u0 k + (β1 : ℝ) * toReal u1 k) +
            -(β1 : ℝ) * ((α2 : ℝ) * toReal u0 k + (β2 : ℝ) * toReal u1 k) := by ring
    have hu1_comb : toReal u1 = ((-α2 : ℤ) : ℝ) • toReal w0 + (α1 : ℝ) • toReal w1 := by
      rw [hw0_eq, hw1_eq, toReal_add, toReal_add, toReal_smul, toReal_smul, toReal_smul, toReal_smul]
      have hd_r : (α1 : ℝ) * (β2 : ℝ) - (β1 : ℝ) * (α2 : ℝ) = 1 := by exact_mod_cast hdet_pos
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]
      calc toReal u1 k = ((α1 : ℝ) * (β2 : ℝ) - (β1 : ℝ) * (α2 : ℝ)) * toReal u1 k := by rw [hd_r, one_mul]
        _ = -(α2 : ℝ) * ((α1 : ℝ) * toReal u0 k + (β1 : ℝ) * toReal u1 k) +
            (α1 : ℝ) * ((α2 : ℝ) * toReal u0 k + (β2 : ℝ) * toReal u1 k) := by ring
    have hβ1_0 : β1 = 0 := by
      by_contra hne
      exact hu0_out (β2 : ℝ) ((-β1 : ℤ) : ℝ) (by exact_mod_cast hβ2_pos)
        (by exact_mod_cast (by omega : 0 < -β1)) hu0_comb
    have hα2_0 : α2 = 0 := by
      by_contra hne
      exact hu1_out ((-α2 : ℤ) : ℝ) (α1 : ℝ) (by exact_mod_cast (by omega : 0 < -α2))
        (by exact_mod_cast hα1_pos) hu1_comb
    rw [hα2_0, hβ1_0, mul_zero, sub_zero] at hdet_pos
    have hα1_1 : α1 = 1 := by nlinarith
    have hβ2_1 : β2 = 1 := by nlinarith
    left
    exact ⟨by rw [hw0_eq, hα1_1, hβ1_0]; simp, by rw [hw1_eq, hα2_0, hβ2_1]; simp⟩

/-- Stellar subdivision preserves `NoRayInCone2D` whenever `F₀` has unique cone ray-sets. -/
lemma subdivideFan_noRayInCone2D {F₀ : SmoothFanD 2} (hno : NoRayInCone2D F₀)
    (huniq : ∀ σ1 σ2 : F₀.ConeIdx,
      ({F₀.coneRays σ1 0, F₀.coneRays σ1 1} : Finset F₀.RayIdx) =
        {F₀.coneRays σ2 0, F₀.coneRays σ2 1} → σ1 = σ2)
    (cut : F₀.ConeIdx → Bool) :
    NoRayInCone2D (subdivideFan F₀ cut) := by
  intro c r hr a b ha hb heq
  let σ := c.1.1
  let u0 := F₀.ray (F₀.coneRays σ 0)
  let u1 := F₀.ray (F₀.coneRays σ 1)
  have hu_det : |det2 u0 u1| = 1 := det2_coneRays F₀ σ
  -- Express `toReal (subRay F₀ cut r)` in terms of `(u0, u1)` with nonnegative coefficients `A, B`.
  have hin_σ : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      toReal ((subdivideFan F₀ cut).ray r) = A • toReal u0 + B • toReal u1 ∧
      (cut σ = true → (c.1.2 = 0 ∧ B ≤ A) ∨ (c.1.2 = 1 ∧ A ≤ B)) := by
    by_cases hcut : cut σ = true
    · rcases fin2_eq_or 0 c.1.2 with hk0 | hk1
      · have h0 : (subdivideFan F₀ cut).coneRays c 0 = Sum.inl (F₀.coneRays σ 0) :=
          subConeRays_cut_eq F₀ cut c hcut hk0.symm
        have h1 : (subdivideFan F₀ cut).coneRays c 1 = Sum.inr ⟨σ, hcut⟩ :=
          subConeRays_cut_ne F₀ cut c hcut (by rw [hk0]; decide)
        rw [h0, h1] at heq
        refine ⟨a + b, b, by linarith, hb, ?_, fun _ => Or.inl ⟨hk0, by linarith⟩⟩
        rw [heq]; change a • toReal u0 + b • toReal (u0 + u1) = _
        rw [toReal_add]; ext m; simp; ring
      · have hk1' : c.1.2 = 1 := hk1
        have h0 : (subdivideFan F₀ cut).coneRays c 0 = Sum.inr ⟨σ, hcut⟩ :=
          subConeRays_cut_ne F₀ cut c hcut (by rw [hk1']; decide)
        have h1 : (subdivideFan F₀ cut).coneRays c 1 = Sum.inl (F₀.coneRays σ 1) :=
          subConeRays_cut_eq F₀ cut c hcut hk1'.symm
        rw [h0, h1] at heq
        refine ⟨a, a + b, ha, by linarith, ?_, fun _ => Or.inr ⟨hk1', by linarith⟩⟩
        rw [heq]; change a • toReal (u0 + u1) + b • toReal u1 = _
        rw [toReal_add]; ext m; simp; ring
    · have hf : cut σ = false := Bool.eq_false_iff.mpr hcut
      have h0 := subConeRays_uncut F₀ cut c hf 0
      have h1 := subConeRays_uncut F₀ cut c hf 1
      change toReal ((subdivideFan F₀ cut).ray r) =
        a • toReal (subRay F₀ cut (subConeRays F₀ cut c 0)) +
        b • toReal (subRay F₀ cut (subConeRays F₀ cut c 1)) at heq
      rw [h0, h1] at heq
      exact ⟨a, b, ha, hb, heq, fun ht => by simp [ht] at hf⟩
  obtain ⟨A, B, hA, hB, hAB, hord⟩ := hin_σ
  rcases r with r0 | ⟨σ', hσ'⟩
  · -- Original ray `Sum.inl r0`:
    by_cases hmem : ∃ j : Fin 2, F₀.coneRays σ j = r0
    · obtain ⟨j, hj⟩ := hmem
      have hcut : cut σ = true := by
        by_contra hnc
        have hf := Bool.eq_false_iff.mpr hnc
        exact hr j (by change subConeRays F₀ cut c j = Sum.inl r0; rw [subConeRays_uncut F₀ cut c hf j, hj])
      rcases hord hcut with ⟨hk0, hBA⟩ | ⟨hk1, hABle⟩
      · have hj1 : j = 1 := by
          rcases fin2_eq_or 0 j with rfl | rfl
          · exfalso; exact hr 0 (by change subConeRays F₀ cut c 0 = Sum.inl r0
                                    rw [subConeRays_cut_eq F₀ cut c hcut hk0.symm, hj])
          · rfl
        have h1 : toReal u1 = A • toReal u0 + B • toReal u1 := by
          rw [hj1] at hj; conv_lhs => dsimp only [u1]; rw [hj]
          exact hAB
        have h2 : (0 : ℝ) • toReal u0 + (1 : ℝ) • toReal u1 = A • toReal u0 + B • toReal u1 := by
          simpa using h1
        obtain ⟨hA0, hB1⟩ := unimod2_real_unique hu_det h2
        linarith
      · have hj0 : j = 0 := by
          rcases fin2_eq_or 0 j with rfl | rfl
          · rfl
          · exfalso
            have hj1 : F₀.coneRays σ 1 = r0 := hj
            exact hr 1 (by change subConeRays F₀ cut c 1 = Sum.inl r0
                           rw [subConeRays_cut_eq F₀ cut c hcut hk1.symm, hj1])
        have h1 : toReal u0 = A • toReal u0 + B • toReal u1 := by
          rw [hj0] at hj; conv_lhs => dsimp only [u0]; rw [hj]
          exact hAB
        have h2 : (1 : ℝ) • toReal u0 + (0 : ℝ) • toReal u1 = A • toReal u0 + B • toReal u1 := by
          simpa using h1
        obtain ⟨hA1, hB0⟩ := unimod2_real_unique hu_det h2
        linarith
    · push Not at hmem
      exact hno σ r0 hmem A B hA hB hAB
  · -- Inserted sum ray `Sum.inr ⟨σ', hσ'⟩`:
    have hne_σ : σ' ≠ σ := by
      intro heq_σ; subst heq_σ
      have hne_k := other2_ne c.1.2
      exact hr (other2 c.1.2) (by
        change subConeRays F₀ cut c (other2 c.1.2) = Sum.inr ⟨σ, hσ'⟩
        exact subConeRays_cut_ne F₀ cut c hσ' hne_k)
    let w0 := F₀.ray (F₀.coneRays σ' 0)
    let w1 := F₀.ray (F₀.coneRays σ' 1)
    have hw_det : |det2 w0 w1| = 1 := det2_coneRays F₀ σ'
    have hw_eq : (1 : ℝ) • toReal w0 + (1 : ℝ) • toReal w1 = A • toReal u0 + B • toReal u1 := by
      simpa [subdivideFan, subRay, w0, w1, toReal_add] using hAB
    have hA_pos : 0 < A := by
      rcases eq_or_lt_of_le hA with rfl | hpos
      · exfalso
        rcases eq_or_lt_of_le hB with rfl | hBpos
        · simp only [zero_smul, add_zero, one_smul] at hw_eq
          have hsum0 : w0 + w1 = 0 := toReal_injective (by rw [toReal_add, hw_eq, toReal_zero])
          have hdet0 : det2 w0 w1 = 0 := by
            have h0 := congrFun hsum0 0; have h1 := congrFun hsum0 1
            simp only [Pi.add_apply, Pi.zero_apply] at h0 h1
            have hw10 : w1 0 = -w0 0 := by omega
            have hw11 : w1 1 = -w0 1 := by omega
            dsimp [det2]; rw [hw10, hw11]; ring
          rw [hdet0] at hw_det; norm_num at hw_det
        · have hu1_comb : toReal u1 = (1 / B) • toReal w0 + (1 / B) • toReal w1 := by
            ext k; have hk := congrFun hw_eq k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              one_mul, zero_mul, zero_add] at hk ⊢
            field_simp [ne_of_gt hBpos]; linarith
          by_cases hmem : ∃ j : Fin 2, F₀.coneRays σ' j = F₀.coneRays σ 1
          · obtain ⟨j, hj⟩ := hmem
            rcases fin2_eq_or 0 j with rfl | rfl
            · have h2 : (1 : ℝ) • toReal w0 + (0 : ℝ) • toReal w1 = (1 / B) • toReal w0 + (1 / B) • toReal w1 := by
                simp only [one_smul, zero_smul, add_zero]
                conv_lhs => dsimp only [w0]; rw [hj]
                exact hu1_comb
              obtain ⟨_, h0⟩ := unimod2_real_unique hw_det h2
              exact (one_div_pos.mpr hBpos).ne h0
            · have h2 : (0 : ℝ) • toReal w0 + (1 : ℝ) • toReal w1 = (1 / B) • toReal w0 + (1 / B) • toReal w1 := by
                simp only [one_smul, zero_smul, zero_add]
                conv_lhs => dsimp only [w1]; change toReal (F₀.ray (F₀.coneRays σ' (other2 0))); rw [hj]
                exact hu1_comb
              obtain ⟨h0, _⟩ := unimod2_real_unique hw_det h2
              exact (one_div_pos.mpr hBpos).ne h0
          · push Not at hmem
            exact hno σ' (F₀.coneRays σ 1) hmem (1 / B) (1 / B)
              (le_of_lt (one_div_pos.mpr hBpos)) (le_of_lt (one_div_pos.mpr hBpos)) hu1_comb
      · exact hpos
    have hB_pos : 0 < B := by
      rcases eq_or_lt_of_le hB with rfl | hpos
      · exfalso
        have hu0_comb : toReal u0 = (1 / A) • toReal w0 + (1 / A) • toReal w1 := by
          ext k; have hk := congrFun hw_eq k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            one_mul, zero_mul, add_zero] at hk ⊢
          field_simp [ne_of_gt hA_pos]; linarith
        by_cases hmem : ∃ j : Fin 2, F₀.coneRays σ' j = F₀.coneRays σ 0
        · obtain ⟨j, hj⟩ := hmem
          rcases fin2_eq_or 0 j with rfl | rfl
          · have h2 : (1 : ℝ) • toReal w0 + (0 : ℝ) • toReal w1 = (1 / A) • toReal w0 + (1 / A) • toReal w1 := by
              simp only [one_smul, zero_smul, add_zero]
              conv_lhs => dsimp only [w0]; rw [hj]
              exact hu0_comb
            obtain ⟨_, h0⟩ := unimod2_real_unique hw_det h2
            exact (one_div_pos.mpr hA_pos).ne h0
          · have h2 : (0 : ℝ) • toReal w0 + (1 : ℝ) • toReal w1 = (1 / A) • toReal w0 + (1 / A) • toReal w1 := by
              simp only [one_smul, zero_smul, zero_add]
              conv_lhs => dsimp only [w1]; change toReal (F₀.ray (F₀.coneRays σ' (other2 0))); rw [hj]
              exact hu0_comb
            obtain ⟨h0, _⟩ := unimod2_real_unique hw_det h2
            exact (one_div_pos.mpr hA_pos).ne h0
        · push Not at hmem
          exact hno σ' (F₀.coneRays σ 0) hmem (1 / A) (1 / A)
            (le_of_lt (one_div_pos.mpr hA_pos)) (le_of_lt (one_div_pos.mpr hA_pos)) hu0_comb
      · exact hpos
    have hout : ∀ (τ1 τ2 : F₀.ConeIdx) (k : Fin 2) (x y : ℝ), 0 < x → 0 < y →
        toReal (F₀.ray (F₀.coneRays τ2 k)) ≠
          x • toReal (F₀.ray (F₀.coneRays τ1 0)) + y • toReal (F₀.ray (F₀.coneRays τ1 1)) := by
      intro τ1 τ2 k x y hx hy hcomb
      by_cases hmem : ∃ j : Fin 2, F₀.coneRays τ1 j = F₀.coneRays τ2 k
      · obtain ⟨j, hj⟩ := hmem
        rcases fin2_eq_or 0 j with rfl | rfl
        · have h2 : (1 : ℝ) • toReal (F₀.ray (F₀.coneRays τ1 0)) + (0 : ℝ) • toReal (F₀.ray (F₀.coneRays τ1 1))
              = x • toReal (F₀.ray (F₀.coneRays τ1 0)) + y • toReal (F₀.ray (F₀.coneRays τ1 1)) := by
            simp only [one_smul, zero_smul, add_zero]
            conv_lhs => rw [hj]
            exact hcomb
          obtain ⟨_, hy0⟩ := unimod2_real_unique (det2_coneRays F₀ τ1) h2; linarith
        · have h2 : (0 : ℝ) • toReal (F₀.ray (F₀.coneRays τ1 0)) + (1 : ℝ) • toReal (F₀.ray (F₀.coneRays τ1 1))
              = x • toReal (F₀.ray (F₀.coneRays τ1 0)) + y • toReal (F₀.ray (F₀.coneRays τ1 1)) := by
            simp only [one_smul, zero_smul, zero_add]
            conv_lhs => change toReal (F₀.ray (F₀.coneRays τ1 (other2 0))); rw [hj]
            exact hcomb
          obtain ⟨hx0, _⟩ := unimod2_real_unique (det2_coneRays F₀ τ1) h2; linarith
      · push Not at hmem
        exact hno τ1 (F₀.coneRays τ2 k) hmem x y (le_of_lt hx) (le_of_lt hy) hcomb
    have hpair := unimod2_openCones_disjoint_or_eq hu_det hw_det
      (hout σ σ' 0) (hout σ σ' 1) (hout σ' σ 0) (hout σ' σ 1)
      zero_lt_one zero_lt_one hA_pos hB_pos hw_eq
    have hinj := ray_injective_of_noRayInCone2D hno
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hr0 : F₀.coneRays σ' 0 = F₀.coneRays σ 0 := hinj h0
      have hr1 : F₀.coneRays σ' 1 = F₀.coneRays σ 1 := hinj h1
      exact hne_σ (huniq σ' σ (by rw [hr0, hr1]))
    · have hr0 : F₀.coneRays σ' 0 = F₀.coneRays σ 1 := hinj h0
      have hr1 : F₀.coneRays σ' 1 = F₀.coneRays σ 0 := hinj h1
      exact hne_σ (huniq σ' σ (by rw [hr0, hr1, Finset.pair_comm]))

/-- **Positive-edge 2D smooth polytope constructor:**
    If `F2 : SmoothFanD 2` satisfies `NoRayInCone2D F2` and for every `r : F2.RayIdx`, the face
    `{u ∈ K | ⟨F2.ray r, u⟩ = h r}` of `K = {u | ∀ s, ⟨F2.ray s, u⟩ ≤ h s}` contains two distinct
    points `X ≠ Y`, then `K` is the underlying set of a `SmoothPolytopeD F2` with support function `h`. -/
def smoothPolytope2D_of_positive_edges {F2 : SmoothFanD 2} (hno : NoRayInCone2D F2)
    (h : F2.RayIdx → ℤ)
    (hpos_edge : ∀ r : F2.RayIdx, ∃ X Y : Fin 2 → ℝ, X ≠ Y ∧
      (∀ s : F2.RayIdx, pairing (toReal (F2.ray s)) X ≤ (h s : ℝ)) ∧
      (∀ s : F2.RayIdx, pairing (toReal (F2.ray s)) Y ≤ (h s : ℝ)) ∧
      pairing (toReal (F2.ray r)) X = (h r : ℝ) ∧
      pairing (toReal (F2.ray r)) Y = (h r : ℝ)) :
    SmoothPolytopeD F2 :=
  let vert (τ : F2.ConeIdx) : Fin 2 → ℤ :=
    ∑ j : Fin 2, (-h (F2.coneRays τ j)) • F2.edgeStep τ j
  have htight : ∀ τ (l : Fin 2), intPairing (F2.ray (F2.coneRays τ l)) (vert τ) = h (F2.coneRays τ l) := by
    intro τ l
    dsimp [vert]
    rw [intPairing_sum_right, Fin.sum_univ_two]
    simp only [intPairing_smul_right, F2.intPairing_coneRay_edgeStep]
    fin_cases l <;> simp
  have hstrict : ∀ τ r, (∀ j : Fin 2, F2.coneRays τ j ≠ r) →
      intPairing (F2.ray r) (vert τ) < h r := by
    intro τ r hr
    let r0 := F2.coneRays τ 0
    let r1 := F2.coneRays τ 1
    let u0 := F2.ray r0
    let u1 := F2.ray r1
    have hdet : |det2 u0 u1| = 1 := det2_coneRays F2 τ
    obtain ⟨α, β, hr_eq⟩ := unimod2_int_expand hdet (F2.ray r)
    have hr_real : toReal (F2.ray r) = (α : ℝ) • toReal u0 + (β : ℝ) • toReal u1 := by
      rw [hr_eq, toReal_add, toReal_smul, toReal_smul]
    have hnot_nn : ¬ (0 ≤ α ∧ 0 ≤ β) := by
      rintro ⟨hα, hβ⟩
      exact hno τ r hr (α : ℝ) (β : ℝ) (by exact_mod_cast hα) (by exact_mod_cast hβ) hr_real
    -- Value at `vert τ`:
    have hv_val : (intPairing (F2.ray r) (vert τ) : ℝ) = (α : ℝ) * (h r0 : ℝ) + (β : ℝ) * (h r1 : ℝ) := by
      rw [← pairing_toReal, hr_real, pairing_add_left, pairing_smul_left, pairing_smul_left,
          pairing_toReal, pairing_toReal, htight τ 0, htight τ 1]
    -- Helper: if two distinct points `X ≠ Y` lie on `⟨u0, ·⟩ = h0`, they cannot BOTH satisfy `⟨u1, ·⟩ = h1`.
    have hnot_both_tight : ∀ (X Y : Fin 2 → ℝ), X ≠ Y →
        pairing (toReal u0) X = (h r0 : ℝ) → pairing (toReal u0) Y = (h r0 : ℝ) →
        pairing (toReal u1) X ≤ (h r1 : ℝ) → pairing (toReal u1) Y ≤ (h r1 : ℝ) →
        ∃ Z : Fin 2 → ℝ, (Z = X ∨ Z = Y) ∧ pairing (toReal u1) Z < (h r1 : ℝ) := by
      intro X Y hXY hX0 hY0 hX1 hY1
      by_cases hltX : pairing (toReal u1) X < (h r1 : ℝ)
      · exact ⟨X, Or.inl rfl, hltX⟩
      · have heqX1 : pairing (toReal u1) X = (h r1 : ℝ) := le_antisymm hX1 (not_lt.mp hltX)
        by_cases hltY : pairing (toReal u1) Y < (h r1 : ℝ)
        · exact ⟨Y, Or.inr rfl, hltY⟩
        · exfalso
          have heqY1 : pairing (toReal u1) Y = (h r1 : ℝ) := le_antisymm hY1 (not_lt.mp hltY)
          apply hXY
          rw [F2.expand_real_in_edgeBasis τ X, F2.expand_real_in_edgeBasis τ Y]
          refine Finset.sum_congr rfl fun j _ => ?_
          fin_cases j
          · change (-pairing (toReal u0) X) • _ = (-pairing (toReal u0) Y) • _; rw [hX0, hY0]
          · change (-pairing (toReal u1) X) • _ = (-pairing (toReal u1) Y) • _; rw [heqX1, heqY1]
    have hnot_both_tight' : ∀ (X Y : Fin 2 → ℝ), X ≠ Y →
        pairing (toReal u1) X = (h r1 : ℝ) → pairing (toReal u1) Y = (h r1 : ℝ) →
        pairing (toReal u0) X ≤ (h r0 : ℝ) → pairing (toReal u0) Y ≤ (h r0 : ℝ) →
        ∃ Z : Fin 2 → ℝ, (Z = X ∨ Z = Y) ∧ pairing (toReal u0) Z < (h r0 : ℝ) := by
      intro X Y hXY hX1 hY1 hX0 hY0
      by_cases hltX : pairing (toReal u0) X < (h r0 : ℝ)
      · exact ⟨X, Or.inl rfl, hltX⟩
      · have heqX0 : pairing (toReal u0) X = (h r0 : ℝ) := le_antisymm hX0 (not_lt.mp hltX)
        by_cases hltY : pairing (toReal u0) Y < (h r0 : ℝ)
        · exact ⟨Y, Or.inr rfl, hltY⟩
        · exfalso
          have heqY0 : pairing (toReal u0) Y = (h r0 : ℝ) := le_antisymm hY0 (not_lt.mp hltY)
          apply hXY
          rw [F2.expand_real_in_edgeBasis τ X, F2.expand_real_in_edgeBasis τ Y]
          refine Finset.sum_congr rfl fun j _ => ?_
          fin_cases j
          · change (-pairing (toReal u0) X) • _ = (-pairing (toReal u0) Y) • _; rw [heqX0, heqY0]
          · change (-pairing (toReal u1) X) • _ = (-pairing (toReal u1) Y) • _; rw [hX1, hY1]
    suffices hlt_r : (α : ℝ) * (h r0 : ℝ) + (β : ℝ) * (h r1 : ℝ) < (h r : ℝ) by
      rw [← hv_val] at hlt_r; exact_mod_cast hlt_r
    rcases lt_or_ge 0 α with hα_pos | hα_le0
    · -- `α > 0`, hence `β < 0`: test on `r0`-edge!
      have hβ_neg : β < 0 := by omega
      obtain ⟨X, Y, hXY, hX, hY, hXr0, hYr0⟩ := hpos_edge r0
      obtain ⟨Z, hZXY, hZ1⟩ := hnot_both_tight X Y hXY hXr0 hYr0 (hX r1) (hY r1)
      have hZr0 : pairing (toReal u0) Z = (h r0 : ℝ) := by rcases hZXY with rfl | rfl <;> assumption
      have hZr : pairing (toReal (F2.ray r)) Z ≤ (h r : ℝ) := by rcases hZXY with rfl | rfl; exact hX r; exact hY r
      rw [hr_real, pairing_add_left, pairing_smul_left, pairing_smul_left, hZr0] at hZr
      have hβ_r : (β : ℝ) < 0 := by exact_mod_cast hβ_neg
      nlinarith
    · rcases lt_or_ge 0 β with hβ_pos | hβ_le0
      · -- `α ≤ 0` and `β > 0`, so `α < 0`: test on `r1`-edge!
        have hα_neg : α < 0 := by omega
        obtain ⟨X, Y, hXY, hX, hY, hXr1, hYr1⟩ := hpos_edge r1
        obtain ⟨Z, hZXY, hZ0⟩ := hnot_both_tight' X Y hXY hXr1 hYr1 (hX r0) (hY r0)
        have hZr1 : pairing (toReal u1) Z = (h r1 : ℝ) := by rcases hZXY with rfl | rfl <;> assumption
        have hZr : pairing (toReal (F2.ray r)) Z ≤ (h r : ℝ) := by rcases hZXY with rfl | rfl; exact hX r; exact hY r
        rw [hr_real, pairing_add_left, pairing_smul_left, pairing_smul_left, hZr1] at hZr
        have hα_r : (α : ℝ) < 0 := by exact_mod_cast hα_neg
        nlinarith
      · -- Both `α ≤ 0` and `β ≤ 0`, not both `0` (by `hnot_nn`).
        rcases eq_or_lt_of_le hα_le0 with rfl | hα_neg
        · -- `α = 0, β < 0`: test on `r0`-edge!
          have hβ_neg : β < 0 := by omega
          obtain ⟨X, Y, hXY, hX, hY, hXr0, hYr0⟩ := hpos_edge r0
          obtain ⟨Z, hZXY, hZ1⟩ := hnot_both_tight X Y hXY hXr0 hYr0 (hX r1) (hY r1)
          have hZr : pairing (toReal (F2.ray r)) Z ≤ (h r : ℝ) := by rcases hZXY with rfl | rfl; exact hX r; exact hY r
          rw [hr_real, pairing_add_left, pairing_smul_left, pairing_smul_left] at hZr
          have hβ_r : (β : ℝ) < 0 := by exact_mod_cast hβ_neg
          simp only [Int.cast_zero, zero_mul, zero_add] at hZr ⊢
          nlinarith
        · rcases eq_or_lt_of_le hβ_le0 with rfl | hβ_neg
          · -- `α < 0, β = 0`: test on `r1`-edge!
            obtain ⟨X, Y, hXY, hX, hY, hXr1, hYr1⟩ := hpos_edge r1
            obtain ⟨Z, hZXY, hZ0⟩ := hnot_both_tight' X Y hXY hXr1 hYr1 (hX r0) (hY r0)
            have hZr : pairing (toReal (F2.ray r)) Z ≤ (h r : ℝ) := by rcases hZXY with rfl | rfl; exact hX r; exact hY r
            rw [hr_real, pairing_add_left, pairing_smul_left, pairing_smul_left] at hZr
            have hα_r : (α : ℝ) < 0 := by exact_mod_cast hα_neg
            simp only [Int.cast_zero, zero_mul, add_zero] at hZr ⊢
            nlinarith
          · -- `α < 0, β < 0`: test on `r`-edge!
            obtain ⟨X, Y, hXY, hX, hY, hXr, hYr⟩ := hpos_edge r
            have hα_r : (α : ℝ) < 0 := by exact_mod_cast hα_neg
            have hβ_r : (β : ℝ) < 0 := by exact_mod_cast hβ_neg
            by_cases hltX : pairing (toReal u0) X < (h r0 : ℝ) ∨ pairing (toReal u1) X < (h r1 : ℝ)
            · rw [hr_real, pairing_add_left, pairing_smul_left, pairing_smul_left] at hXr
              have hX0 := hX r0; have hX1 := hX r1
              rcases hltX with h0 | h1 <;> nlinarith
            · push Not at hltX
              have hX0eq : pairing (toReal u0) X = (h r0 : ℝ) := le_antisymm (hX r0) hltX.1
              have hX1eq : pairing (toReal u1) X = (h r1 : ℝ) := le_antisymm (hX r1) hltX.2
              have hltY : pairing (toReal u0) Y < (h r0 : ℝ) ∨ pairing (toReal u1) Y < (h r1 : ℝ) := by
                by_contra hnoY; push Not at hnoY
                have hY0eq : pairing (toReal u0) Y = (h r0 : ℝ) := le_antisymm (hY r0) hnoY.1
                have hY1eq : pairing (toReal u1) Y = (h r1 : ℝ) := le_antisymm (hY r1) hnoY.2
                apply hXY
                rw [F2.expand_real_in_edgeBasis τ X, F2.expand_real_in_edgeBasis τ Y]
                refine Finset.sum_congr rfl fun j _ => ?_
                fin_cases j
                · change (-pairing (toReal u0) X) • _ = (-pairing (toReal u0) Y) • _; rw [hX0eq, hY0eq]
                · change (-pairing (toReal u1) X) • _ = (-pairing (toReal u1) Y) • _; rw [hX1eq, hY1eq]
              rw [hr_real, pairing_add_left, pairing_smul_left, pairing_smul_left] at hYr
              have hY0 := hY r0; have hY1 := hY r1
              rcases hltY with h0 | h1 <;> nlinarith
  { h := h
    vertex := vert
    vertex_le := fun τ r => by
      by_cases hmem : ∃ j : Fin 2, F2.coneRays τ j = r
      · obtain ⟨j, rfl⟩ := hmem; exact le_of_eq (htight τ j)
      · push Not at hmem; exact le_of_lt (hstrict τ r hmem)
    vertex_tight := htight
    vertex_strict := hstrict }

/-- 90-degree integer rotation `(-n 1, n 0)` orthogonal to `n : Fin 2 → ℤ`. -/
def rot90 (n : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => if i = 0 then -n 1 else n 0

lemma pairing_rot90_ne_of_ne {n : Fin 2 → ℤ} (hn : n ≠ 0) {X Y : Fin 2 → ℝ}
    (hXY : X ≠ Y) (heq : pairing (toReal n) X = pairing (toReal n) Y) :
    pairing (toReal (rot90 n)) X ≠ pairing (toReal (rot90 n)) Y := by
  intro hrot
  apply hXY
  have h1 : (n 0 : ℝ) * (X 0 - Y 0) + (n 1 : ℝ) * (X 1 - Y 1) = 0 := by
    simp only [pairing, Fin.sum_univ_two, toReal] at heq; linarith
  have h2 : -(n 1 : ℝ) * (X 0 - Y 0) + (n 0 : ℝ) * (X 1 - Y 1) = 0 := by
    simp only [pairing, Fin.sum_univ_two, toReal, rot90] at hrot
    norm_num at hrot; linarith
  have hsq_pos : (0 : ℝ) < (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 := by
    have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hn (by ext k; fin_cases k <;> simp [h0])
    rcases hne with h0 | h1'
    · have : (n 0 : ℝ) ≠ 0 := by exact_mod_cast h0
      positivity
    · have : (n 1 : ℝ) ≠ 0 := by exact_mod_cast h1'
      positivity
  have hdx : ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) * (X 0 - Y 0) = 0 := by
    calc ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) * (X 0 - Y 0)
        = (n 0 : ℝ) * ((n 0 : ℝ) * (X 0 - Y 0) + (n 1 : ℝ) * (X 1 - Y 1)) -
          (n 1 : ℝ) * (-(n 1 : ℝ) * (X 0 - Y 0) + (n 0 : ℝ) * (X 1 - Y 1)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hdy : ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) * (X 1 - Y 1) = 0 := by
    calc ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2) * (X 1 - Y 1)
        = (n 1 : ℝ) * ((n 0 : ℝ) * (X 0 - Y 0) + (n 1 : ℝ) * (X 1 - Y 1)) +
          (n 0 : ℝ) * (-(n 1 : ℝ) * (X 0 - Y 0) + (n 0 : ℝ) * (X 1 - Y 1)) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hx0 : X 0 = Y 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left (ne_of_gt hsq_pos))
  have hx1 : X 1 = Y 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_left (ne_of_gt hsq_pos))
  ext k; fin_cases k <;> assumption

/-- Orient any distinct pair `(X, Y)` on `⟨n, ·⟩ = c` so that `⟨rot90 n, p⟩ < ⟨rot90 n, q⟩`. -/
lemma orient_pair_rot90 {n : Fin 2 → ℤ} (hn : n ≠ 0) {X Y : Fin 2 → ℝ}
    (hXY : X ≠ Y) (heq : pairing (toReal n) X = pairing (toReal n) Y) :
    ∃ p q : Fin 2 → ℝ, ((p = X ∧ q = Y) ∨ (p = Y ∧ q = X)) ∧
      pairing (toReal (rot90 n)) p < pairing (toReal (rot90 n)) q := by
  have hne := pairing_rot90_ne_of_ne hn hXY heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨X, Y, Or.inl ⟨rfl, rfl⟩, hlt⟩
  · exact ⟨Y, X, Or.inr ⟨rfl, rfl⟩, hgt⟩

end Helpers2D_Narrow

/-! ### 5. Case `f = 2` (`|M| = 3`, `s = 2`): Pure Fiber Fans, Common Fan `Σ₀`, and `Oda4D.planar` -/

section FiberDimTwo

/-- Block lower-triangular `4 × 4` determinant over `ℤ`. -/
lemma det_block_lower_fin4 (A : Matrix (Fin 4) (Fin 4) ℤ)
    (h02 : A 0 2 = 0) (h03 : A 0 3 = 0) (h12 : A 1 2 = 0) (h13 : A 1 3 = 0) :
    A.det = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 2 2 * A 3 3 - A 2 3 * A 3 2) := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).castSucc = (2 : Fin 4) by rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
  norm_num [h02, h03, h12, h13]
  ring

private lemma abs_det_submatrix_perm4 (σ : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℤ) :
    |(A.submatrix σ id).det| = |A.det| := by
  rw [Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Permutation of `Fin 4` built from two disjoint injective pairs `jM, jK : Fin 2 → Fin 4`. -/
def pairPerm4 (jM jK : Fin 2 → Fin 4) (hjM : jM 0 ≠ jM 1) (hjK : jK 0 ≠ jK 1)
    (hdisj : ∀ a b : Fin 2, jM a ≠ jK b) : Equiv.Perm (Fin 4) :=
  let f : Fin 4 → Fin 4 := fun i =>
    match i.1 with
    | 0 => jM 0
    | 1 => jM 1
    | 2 => jK 0
    | _ => jK 1
  Equiv.ofBijective f <| Finite.injective_iff_bijective.mp <| by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
    all_goals first
      | rfl
      | exact absurd hab hjM
      | exact absurd hab.symm hjM
      | exact absurd hab hjK
      | exact absurd hab.symm hjK
      | exact absurd hab (hdisj _ _)
      | exact absurd hab.symm (hdisj _ _)

@[simp] lemma pairPerm4_0 (jM jK : Fin 2 → Fin 4) (h1 h2 h3) : pairPerm4 jM jK h1 h2 h3 0 = jM 0 := rfl
@[simp] lemma pairPerm4_1 (jM jK : Fin 2 → Fin 4) (h1 h2 h3) : pairPerm4 jM jK h1 h2 h3 1 = jM 1 := rfl
@[simp] lemma pairPerm4_2 (jM jK : Fin 2 → Fin 4) (h1 h2 h3) : pairPerm4 jM jK h1 h2 h3 2 = jK 0 := rfl
@[simp] lemma pairPerm4_3 (jM jK : Fin 2 → Fin 4) (h1 h2 h3) : pairPerm4 jM jK h1 h2 h3 3 = jK 1 := rfl

/-- Bundled data for the `f = 2` (`|M| = 3`, `s = 2`) fiber reduction. -/
structure Narrow2DData (F : SmoothFanD 4) where
  P : SmoothPolytopeD F
  Q : SmoothPolytopeD F
  M : Finset F.RayIdx
  hsum : ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2
  hcard3 : M.card = 3
  hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2
  m0 : F.RayIdx
  hm0 : m0 ∈ M
  σ0 : F.ConeIdx
  hσ0 : D P m0 (P.vertex σ0) = 2

namespace Narrow2DData

variable {F : SmoothFanD 4} (D2 : Narrow2DData F)

lemma M_nonempty : D2.M.Nonempty := ⟨D2.m0, D2.hm0⟩

/-- Partition the 4 cone-ray slots of any pure `m`-cone `σ` into 2 mass slots (`∈ M.erase m`)
    and 2 non-mass slots (`∉ M`). -/
lemma pureCone_slot_cards {m : F.RayIdx} (hm : m ∈ D2.M) {σ : F.ConeIdx}
    (hσ : D D2.P m (D2.P.vertex σ) = 2) :
    (Finset.univ.filter fun j : Fin 4 => F.coneRays σ j ∈ D2.M).card = 2 ∧
    (Finset.univ.filter fun j : Fin 4 => F.coneRays σ j ∉ D2.M).card = 2 := by
  classical
  let sM : Finset (Fin 4) := Finset.univ.filter fun j => F.coneRays σ j ∈ D2.M
  have himg : sM.image (F.coneRays σ) = D2.M.erase m := by
    ext r
    simp only [Finset.mem_image, sM, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨j, hjM, rfl⟩
      refine ⟨fun heq => ?_, hjM⟩
      have h0 := D_tight D2.P σ j; rw [heq, hσ] at h0; omega
    · rintro ⟨hrm, hrM⟩
      obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero (D_eq_zero_of_pure D2.hsum hm hrM hrm hσ)
      exact ⟨j, hj ▸ hrM, hj⟩
  have h1 : sM.card = 2 := by
    have h := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ (F.coneRays_injective σ),
        Finset.card_erase_of_mem hm, D2.hcard3] at h
    exact h
  have hcomp : (Finset.univ.filter fun j : Fin 4 => F.coneRays σ j ∉ D2.M) = Finset.univ \ sM := by
    ext j; simp [sM]
  refine ⟨h1, ?_⟩
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h1]

/-- Pure `m`-cones of `F`. -/
abbrev PureCone (m : F.RayIdx) := { σ : F.ConeIdx // D D2.P m (D2.P.vertex σ) = 2 }

/-- The two mass slots of a pure `m`-cone `σ`. -/
def massSlot {m : F.RayIdx} (hm : m ∈ D2.M) (σ : D2.PureCone m) : Fin 2 → Fin 4 :=
  let h := Finset.card_eq_two.mp (D2.pureCone_slot_cards hm σ.2).1
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  fun i => if i = 0 then a else b

/-- The two non-mass (kernel) slots of a pure `m`-cone `σ`. -/
def kerSlot {m : F.RayIdx} (hm : m ∈ D2.M) (σ : D2.PureCone m) : Fin 2 → Fin 4 :=
  let h := Finset.card_eq_two.mp (D2.pureCone_slot_cards hm σ.2).2
  let a := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  fun i => if i = 0 then a else b

lemma massSlot_spec {m : F.RayIdx} (hm : m ∈ D2.M) (σ : D2.PureCone m) :
    D2.massSlot hm σ 0 ≠ D2.massSlot hm σ 1 ∧
    (∀ i : Fin 2, F.coneRays σ.1 (D2.massSlot hm σ i) ∈ D2.M) ∧
    (∀ j : Fin 4, F.coneRays σ.1 j ∈ D2.M → ∃ i : Fin 2, D2.massSlot hm σ i = j) := by
  classical
  let h := Finset.card_eq_two.mp (D2.pureCone_slot_cards hm σ.2).1
  set a := Classical.choose h
  set hb := Classical.choose_spec h
  set b := Classical.choose hb
  obtain ⟨hab, hset⟩ := Classical.choose_spec hb
  have h0 : D2.massSlot hm σ 0 = a := by simp [massSlot, a]
  have h1 : D2.massSlot hm σ 1 = b := by simp [massSlot, b]
  refine ⟨by rw [h0, h1]; exact hab, fun i => ?_, fun j hj => ?_⟩
  · rcases fin2_eq_or 0 i with rfl | rfl
    · have hmA : a ∈ Finset.univ.filter (fun j : Fin 4 => F.coneRays σ.1 j ∈ D2.M) :=
        hset ▸ Finset.mem_insert_self a {b}
      rw [h0]; exact (Finset.mem_filter.mp hmA).2
    · have hmB : b ∈ Finset.univ.filter (fun j : Fin 4 => F.coneRays σ.1 j ∈ D2.M) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      change F.coneRays σ.1 (D2.massSlot hm σ 1) ∈ D2.M
      rw [h1]; exact (Finset.mem_filter.mp hmB).2
  · have hmem : j ∈ ({a, b} : Finset (Fin 4)) := by
      rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rcases Finset.mem_insert.mp hmem with rfl | hb'
    · exact ⟨0, h0⟩
    · exact ⟨1, by rw [h1, Finset.mem_singleton.mp hb']⟩

lemma kerSlot_spec {m : F.RayIdx} (hm : m ∈ D2.M) (σ : D2.PureCone m) :
    D2.kerSlot hm σ 0 ≠ D2.kerSlot hm σ 1 ∧
    (∀ i : Fin 2, F.coneRays σ.1 (D2.kerSlot hm σ i) ∉ D2.M) ∧
    (∀ j : Fin 4, F.coneRays σ.1 j ∉ D2.M → ∃ i : Fin 2, D2.kerSlot hm σ i = j) := by
  classical
  let h := Finset.card_eq_two.mp (D2.pureCone_slot_cards hm σ.2).2
  set a := Classical.choose h
  set hb := Classical.choose_spec h
  set b := Classical.choose hb
  obtain ⟨hab, hset⟩ := Classical.choose_spec hb
  have h0 : D2.kerSlot hm σ 0 = a := by simp [kerSlot, a]
  have h1 : D2.kerSlot hm σ 1 = b := by simp [kerSlot, b]
  refine ⟨by rw [h0, h1]; exact hab, fun i => ?_, fun j hj => ?_⟩
  · rcases fin2_eq_or 0 i with rfl | rfl
    · have hmA : a ∈ Finset.univ.filter (fun j : Fin 4 => F.coneRays σ.1 j ∉ D2.M) :=
        hset ▸ Finset.mem_insert_self a {b}
      rw [h0]; exact (Finset.mem_filter.mp hmA).2
    · have hmB : b ∈ Finset.univ.filter (fun j : Fin 4 => F.coneRays σ.1 j ∉ D2.M) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      change F.coneRays σ.1 (D2.kerSlot hm σ 1) ∉ D2.M
      rw [h1]; exact (Finset.mem_filter.mp hmB).2
  · have hmem : j ∈ ({a, b} : Finset (Fin 4)) := by
      rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rcases Finset.mem_insert.mp hmem with rfl | hb'
    · exact ⟨0, h0⟩
    · exact ⟨1, by rw [h1, Finset.mem_singleton.mp hb']⟩

lemma massSlot_ne_kerSlot {m : F.RayIdx} (hm : m ∈ D2.M) (σ : D2.PureCone m) (a b : Fin 2) :
    D2.massSlot hm σ a ≠ D2.kerSlot hm σ b := fun heq =>
  (D2.kerSlot_spec hm σ).2.1 b (heq ▸ (D2.massSlot_spec hm σ).2.1 a)

lemma kerSlot_injective {m : F.RayIdx} (hm : m ∈ D2.M) (σ : D2.PureCone m) :
    Function.Injective (D2.kerSlot hm σ) := by
  intro a b hab
  rcases fin2_eq_or 0 a with rfl | rfl <;> rcases fin2_eq_or 0 b with rfl | rfl
  · rfl
  · exact absurd hab (D2.kerSlot_spec hm σ).1
  · exact absurd hab.symm (D2.kerSlot_spec hm σ).1
  · rfl

lemma sum_fin4_mass_ker {m : F.RayIdx} (hm : m ∈ D2.M) (σ : D2.PureCone m)
    {β : Type*} [AddCommMonoid β] (f : Fin 4 → β) :
    ∑ j : Fin 4, f j = (∑ i : Fin 2, f (D2.massSlot hm σ i)) + (∑ k : Fin 2, f (D2.kerSlot hm σ k)) := by
  let perm := pairPerm4 (D2.massSlot hm σ) (D2.kerSlot hm σ)
    (D2.massSlot_spec hm σ).1 (D2.kerSlot_spec hm σ).1 (D2.massSlot_ne_kerSlot hm σ)
  rw [← Equiv.sum_comp perm f, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [perm, pairPerm4_0, pairPerm4_1, pairPerm4_2, pairPerm4_3]
  abel

/-! #### Reference kernel frame at `(m0, σ0)` -/

def refCone : D2.PureCone D2.m0 := ⟨D2.σ0, D2.hσ0⟩
def jM : Fin 2 → Fin 4 := D2.massSlot D2.hm0 D2.refCone
def jK : Fin 2 → Fin 4 := D2.kerSlot D2.hm0 D2.refCone
def kerStep (k : Fin 2) : Fin 4 → ℤ := F.edgeStep D2.σ0 (D2.jK k)
def kerRay (r : F.RayIdx) : Fin 2 → ℤ := fun k => E F r (D2.kerStep k)

lemma jM_mem (i : Fin 2) : F.coneRays D2.σ0 (D2.jM i) ∈ D2.M :=
  (D2.massSlot_spec D2.hm0 D2.refCone).2.1 i

lemma jK_notM (k : Fin 2) : F.coneRays D2.σ0 (D2.jK k) ∉ D2.M :=
  (D2.kerSlot_spec D2.hm0 D2.refCone).2.1 k

lemma sum_fin4_ref {β : Type*} [AddCommMonoid β] (f : Fin 4 → β) :
    ∑ j : Fin 4, f j = (∑ i : Fin 2, f (D2.jM i)) + (∑ k : Fin 2, f (D2.jK k)) :=
  D2.sum_fin4_mass_ker D2.hm0 D2.refCone f

lemma kerRay_mass_eq_zero {m : F.RayIdx} (hm : m ∈ D2.M) : D2.kerRay m = 0 := by
  ext k
  simp only [kerRay, Pi.zero_apply]
  by_cases hmm0 : m = D2.m0
  · subst hmm0
    have htot := sum_E_eq_zero D2.hsum (D2.kerStep k)
    rw [← Finset.add_sum_erase _ _ hm] at htot
    have hrest : ∑ r ∈ D2.M.erase D2.m0, E F r (D2.kerStep k) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have h0 := D_eq_zero_of_pure D2.hsum D2.hm0 (Finset.mem_of_mem_erase hr)
        (Finset.ne_of_mem_erase hr) D2.hσ0
      obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero h0
      have hne : j ≠ D2.jK k := fun heq =>
        D2.jK_notM k (by rw [← heq, hj]; exact Finset.mem_of_mem_erase hr)
      rw [← hj]; simpa [E, kerStep, hne] using F.intPairing_coneRay_edgeStep D2.σ0 j (D2.jK k)
    omega
  · have h0 := D_eq_zero_of_pure D2.hsum D2.hm0 hm hmm0 D2.hσ0
    obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero h0
    have hne : j ≠ D2.jK k := fun heq =>
      D2.jK_notM k (by rw [← heq, hj]; exact hm)
    rw [← hj]; simpa [E, kerStep, hne] using F.intPairing_coneRay_edgeStep D2.σ0 j (D2.jK k)

/-- Lifting `(a, u)` to `ℤ⁴` in the reference chart at `σ0`. -/
def lift2 (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (u : Fin 2 → ℤ) : Fin 4 → ℤ :=
  L.vertex D2.σ0 +
    (∑ i : Fin 2, a (F.coneRays D2.σ0 (D2.jM i)) • F.edgeStep D2.σ0 (D2.jM i)) +
    (∑ k : Fin 2, u k • D2.kerStep k)

/-- Real lifting `(a, u)` to `ℝ⁴` in the reference chart at `σ0`. -/
def lift2R (L : SmoothPolytopeD F) (a : F.RayIdx → ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  toReal (L.vertex D2.σ0) +
    (∑ i : Fin 2, a (F.coneRays D2.σ0 (D2.jM i)) • toReal (F.edgeStep D2.σ0 (D2.jM i))) +
    (∑ k : Fin 2, u k • toReal (D2.kerStep k))

def proj2 (L : SmoothPolytopeD F) (x : Fin 4 → ℤ) : Fin 2 → ℤ :=
  fun k => D L (F.coneRays D2.σ0 (D2.jK k)) x

def proj2R (L : SmoothPolytopeD F) (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  fun k => DR L (F.coneRays D2.σ0 (D2.jK k)) x

def baseH2 (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (r : F.RayIdx) : ℤ :=
  D L r (L.vertex D2.σ0) + ∑ i : Fin 2, (-E F r (F.edgeStep D2.σ0 (D2.jM i))) * a (F.coneRays D2.σ0 (D2.jM i))

lemma toReal_lift2 (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (u : Fin 2 → ℤ) :
    toReal (D2.lift2 L a u) = D2.lift2R L (fun m => (a m : ℝ)) (toReal u) := by
  dsimp only [lift2, lift2R]
  rw [toReal_add, toReal_add, toReal_sum, toReal_sum]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ => toReal_smul _ _
  · refine Finset.sum_congr rfl fun k _ => toReal_smul _ _

lemma toReal_proj2 (L : SmoothPolytopeD F) (x : Fin 4 → ℤ) :
    toReal (D2.proj2 L x) = D2.proj2R L (toReal x) := by
  ext k; simp [proj2, proj2R, toReal, DR_toReal]

lemma lift2_proj2 (L : SmoothPolytopeD F) (x : Fin 4 → ℤ) :
    D2.lift2 L (fun m => D L m x) (D2.proj2 L x) = x := by
  conv_rhs => rw [← chartPt_coords L D2.σ0 x]
  dsimp only [lift2, proj2, kerStep, chartPt, jM, jK]
  rw [D2.sum_fin4_mass_ker D2.hm0 D2.refCone, add_assoc]

lemma lift2R_proj2R (L : SmoothPolytopeD F) (a : F.RayIdx → ℝ) (x : Fin 4 → ℝ)
    (hxm : ∀ m ∈ D2.M, DR L m x = a m) :
    D2.lift2R L a (D2.proj2R L x) = x := by
  conv_rhs => rw [← chartPtR_coords L D2.σ0 x]
  dsimp only [lift2R, proj2R, kerStep, chartPtR]
  rw [D2.sum_fin4_ref, add_assoc]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hxm _ (D2.jM_mem i)]

lemma DR_lift2R (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (u : Fin 2 → ℝ) (r : F.RayIdx) :
    DR L r (D2.lift2R L (fun m => (a m : ℝ)) u) = (D2.baseH2 L a r : ℝ) - pairing (toReal (D2.kerRay r)) u := by
  dsimp only [lift2R, baseH2, DR]
  rw [pairing_add_right, pairing_add_right, pairing_toReal, pairing_sum_right, pairing_sum_right]
  have h1 : ∑ i : Fin 2, pairing (toReal (F.ray r)) ((a (F.coneRays D2.σ0 (D2.jM i)) : ℝ) • toReal (F.edgeStep D2.σ0 (D2.jM i)))
      = ∑ i : Fin 2, (E F r (F.edgeStep D2.σ0 (D2.jM i)) : ℝ) * (a (F.coneRays D2.σ0 (D2.jM i)) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => by rw [pairing_smul_right, pairing_toReal, mul_comm]; rfl
  have h2 : ∑ k : Fin 2, pairing (toReal (F.ray r)) (u k • toReal (D2.kerStep k))
      = pairing (toReal (D2.kerRay r)) u := by
    have h2' : ∑ k : Fin 2, pairing (toReal (F.ray r)) (u k • toReal (D2.kerStep k))
        = ∑ k : Fin 2, (E F r (D2.kerStep k) : ℝ) * u k :=
      Finset.sum_congr rfl fun k _ => by rw [pairing_smul_right, pairing_toReal, mul_comm]; rfl
    exact h2'
  rw [h1, h2]
  dsimp only [D]
  push_cast
  simp only [Fin.sum_univ_two]
  ring

lemma D_lift2 (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (u : Fin 2 → ℤ) (r : F.RayIdx) :
    D L r (D2.lift2 L a u) = D2.baseH2 L a r - intPairing (D2.kerRay r) u := by
  have h := D2.DR_lift2R L a (toReal u) r
  rw [← D2.toReal_lift2, DR_toReal, pairing_toReal] at h
  exact_mod_cast h

lemma DR_lift2R_mass (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m) (u : Fin 2 → ℝ) {m : F.RayIdx} (hm : m ∈ D2.M) :
    DR L m (D2.lift2R L (fun r => (a r : ℝ)) u) = (a m : ℝ) := by
  have hmass_slot : ∀ i : Fin 2, DR L (F.coneRays D2.σ0 (D2.jM i)) (D2.lift2R L (fun r => (a r : ℝ)) u)
      = (a (F.coneRays D2.σ0 (D2.jM i)) : ℝ) := by
    intro i
    rw [D2.DR_lift2R, D2.kerRay_mass_eq_zero (D2.jM_mem i),
        toReal_zero, pairing, Fin.sum_univ_two]
    simp only [Pi.zero_apply, zero_mul, add_zero, sub_zero]
    dsimp only [baseH2]
    rw [D_tight, zero_add, Fin.sum_univ_two]
    have h01 : D2.jM 0 ≠ D2.jM 1 := (D2.massSlot_spec D2.hm0 D2.refCone).1
    rcases fin2_eq_or 0 i with rfl | rfl
    · have h0 := F.intPairing_coneRay_edgeStep D2.σ0 (D2.jM 0) (D2.jM 0)
      have h1 := F.intPairing_coneRay_edgeStep D2.σ0 (D2.jM 0) (D2.jM 1)
      simp only [ite_true] at h0; simp only [ite_eq_right h01] at h1
      change (((-intPairing (F.ray (F.coneRays D2.σ0 (D2.jM 0))) (F.edgeStep D2.σ0 (D2.jM 0))) * a (F.coneRays D2.σ0 (D2.jM 0)) +
               (-intPairing (F.ray (F.coneRays D2.σ0 (D2.jM 0))) (F.edgeStep D2.σ0 (D2.jM 1))) * a (F.coneRays D2.σ0 (D2.jM 1)) : ℤ) : ℝ) = _
      rw [h0, h1]; push_cast; ring
    · have h0 := F.intPairing_coneRay_edgeStep D2.σ0 (D2.jM 1) (D2.jM 0)
      have h1 := F.intPairing_coneRay_edgeStep D2.σ0 (D2.jM 1) (D2.jM 1)
      simp only [ite_eq_right h01.symm] at h0; simp only [ite_true] at h1
      change (((-intPairing (F.ray (F.coneRays D2.σ0 (D2.jM 1))) (F.edgeStep D2.σ0 (D2.jM 0))) * a (F.coneRays D2.σ0 (D2.jM 0)) +
               (-intPairing (F.ray (F.coneRays D2.σ0 (D2.jM 1))) (F.edgeStep D2.σ0 (D2.jM 1))) * a (F.coneRays D2.σ0 (D2.jM 1)) : ℤ) : ℝ)
             = (a (F.coneRays D2.σ0 (D2.jM 1)) : ℝ)
      rw [h0, h1]; push_cast; ring
  by_cases hmm0 : m = D2.m0
  · subst hmm0
    have htot := sum_DR_eq_const D2.hsum L (D2.lift2R L (fun r => (a r : ℝ)) u)
    rw [← Finset.add_sum_erase _ _ hm] at htot
    have hasum_r : ∑ r ∈ D2.M, (a r : ℝ) = ((∑ r ∈ D2.M, L.h r : ℤ) : ℝ) := by exact_mod_cast hasum
    rw [← Finset.add_sum_erase _ _ hm] at hasum_r
    have hrest : ∑ r ∈ D2.M.erase D2.m0, DR L r (D2.lift2R L (fun r => (a r : ℝ)) u)
        = ∑ r ∈ D2.M.erase D2.m0, (a r : ℝ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have h0 := D_eq_zero_of_pure D2.hsum D2.hm0 (Finset.mem_of_mem_erase hr)
        (Finset.ne_of_mem_erase hr) D2.hσ0
      obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero h0
      obtain ⟨i, hi⟩ := (D2.massSlot_spec D2.hm0 D2.refCone).2.2 j (hj ▸ Finset.mem_of_mem_erase hr)
      have hri : F.coneRays D2.σ0 (D2.jM i) = r := by dsimp [jM]; rw [hi, hj]
      rw [← hri]; exact hmass_slot i
    linarith
  · have h0 := D_eq_zero_of_pure D2.hsum D2.hm0 hm hmm0 D2.hσ0
    obtain ⟨j, hj⟩ := exists_coneRay_of_D_eq_zero h0
    obtain ⟨i, hi⟩ := (D2.massSlot_spec D2.hm0 D2.refCone).2.2 j (hj ▸ hm)
    have hmi : F.coneRays D2.σ0 (D2.jM i) = m := by dsimp [jM]; rw [hi, hj]
    rw [← hmi]; exact hmass_slot i

lemma lift2_add (a b : F.RayIdx → ℤ) (u v : Fin 2 → ℤ) :
    D2.lift2 D2.P a u + D2.lift2 D2.Q b v = D2.lift2 (D2.P.add D2.Q) (fun m => a m + b m) (u + v) := by
  dsimp only [lift2, SmoothPolytopeD.add]
  have h1 : (∑ i : Fin 2, a (F.coneRays D2.σ0 (D2.jM i)) • F.edgeStep D2.σ0 (D2.jM i)) +
      (∑ i : Fin 2, b (F.coneRays D2.σ0 (D2.jM i)) • F.edgeStep D2.σ0 (D2.jM i))
      = ∑ i : Fin 2, (a (F.coneRays D2.σ0 (D2.jM i)) + b (F.coneRays D2.σ0 (D2.jM i))) • F.edgeStep D2.σ0 (D2.jM i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  have h2 : (∑ k : Fin 2, u k • D2.kerStep k) + (∑ k : Fin 2, v k • D2.kerStep k)
      = ∑ k : Fin 2, (u + v) k • D2.kerStep k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => (add_smul _ _ _).symm
  calc D2.P.vertex D2.σ0 + (∑ i : Fin 2, a (F.coneRays D2.σ0 (D2.jM i)) • F.edgeStep D2.σ0 (D2.jM i)) +
        (∑ k : Fin 2, u k • D2.kerStep k) +
        (D2.Q.vertex D2.σ0 + (∑ i : Fin 2, b (F.coneRays D2.σ0 (D2.jM i)) • F.edgeStep D2.σ0 (D2.jM i)) +
        (∑ k : Fin 2, v k • D2.kerStep k))
      = (D2.P.vertex D2.σ0 + D2.Q.vertex D2.σ0) +
        ((∑ i : Fin 2, a (F.coneRays D2.σ0 (D2.jM i)) • F.edgeStep D2.σ0 (D2.jM i)) +
         (∑ i : Fin 2, b (F.coneRays D2.σ0 (D2.jM i)) • F.edgeStep D2.σ0 (D2.jM i))) +
        ((∑ k : Fin 2, u k • D2.kerStep k) + (∑ k : Fin 2, v k • D2.kerStep k)) := by abel
    _ = _ := by rw [h1, h2]

lemma baseH2_add (a b : F.RayIdx → ℤ) (r : F.RayIdx) :
    D2.baseH2 (D2.P.add D2.Q) (fun m => a m + b m) r = D2.baseH2 D2.P a r + D2.baseH2 D2.Q b r := by
  dsimp only [baseH2]
  have hDv : D (D2.P.add D2.Q) r ((D2.P.add D2.Q).vertex D2.σ0) =
      D D2.P r (D2.P.vertex D2.σ0) + D D2.Q r (D2.Q.vertex D2.σ0) := by
    simp [D, SmoothPolytopeD.add, intPairing_add_right]; ring
  rw [hDv, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-! #### Pure fiber 2D fans `pureFan m` and smooth pure polygons `purePoly L m` -/

/-- Rays of the pure `m`-fiber 2D fan: non-mass rays meeting at least one pure `m`-cone. -/
abbrev PureRay (m : F.RayIdx) :=
  { r : F.RayIdx // r ∉ D2.M ∧ ∃ σ : D2.PureCone m, ∃ k : Fin 4, F.coneRays σ.1 k = r }

/-- Induced complete smooth 2D fan `pureFan m` on the pure `m`-fiber, in the shared kernel frame `kerRay`. -/
def pureFan {m : F.RayIdx} (hm : m ∈ D2.M) : SmoothFanD 2 :=
  let coneRaysFn (σ : D2.PureCone m) (k : Fin 2) : D2.PureRay m :=
    ⟨F.coneRays σ.1 (D2.kerSlot hm σ k),
      ⟨(D2.kerSlot_spec hm σ).2.1 k, σ, D2.kerSlot hm σ k, rfl⟩⟩
  have hcone_unimod : ∀ σ : D2.PureCone m,
      |(Matrix.of (fun a b => D2.kerRay (coneRaysFn σ a).1 b)).det| = 1 := by
    intro σ
    let permσ := pairPerm4 (D2.massSlot hm σ) (D2.kerSlot hm σ)
      (D2.massSlot_spec hm σ).1 (D2.kerSlot_spec hm σ).1 (D2.massSlot_ne_kerSlot hm σ)
    let perm0 := pairPerm4 D2.jM D2.jK
      (D2.massSlot_spec D2.hm0 D2.refCone).1 (D2.kerSlot_spec D2.hm0 D2.refCone).1
      (D2.massSlot_ne_kerSlot D2.hm0 D2.refCone)
    let R : Matrix (Fin 4) (Fin 4) ℤ := (F.coneMatrix σ.1).submatrix permσ id
    let Emat : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun r c => F.edgeStep D2.σ0 r c)
    let Emat4 : Matrix (Fin 4) (Fin 4) ℤ := (Emat.submatrix perm0 id)ᵀ
    have hR_det : |R.det| = 1 := by rw [abs_det_submatrix_perm4]; exact F.cone_unimod σ.1
    have hE_det : |Emat4.det| = 1 := by
      rw [Matrix.det_transpose, abs_det_submatrix_perm4, F.edgeBasis_unimod D2.σ0]
    have hRE_det : |(R * Emat4).det| = 1 := by rw [Matrix.det_mul, abs_mul, hR_det, hE_det, one_mul]
    have hentry : ∀ a b : Fin 4, (R * Emat4) a b = intPairing (F.ray (F.coneRays σ.1 (permσ a))) (F.edgeStep D2.σ0 (perm0 b)) := by
      intro a b; rfl
    have h02 : (R * Emat4) 0 2 = 0 := by
      rw [hentry]; change E F (F.coneRays σ.1 (D2.massSlot hm σ 0)) (D2.kerStep 0) = 0
      exact congrFun (D2.kerRay_mass_eq_zero ((D2.massSlot_spec hm σ).2.1 0)) 0
    have h03 : (R * Emat4) 0 3 = 0 := by
      rw [hentry]; change E F (F.coneRays σ.1 (D2.massSlot hm σ 0)) (D2.kerStep 1) = 0
      exact congrFun (D2.kerRay_mass_eq_zero ((D2.massSlot_spec hm σ).2.1 0)) 1
    have h12 : (R * Emat4) 1 2 = 0 := by
      rw [hentry]; change E F (F.coneRays σ.1 (D2.massSlot hm σ 1)) (D2.kerStep 0) = 0
      exact congrFun (D2.kerRay_mass_eq_zero ((D2.massSlot_spec hm σ).2.1 1)) 0
    have h13 : (R * Emat4) 1 3 = 0 := by
      rw [hentry]; change E F (F.coneRays σ.1 (D2.massSlot hm σ 1)) (D2.kerStep 1) = 0
      exact congrFun (D2.kerRay_mass_eq_zero ((D2.massSlot_spec hm σ).2.1 1)) 1
    have hdet_eq := det_block_lower_fin4 (R * Emat4) h02 h03 h12 h13
    rw [hdet_eq, abs_mul] at hRE_det
    have hbr : (R * Emat4) 2 2 * (R * Emat4) 3 3 - (R * Emat4) 2 3 * (R * Emat4) 3 2
        = (Matrix.of (fun a b => D2.kerRay (coneRaysFn σ a).1 b)).det := by
      rw [Matrix.det_fin_two]
      rfl
    rw [hbr] at hRE_det
    have h1 : 0 ≤ |(R * Emat4) 0 0 * (R * Emat4) 1 1 - (R * Emat4) 0 1 * (R * Emat4) 1 0| := abs_nonneg _
    have h2 : 0 ≤ |(Matrix.of (fun a b => D2.kerRay (coneRaysFn σ a).1 b)).det| := abs_nonneg _
    have h1pos : 1 ≤ |(R * Emat4) 0 0 * (R * Emat4) 1 1 - (R * Emat4) 0 1 * (R * Emat4) 1 0| := by nlinarith
    have h2pos : 1 ≤ |(Matrix.of (fun a b => D2.kerRay (coneRaysFn σ a).1 b)).det| := by nlinarith
    nlinarith
  have hadj_pure : ∀ (σ : D2.PureCone m) (k : Fin 2), D D2.P m (D2.P.vertex (F.adj σ.1 (D2.kerSlot hm σ k))) = 2 := by
    intro σ k
    have htot := D2.hsum (D2.P.vertex (F.adj σ.1 (D2.kerSlot hm σ k)))
    rw [← Finset.add_sum_erase _ _ hm] at htot
    have hrest : ∑ r ∈ D2.M.erase m, D D2.P r (D2.P.vertex (F.adj σ.1 (D2.kerSlot hm σ k))) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have h0 := D_eq_zero_of_pure D2.hsum hm (Finset.mem_of_mem_erase hr)
        (Finset.ne_of_mem_erase hr) σ.2
      obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero h0
      have hne : l ≠ D2.kerSlot hm σ k := fun heq =>
        (D2.kerSlot_spec hm σ).2.1 k (by rw [← heq, hl]; exact Finset.mem_of_mem_erase hr)
      obtain ⟨m', hm'⟩ := F.adj_shares σ.1 (D2.kerSlot hm σ k) l hne
      rw [← hl, ← hm']; exact D_tight D2.P _ m'
    omega
  let adjFn (σ : D2.PureCone m) (k : Fin 2) : D2.PureCone m :=
    ⟨F.adj σ.1 (D2.kerSlot hm σ k), hadj_pure σ k⟩
  have hcone_ne : Nonempty (D2.PureCone m) := by
    obtain ⟨σ, hσ⟩ := D2.hpure m hm; exact ⟨⟨σ, hσ⟩⟩
  { RayIdx := D2.PureRay m
    ConeIdx := D2.PureCone m
    coneNonempty := hcone_ne
    ray := fun r => D2.kerRay r.1
    coneRays := coneRaysFn
    cone_unimod := hcone_unimod
    complete := fun w2 => by
      obtain ⟨σm, hσm⟩ := D2.hpure m hm
      let w_lift : Fin 4 → ℝ := ∑ k : Fin 2, (-w2 k) • toReal (F.ray (F.coneRays D2.σ0 (D2.jK k)))
      let Mbig : ℝ := 1 + ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (D2.P.vertex σm) - toReal (D2.P.vertex ρ))|
      have hMbig : 0 < Mbig := by
        have : 0 ≤ ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (D2.P.vertex σm) - toReal (D2.P.vertex ρ))| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [Mbig]; linarith
      let W : Fin 4 → ℝ := Mbig • (∑ r ∈ D2.M.erase m, toReal (F.ray r)) + w_lift
      obtain ⟨σ, c, hc_nonneg, hW_eq⟩ := F.complete W
      have hσ_pure : D D2.P m (D2.P.vertex σ) = 2 := by
        by_contra hnot
        have hle := D_le_two_of_mem D2.hsum hm σ
        have hgap : 1 ≤ ∑ r ∈ D2.M.erase m, D D2.P r (D2.P.vertex σ) := by
          have htot := D2.hsum (D2.P.vertex σ)
          rw [← Finset.add_sum_erase _ _ hm] at htot
          omega
        have hle0 : pairing W (toReal (D2.P.vertex σm) - toReal (D2.P.vertex σ)) ≤ 0 := by
          rw [hW_eq, pairing_sum_left]
          refine Finset.sum_nonpos fun j _ => ?_
          rw [pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal, D2.P.vertex_tight σ j]
          have hle' : (intPairing (F.ray (F.coneRays σ j)) (D2.P.vertex σm) : ℝ)
              ≤ (D2.P.h (F.coneRays σ j) : ℝ) := by exact_mod_cast D2.P.vertex_le σm (F.coneRays σ j)
          exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg j) (by linarith)
        have hgt0 : 0 < pairing W (toReal (D2.P.vertex σm) - toReal (D2.P.vertex σ)) := by
          dsimp [W]
          rw [pairing_add_left, pairing_smul_left, pairing_sum_left]
          have hsum_er : ∑ r ∈ D2.M.erase m, pairing (toReal (F.ray r)) (toReal (D2.P.vertex σm) - toReal (D2.P.vertex σ))
              = ((∑ r ∈ D2.M.erase m, D D2.P r (D2.P.vertex σ) : ℤ) : ℝ) := by
            rw [Int.cast_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [pairing_sub_right, pairing_toReal, pairing_toReal]
            have h0 := D_eq_zero_of_pure D2.hsum hm (Finset.mem_of_mem_erase hr)
              (Finset.ne_of_mem_erase hr) hσm
            have htight : intPairing (F.ray r) (D2.P.vertex σm) = D2.P.h r := by unfold D at h0; omega
            rw [htight]; unfold D; push_cast; ring
          rw [hsum_er]
          have hgap_r : (1 : ℝ) ≤ ((∑ r ∈ D2.M.erase m, D D2.P r (D2.P.vertex σ) : ℤ) : ℝ) := by
            exact_mod_cast hgap
          have habs_le : |pairing w_lift (toReal (D2.P.vertex σm) - toReal (D2.P.vertex σ))| ≤ Mbig - 1 := by
            have := Finset.single_le_sum
              (f := fun ρ : F.ConeIdx => |pairing w_lift (toReal (D2.P.vertex σm) - toReal (D2.P.vertex ρ))|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
            dsimp [Mbig]; linarith
          have hneg := neg_abs_le (pairing w_lift (toReal (D2.P.vertex σm) - toReal (D2.P.vertex σ)))
          nlinarith
        linarith
      let σp : D2.PureCone m := ⟨σ, hσ_pure⟩
      refine ⟨σp, fun k => c (D2.kerSlot hm σp k), fun k => hc_nonneg (D2.kerSlot hm σp k), ?_⟩
      have hpair_W : ∀ l : Fin 2, pairing W (toReal (D2.kerStep l)) = w2 l := by
        intro l
        dsimp [W, w_lift]
        rw [pairing_add_left, pairing_smul_left, pairing_sum_left, pairing_sum_left]
        have hmass0 : ∑ r ∈ D2.M.erase m, pairing (toReal (F.ray r)) (toReal (D2.kerStep l)) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [pairing_toReal]
          have := congrFun (D2.kerRay_mass_eq_zero (Finset.mem_of_mem_erase hr)) l
          simpa [kerRay, E] using this
        rw [hmass0, mul_zero, zero_add]
        have hterm : ∀ k : Fin 2,
            pairing ((-w2 k) • toReal (F.ray (F.coneRays D2.σ0 (D2.jK k)))) (toReal (D2.kerStep l))
              = if k = l then w2 l else 0 := by
          intro k
          rw [pairing_smul_left, pairing_toReal]
          dsimp only [kerStep]
          rw [F.intPairing_coneRay_edgeStep]
          by_cases hkl : k = l
          · subst hkl; simp
          · have hne : D2.jK k ≠ D2.jK l := fun heq => hkl (D2.kerSlot_injective D2.hm0 D2.refCone heq)
            simp [hkl, hne]
        rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
      ext l
      rw [← hpair_W l, hW_eq, pairing_sum_left, D2.sum_fin4_mass_ker hm σp]
      have hmass_part : ∑ i : Fin 2, pairing (c (D2.massSlot hm σp i) •
            toReal (F.ray (F.coneRays σ (D2.massSlot hm σp i)))) (toReal (D2.kerStep l)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [pairing_smul_left, pairing_toReal]
        have h0 : intPairing (F.ray (F.coneRays σ (D2.massSlot hm σp i))) (D2.kerStep l) = 0 :=
          congrFun (D2.kerRay_mass_eq_zero ((D2.massSlot_spec hm σp).2.1 i)) l
        rw [h0, Int.cast_zero, mul_zero]
      rw [hmass_part, zero_add]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal, pairing_smul_left,
        pairing_toReal, coneRaysFn, kerRay, E]
      rfl
    ray_in_cone := fun r => by
      obtain ⟨σ, l, hl⟩ := r.2.2
      obtain ⟨k, hk⟩ := (D2.kerSlot_spec hm σ).2.2 l (hl.symm ▸ r.2.1)
      exact ⟨σ, k, Subtype.ext (by simp [coneRaysFn, hk, hl])⟩
    adj := adjFn
    adj_shares := fun σ j l hlj => by
      have hne : D2.kerSlot hm σ l ≠ D2.kerSlot hm σ j := fun heq => hlj (D2.kerSlot_injective hm σ heq)
      obtain ⟨m4, hm4⟩ := F.adj_shares σ.1 (D2.kerSlot hm σ j) (D2.kerSlot hm σ l) hne
      have hnotM : F.coneRays (adjFn σ j).1 m4 ∉ D2.M := by
        change F.coneRays (F.adj σ.1 (D2.kerSlot hm σ j)) m4 ∉ D2.M
        rw [hm4]; exact (D2.kerSlot_spec hm σ).2.1 l
      obtain ⟨k, hk⟩ := (D2.kerSlot_spec hm (adjFn σ j)).2.2 m4 hnotM
      exact ⟨k, Subtype.ext (by simp only [coneRaysFn, hk]; exact hm4)⟩
    adj_not_mem := fun σ j k heq =>
      F.adj_not_mem σ.1 (D2.kerSlot hm σ j) (D2.kerSlot hm (adjFn σ j) k) (congrArg Subtype.val heq)
    adj_opp_pairing := fun σ j => by
      obtain ⟨opp4, hopp_ne, hopp_pair⟩ := F.adj_opp_pairing σ.1 (D2.kerSlot hm σ j)
      have hopp_notM : F.coneRays (adjFn σ j).1 opp4 ∉ D2.M := by
        intro hM
        have hne_m : F.coneRays (adjFn σ j).1 opp4 ≠ m := fun heq => by
          have h0 := D_tight D2.P (adjFn σ j).1 opp4; rw [heq, (adjFn σ j).2] at h0; omega
        have h0 := D_eq_zero_of_pure D2.hsum hm hM hne_m σ.2
        obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero h0
        exact hopp_ne l hl
      obtain ⟨opp2, hopp2⟩ := (D2.kerSlot_spec hm (adjFn σ j)).2.2 opp4 hopp_notM
      refine ⟨opp2, fun l hl => hopp_ne (D2.kerSlot hm σ l) ((congrArg Subtype.val hl).trans (congrArg _ hopp2)), ?_⟩
      let v4 : Fin 4 → ℤ := F.edgeStep σ.1 (D2.kerSlot hm σ j)
      have hv4_mass : ∀ r ∈ D2.M, intPairing (F.ray r) v4 = 0 := by
        intro r hr
        by_cases hrm : r = m
        · subst hrm
          have htot := sum_intPairing_eq_zero D2.hsum v4
          rw [← Finset.add_sum_erase _ _ hr] at htot
          have hrest : ∑ r' ∈ D2.M.erase r, intPairing (F.ray r') v4 = 0 := by
            refine Finset.sum_eq_zero fun r' hr' => ?_
            have h0 := D_eq_zero_of_pure D2.hsum hm (Finset.mem_of_mem_erase hr')
              (Finset.ne_of_mem_erase hr') σ.2
            obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero h0
            have hne : l ≠ D2.kerSlot hm σ j := fun heq =>
              (D2.kerSlot_spec hm σ).2.1 j (by rw [← heq, hl]; exact Finset.mem_of_mem_erase hr')
            rw [← hl]; simpa [v4, hne] using F.intPairing_coneRay_edgeStep σ.1 l (D2.kerSlot hm σ j)
          omega
        · have h0 := D_eq_zero_of_pure D2.hsum hm hr hrm σ.2
          obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero h0
          have hne : l ≠ D2.kerSlot hm σ j := fun heq =>
            (D2.kerSlot_spec hm σ).2.1 j (by rw [← heq, hl]; exact hr)
          rw [← hl]; simpa [v4, hne] using F.intPairing_coneRay_edgeStep σ.1 l (D2.kerSlot hm σ j)
      let v2 : Fin 2 → ℤ := fun l => -intPairing (F.ray (F.coneRays D2.σ0 (D2.jK l))) v4
      have hv4_eq : v4 = ∑ l : Fin 2, v2 l • D2.kerStep l := by
        have hexp := F.expand_in_edgeBasis D2.σ0 v4
        rw [D2.sum_fin4_ref] at hexp
        have hmass0 : ∑ i : Fin 2, (-intPairing (F.ray (F.coneRays D2.σ0 (D2.jM i))) v4) •
            F.edgeStep D2.σ0 (D2.jM i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hv4_mass _ (D2.jM_mem i), neg_zero, zero_smul]
        rw [hmass0, zero_add] at hexp
        exact hexp
      have hpair_proj : ∀ r : F.RayIdx, intPairing (D2.kerRay r) v2 = intPairing (F.ray r) v4 := by
        intro r
        conv_rhs => rw [hv4_eq, intPairing_sum_right]
        change ∑ l : Fin 2, intPairing (F.ray r) (D2.kerStep l) * v2 l
          = ∑ l : Fin 2, intPairing (F.ray r) (v2 l • D2.kerStep l)
        refine Finset.sum_congr rfl fun l _ => by rw [intPairing_smul_right, mul_comm]
      let M2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun a b => D2.kerRay (coneRaysFn σ a).1 b)
      have hv2_eq : (fun k => -(unimodInv M2 k j)) = v2 :=
        unimod_edgeStep_unique (hcone_unimod σ) j v2 fun a => by
          change intPairing (D2.kerRay (coneRaysFn σ a).1) v2 = _
          rw [hpair_proj]
          dsimp only [coneRaysFn, v4]
          have hstep := F.intPairing_coneRay_edgeStep σ.1 (D2.kerSlot hm σ a) (D2.kerSlot hm σ j)
          by_cases haj : a = j
          · subst haj; simpa using hstep
          · have hne : D2.kerSlot hm σ a ≠ D2.kerSlot hm σ j := fun heq => haj (D2.kerSlot_injective hm σ heq)
            simpa [haj, hne] using hstep
      change intPairing (D2.kerRay (coneRaysFn (adjFn σ j) opp2).1) (fun k => -(unimodInv M2 k j)) = 1
      rw [hv2_eq, hpair_proj]
      dsimp only [coneRaysFn]; rw [hopp2]; exact hopp_pair }

/-- Pure `m`-fiber polytope of any `L : SmoothPolytopeD F` as a `SmoothPolytopeD (D2.pureFan hm)`. -/
def purePoly (L : SmoothPolytopeD F) {m : F.RayIdx} (hm : m ∈ D2.M) :
    SmoothPolytopeD (D2.pureFan hm) :=
  let a : F.RayIdx → ℤ := fun r => if r = m then ∑ k ∈ D2.M, L.h k else 0
  have hver_lift : ∀ σ : D2.PureCone m, D2.lift2 L a (D2.proj2 L (L.vertex σ.1)) = L.vertex σ.1 := by
    intro σ
    conv_rhs => rw [← D2.lift2_proj2 L (L.vertex σ.1)]
    dsimp only [lift2]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiM := D2.jM_mem i
    have htr := D_pure_transfer D2.hsum L hm σ.2
    by_cases hmeq : F.coneRays D2.σ0 (D2.jM i) = m
    · rw [hmeq, htr.1]; simp [a]
    · rw [htr.2 _ hiM hmeq]; simp [a, hmeq]
  { h := fun r => D2.baseH2 L a r.1
    vertex := fun σ => D2.proj2 L (L.vertex σ.1)
    vertex_le := fun σ r => by
      have h1 := D2.D_lift2 L a (D2.proj2 L (L.vertex σ.1)) r.1
      rw [hver_lift σ] at h1
      have hnonneg := InP.vert L σ.1 r.1
      change intPairing (D2.kerRay r.1) (D2.proj2 L (L.vertex σ.1)) ≤ D2.baseH2 L a r.1
      omega
    vertex_tight := fun σ k => by
      have h1 := D2.D_lift2 L a (D2.proj2 L (L.vertex σ.1)) ((D2.pureFan hm).coneRays σ k).1
      rw [hver_lift σ] at h1
      have h0 : D L ((D2.pureFan hm).coneRays σ k).1 (L.vertex σ.1) = 0 := D_tight L σ.1 (D2.kerSlot hm σ k)
      change intPairing (D2.kerRay ((D2.pureFan hm).coneRays σ k).1) (D2.proj2 L (L.vertex σ.1)) =
        D2.baseH2 L a ((D2.pureFan hm).coneRays σ k).1
      omega
    vertex_strict := fun σ r hr => by
      have h1 := D2.D_lift2 L a (D2.proj2 L (L.vertex σ.1)) r.1
      rw [hver_lift σ] at h1
      have hnot : ∀ l : Fin 4, F.coneRays σ.1 l ≠ r.1 := by
        intro l hl
        have hnotM : F.coneRays σ.1 l ∉ D2.M := hl.symm ▸ r.2.1
        obtain ⟨k, hk⟩ := (D2.kerSlot_spec hm σ).2.2 l hnotM
        exact hr k (Subtype.ext (by simp [pureFan, hk, hl]))
      have hlt := L.vertex_strict σ.1 r.1 hnot
      change intPairing (D2.kerRay r.1) (D2.proj2 L (L.vertex σ.1)) < D2.baseH2 L a r.1
      unfold D at h1
      omega }

lemma pureFan_noRayInCone2D {m : F.RayIdx} (hm : m ∈ D2.M) :
    NoRayInCone2D (D2.pureFan hm) :=
  noRayInCone2D_of_poly (D2.purePoly D2.P hm)

lemma pureFan_ray_injective {m : F.RayIdx} (hm : m ∈ D2.M) :
    Function.Injective (D2.pureFan hm).ray :=
  ray_injective_of_noRayInCone2D (D2.pureFan_noRayInCone2D hm)

lemma mem_pureRay_of_not_missed {m g : F.RayIdx} (hm : m ∈ D2.M) (hg : g ∉ D2.M)
    (hnot : m ∉ missedPure D2.M D2.P g) :
    ∃ r : (D2.pureFan hm).RayIdx, r.1 = g := by
  obtain ⟨_, σ, hσ2, hσg⟩ := mem_sdiff_missedPure_iff.mp (Finset.mem_sdiff.mpr ⟨hm, hnot⟩)
  obtain ⟨k, hk⟩ := exists_coneRay_of_D_eq_zero hσg
  exact ⟨⟨g, hg, ⟨σ, hσ2⟩, k, hk⟩, rfl⟩

lemma not_missed_of_pureRay {m : F.RayIdx} (hm : m ∈ D2.M) (r : (D2.pureFan hm).RayIdx) :
    m ∉ missedPure D2.M D2.P r.1 := by
  intro hmI
  obtain ⟨σ, k, hk⟩ := r.2.2
  have h0 : D D2.P r.1 (D2.P.vertex σ.1) = 0 := by rw [← hk]; exact D_tight D2.P σ.1 k
  exact (mem_missedPure_iff.mp hmI).2 σ.1 σ.2 h0

lemma kerRay_ne_zero {g : F.RayIdx} (hg : g ∉ D2.M) : D2.kerRay g ≠ 0 := by
  have hss := missedPure_ssubset D2.hsum D2.hpure hg
  obtain ⟨m, hmJ⟩ := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hss)
  have hmM : m ∈ D2.M := (Finset.mem_sdiff.mp hmJ).1
  have hm_not : m ∉ missedPure D2.M D2.P g := (Finset.mem_sdiff.mp hmJ).2
  obtain ⟨r, hr⟩ := D2.mem_pureRay_of_not_missed hmM hg hm_not
  obtain ⟨σ, k, hk⟩ := (D2.pureFan hmM).ray_in_cone r
  have hdet := det2_coneRays (D2.pureFan hmM) σ
  rcases fin2_eq_or 0 k with rfl | rfl
  · have hne := unimod2_ne_zero_left hdet
    rw [hk] at hne; simpa [pureFan, hr] using hne
  · have hne := unimod2_ne_zero_right hdet
    change (D2.pureFan hmM).coneRays σ 1 = r at hk
    rw [hk] at hne; simpa [pureFan, hr] using hne

/-! #### Non-mass ray classification (`identR`, `IsExtra`, Type 1 / Type 2 / Type 3) -/

/-- Canonical `R` finset from Lemma `identity` for any `g ∉ M` with `missedPure M P g` nonempty
    (and `∅` otherwise). -/
def identR (g : F.RayIdx) : Finset F.RayIdx :=
  if h : g ∉ D2.M ∧ (missedPure D2.M D2.P g).Nonempty then
    Classical.choose (facet_identity_struct D2.hsum D2.hpure h.1 h.2)
  else ∅

lemma identR_spec {g : F.RayIdx} (hg : g ∉ D2.M) (hIne : (missedPure D2.M D2.P g).Nonempty) :
    let I := missedPure D2.M D2.P g
    let J := D2.M \ I
    let R := D2.identR g
    Disjoint R D2.M ∧ g ∉ R ∧ 1 ≤ R.card ∧ R.card ≤ 2 ∧
    (F.ray g - ∑ i ∈ I, F.ray i = ∑ h ∈ R, F.ray h) ∧
    (∀ (L : SmoothPolytopeD F) (x : Fin 4 → ℤ),
      D L g x + (∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g) - ∑ i ∈ I, D L i x
        = ∑ h ∈ R, D L h x) ∧
    (∑ i ∈ I, D2.P.h i + ∑ h ∈ R, D2.P.h h - D2.P.h g = 1) ∧
    (∀ (L : SmoothPolytopeD F),
      1 ≤ ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g ∧
      ∑ i ∈ I, L.h i + ∑ h ∈ R, L.h h - L.h g ≤ (∑ m ∈ D2.M, L.h m) - 1) ∧
    (∀ (L : SmoothPolytopeD F) (σ : F.ConeIdx) (i j : F.RayIdx),
      i ∈ I → j ∈ J → D D2.P g (D2.P.vertex σ) = 0 →
      D D2.P i (D2.P.vertex σ) = 1 → D D2.P j (D2.P.vertex σ) = 1 →
      (∀ h ∈ R, D L h (L.vertex σ) = 0) ∧
      D L i (L.vertex σ) = ∑ r ∈ I, L.h r + ∑ h ∈ R, L.h h - L.h g ∧
      D L j (L.vertex σ) = (∑ m ∈ D2.M, L.h m) - (∑ r ∈ I, L.h r + ∑ h ∈ R, L.h h - L.h g)) ∧
    (∀ i ∈ I, ∃ σ : F.ConeIdx, D D2.P i (D2.P.vertex σ) = 2 ∧ ∀ h ∈ R, D D2.P h (D2.P.vertex σ) = 0) ∧
    (2 ≤ R.card → ∀ h ∈ R, missedPure D2.M D2.P h = ∅) := by
  have hspec := Classical.choose_spec (facet_identity_struct D2.hsum D2.hpure hg hIne)
  have hReq : D2.identR g = Classical.choose (facet_identity_struct D2.hsum D2.hpure hg hIne) := by
    simp [identR, hg, hIne]
  rw [← hReq] at hspec
  have h5 : 5 - D2.M.card = 2 := by rw [D2.hcard3]
  rw [h5] at hspec
  exact hspec

lemma kerRay_eq_sum_identR {g : F.RayIdx} (hg : g ∉ D2.M) (hIne : (missedPure D2.M D2.P g).Nonempty) :
    D2.kerRay g = ∑ h ∈ D2.identR g, D2.kerRay h := by
  have hray := (D2.identR_spec hg hIne).2.2.2.2.1
  ext k
  simp only [kerRay, E, Finset.sum_apply]
  have h1 : ∀ s : Finset F.RayIdx,
      ∑ r ∈ s, intPairing (F.ray r) (D2.kerStep k) = intPairing (∑ r ∈ s, F.ray r) (D2.kerStep k) := by
    intro s; simp only [intPairing, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [h1, ← hray]
  have hI0 : ∑ i ∈ missedPure D2.M D2.P g, intPairing (F.ray i) (D2.kerStep k) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := congrFun (D2.kerRay_mass_eq_zero (Finset.filter_subset _ _ hi)) k
    simpa [kerRay, E] using this
  have hsub : intPairing (F.ray g - ∑ i ∈ missedPure D2.M D2.P g, F.ray i) (D2.kerStep k)
      = intPairing (F.ray g) (D2.kerStep k) - ∑ i ∈ missedPure D2.M D2.P g, intPairing (F.ray i) (D2.kerStep k) := by
    rw [h1]; simp only [intPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, hI0, sub_zero]

/-- A non-mass ray `g` is **extra** (Type 3) iff `missedPure M P g` is nonempty and `|identR g| = 2`. -/
def IsExtra (g : F.RayIdx) : Prop :=
  g ∉ D2.M ∧ (missedPure D2.M D2.P g).Nonempty ∧ (D2.identR g).card = 2

/-- For an extra ray `g`, `identR g` consists of two distinct Type-1 rays whose sum is `kerRay g`,
    and which form a maximal cone of `pureFan i` for every `i ∈ missedPure M P g`. -/
lemma extra_pair_spec {g : F.RayIdx} (hex : D2.IsExtra g) :
    ∃ h1 h2 : F.RayIdx,
      h1 ≠ h2 ∧ D2.identR g = {h1, h2} ∧
      h1 ∉ D2.M ∧ h2 ∉ D2.M ∧
      missedPure D2.M D2.P h1 = ∅ ∧ missedPure D2.M D2.P h2 = ∅ ∧
      D2.kerRay g = D2.kerRay h1 + D2.kerRay h2 ∧
      |det2 (D2.kerRay h1) (D2.kerRay h2)| = 1 ∧
      ∀ (i : F.RayIdx) (hi : i ∈ missedPure D2.M D2.P g),
        ∃ σ : (D2.pureFan (Finset.filter_subset _ _ hi)).ConeIdx,
          ({((D2.pureFan (Finset.filter_subset _ _ hi)).coneRays σ 0).1,
            ((D2.pureFan (Finset.filter_subset _ _ hi)).coneRays σ 1).1} : Finset F.RayIdx) = {h1, h2} := by
  obtain ⟨hg, hIne, hcard2⟩ := hex
  have hsp := D2.identR_spec hg hIne
  obtain ⟨h1, h2, h12, hReq⟩ := Finset.card_eq_two.mp hcard2
  have hh1R : h1 ∈ D2.identR g := hReq ▸ Finset.mem_insert_self h1 {h2}
  have hh2R : h2 ∈ D2.identR g := hReq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self h2)
  have hh1M : h1 ∉ D2.M := Finset.disjoint_left.mp hsp.1 hh1R
  have hh2M : h2 ∉ D2.M := Finset.disjoint_left.mp hsp.1 hh2R
  have hI1 : missedPure D2.M D2.P h1 = ∅ := hsp.2.2.2.2.2.2.2.2.2.2 (by omega) h1 hh1R
  have hI2 : missedPure D2.M D2.P h2 = ∅ := hsp.2.2.2.2.2.2.2.2.2.2 (by omega) h2 hh2R
  have hker_sum : D2.kerRay g = D2.kerRay h1 + D2.kerRay h2 := by
    rw [D2.kerRay_eq_sum_identR hg hIne, hReq, Finset.sum_pair h12]
  have hcones : ∀ (i : F.RayIdx) (hi : i ∈ missedPure D2.M D2.P g),
      ∃ σ : (D2.pureFan (Finset.filter_subset _ _ hi)).ConeIdx,
        ({((D2.pureFan (Finset.filter_subset _ _ hi)).coneRays σ 0).1,
          ((D2.pureFan (Finset.filter_subset _ _ hi)).coneRays σ 1).1} : Finset F.RayIdx) = {h1, h2} := by
    intro i hi
    have hiM : i ∈ D2.M := Finset.filter_subset _ _ hi
    obtain ⟨σ, hσ2, hσR⟩ := hsp.2.2.2.2.2.2.2.2.2.1 i hi
    let σp : D2.PureCone i := ⟨σ, hσ2⟩
    refine ⟨σp, ?_⟩
    obtain ⟨l1, hl1⟩ := exists_coneRay_of_D_eq_zero (hσR h1 hh1R)
    obtain ⟨l2, hl2⟩ := exists_coneRay_of_D_eq_zero (hσR h2 hh2R)
    obtain ⟨k1, hk1⟩ := (D2.kerSlot_spec hiM σp).2.2 l1 (hl1.symm ▸ hh1M)
    obtain ⟨k2, hk2⟩ := (D2.kerSlot_spec hiM σp).2.2 l2 (hl2.symm ▸ hh2M)
    have hk12 : k1 ≠ k2 := fun heq => h12 (by rw [← hl1, ← hk1, heq, hk2, hl2])
    have heq1 : ((D2.pureFan hiM).coneRays σp k1).1 = h1 := by
      change F.coneRays σ (D2.kerSlot hiM σp k1) = h1; rw [hk1, hl1]
    have heq2 : ((D2.pureFan hiM).coneRays σp k2).1 = h2 := by
      change F.coneRays σ (D2.kerSlot hiM σp k2) = h2; rw [hk2, hl2]
    rcases fin2_eq_or 0 k1 with rfl | rfl <;> rcases fin2_eq_or 0 k2 with rfl | rfl
    · exact absurd rfl hk12
    · change ({((D2.pureFan hiM).coneRays σp 0).1, ((D2.pureFan hiM).coneRays σp (other2 0)).1} : Finset F.RayIdx) = {h1, h2}
      rw [heq1, heq2]
    · change ({((D2.pureFan hiM).coneRays σp 0).1, ((D2.pureFan hiM).coneRays σp (other2 0)).1} : Finset F.RayIdx) = {h1, h2}
      rw [heq2, heq1, Finset.pair_comm]
    · exact absurd rfl hk12
  obtain ⟨i0, hi0⟩ := hIne
  obtain ⟨σi, hσi⟩ := hcones i0 hi0
  have hdet : |det2 (D2.kerRay h1) (D2.kerRay h2)| = 1 := by
    have hd := det2_coneRays (D2.pureFan (Finset.filter_subset _ _ hi0)) σi
    have hmem1 : h1 ∈ ({((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 0).1,
        ((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 1).1} : Finset F.RayIdx) :=
      hσi ▸ Finset.mem_insert_self h1 {h2}
    have hmem2 : h2 ∈ ({((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 0).1,
        ((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 1).1} : Finset F.RayIdx) :=
      hσi ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self h2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h10 | h11 <;> rcases hmem2 with h20 | h21
    · exact absurd (h10.trans h20.symm) h12
    · rw [h10, h21]; exact hd
    · rw [h11, h20]
      have hneg : det2 (D2.kerRay ((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 1).1)
          (D2.kerRay ((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 0).1)
          = -det2 (D2.kerRay ((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 0).1)
              (D2.kerRay ((D2.pureFan (Finset.filter_subset _ _ hi0)).coneRays σi 1).1) := by
        dsimp [det2]; ring
      rw [hneg, abs_neg]; exact hd
    · exact absurd (h11.trans h21.symm) h12
  exact ⟨h1, h2, h12, hReq, hh1M, hh2M, hI1, hI2, hker_sum, hdet, hcones⟩

/-- For any non-extra non-mass ray `g ∉ M`, its kernel direction `kerRay g` appears as a ray of
    `pureFan m` for EVERY `m ∈ M`! -/
lemma common_meets_every_pure {g : F.RayIdx} (hg : g ∉ D2.M) (hnotex : ¬ D2.IsExtra g)
    {m : F.RayIdx} (hm : m ∈ D2.M) :
    ∃ r : (D2.pureFan hm).RayIdx, D2.kerRay r.1 = D2.kerRay g := by
  by_cases hmI : m ∈ missedPure D2.M D2.P g
  · have hIne : (missedPure D2.M D2.P g).Nonempty := ⟨m, hmI⟩
    have hsp := D2.identR_spec hg hIne
    have hcard1 : (D2.identR g).card = 1 := by
      have h1 := hsp.2.2.1; have h2 := hsp.2.2.2.1
      by_contra hne; exact hnotex ⟨hg, hIne, by omega⟩
    obtain ⟨h, hReq⟩ := Finset.card_eq_one.mp hcard1
    have hhR : h ∈ D2.identR g := hReq ▸ Finset.mem_singleton_self h
    have hhM : h ∉ D2.M := Finset.disjoint_left.mp hsp.1 hhR
    obtain ⟨σ, hσ2, hσR⟩ := hsp.2.2.2.2.2.2.2.2.2.1 m hmI
    obtain ⟨k, hk⟩ := exists_coneRay_of_D_eq_zero (hσR h hhR)
    refine ⟨⟨h, hhM, ⟨σ, hσ2⟩, k, hk⟩, ?_⟩
    have hker := D2.kerRay_eq_sum_identR hg hIne
    rw [hReq, Finset.sum_singleton] at hker
    exact hker.symm
  · obtain ⟨r, hr⟩ := D2.mem_pureRay_of_not_missed hm hg hmI
    exact ⟨r, by rw [hr]⟩

/-- **Classification of coinciding kernel directions (`f = 2`):**
    If two distinct non-mass rays `g1 ≠ g2` have `kerRay g1 = kerRay g2`, then NEITHER is extra,
    both have nonempty missed sets partitioning `M`, and `identR g1 = {g2}`, `identR g2 = {g1}`. -/
lemma kerRay_eq_classify {g1 g2 : F.RayIdx} (hg1 : g1 ∉ D2.M) (hg2 : g2 ∉ D2.M)
    (hne : g1 ≠ g2) (hker : D2.kerRay g1 = D2.kerRay g2) :
    ¬ D2.IsExtra g1 ∧ ¬ D2.IsExtra g2 ∧
    (missedPure D2.M D2.P g1).Nonempty ∧ (missedPure D2.M D2.P g2).Nonempty ∧
    D2.identR g1 = {g2} ∧ D2.identR g2 = {g1} ∧
    missedPure D2.M D2.P g2 = D2.M \ missedPure D2.M D2.P g1 := by
  -- First, `g1` and `g2` cannot meet any common pure fiber `m ∈ M`.
  have hdisj_J : ∀ m ∈ D2.M, m ∈ missedPure D2.M D2.P g1 ∨ m ∈ missedPure D2.M D2.P g2 := by
    intro m hm
    by_contra hno; push Not at hno
    obtain ⟨r1, hr1⟩ := D2.mem_pureRay_of_not_missed hm hg1 hno.1
    obtain ⟨r2, hr2⟩ := D2.mem_pureRay_of_not_missed hm hg2 hno.2
    have hreq : r1 = r2 := D2.pureFan_ray_injective hm (by change D2.kerRay r1.1 = D2.kerRay r2.1; rw [hr1, hr2, hker])
    exact hne (hr1.symm.trans ((congrArg Subtype.val hreq).trans hr2))
  have hne_extra : ∀ {a b : F.RayIdx}, a ∉ D2.M → b ∉ D2.M →
      (∀ m ∈ D2.M, m ∈ missedPure D2.M D2.P a ∨ m ∈ missedPure D2.M D2.P b) →
      D2.kerRay a = D2.kerRay b → ¬ D2.IsExtra a := by
    intro a b _ hb hdisj hkab hex
    obtain ⟨h1, h2, h12, _, _, _, _, _, hsum_a, _, hcones⟩ := D2.extra_pair_spec hex
    obtain ⟨m, hmJ⟩ := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset (missedPure_ssubset D2.hsum D2.hpure hb))
    have hmM : m ∈ D2.M := (Finset.mem_sdiff.mp hmJ).1
    have hm_notb : m ∉ missedPure D2.M D2.P b := (Finset.mem_sdiff.mp hmJ).2
    have hma : m ∈ missedPure D2.M D2.P a := (hdisj m hmM).resolve_right hm_notb
    obtain ⟨rb, hrb⟩ := D2.mem_pureRay_of_not_missed hmM hb hm_notb
    obtain ⟨σ, hσ⟩ := hcones m hma
    have hsum_cone : D2.kerRay rb.1 =
        (D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 0) +
        (D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 1) := by
      have h01 : ((D2.pureFan hmM).coneRays σ 0).1 ≠ ((D2.pureFan hmM).coneRays σ 1).1 :=
        fun heq => by
          have := (D2.pureFan hmM).coneRays_injective σ (Subtype.ext heq)
          exact absurd this (by decide)
      have hsum_pair : D2.kerRay ((D2.pureFan hmM).coneRays σ 0).1 +
          D2.kerRay ((D2.pureFan hmM).coneRays σ 1).1 = D2.kerRay h1 + D2.kerRay h2 := by
        have h1 := Finset.sum_pair h01 (f := D2.kerRay)
        have h2 := Finset.sum_pair h12 (f := D2.kerRay)
        rw [← h1, hσ, h2]
      rw [hrb, ← hkab, hsum_a]; exact hsum_pair.symm
    have hrb_not : ∀ j : Fin 2, (D2.pureFan hmM).coneRays σ j ≠ rb := by
      intro j hj
      have hdet := det2_coneRays (D2.pureFan hmM) σ
      have heq0 : toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ j)) =
          (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 0)) +
          (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 1)) := by
        rw [hj]; change toReal (D2.kerRay rb.1) = _; rw [hsum_cone, toReal_add]; simp
      rcases fin2_eq_or 0 j with rfl | rfl
      · have h2 : (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 0)) +
            (0 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 1)) =
            (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 0)) +
            (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 1)) := by
          simpa using heq0
        obtain ⟨_, h01⟩ := unimod2_real_unique hdet h2; linarith
      · change toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 1)) = _ at heq0
        have h2 : (0 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 0)) +
            (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 1)) =
            (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 0)) +
            (1 : ℝ) • toReal ((D2.pureFan hmM).ray ((D2.pureFan hmM).coneRays σ 1)) := by
          simpa using heq0
        obtain ⟨h01, _⟩ := unimod2_real_unique hdet h2; linarith
    exact D2.pureFan_noRayInCone2D hmM σ rb hrb_not 1 1 zero_le_one zero_le_one
      (by change toReal (D2.kerRay rb.1) = _; rw [hsum_cone, toReal_add]; simp)
  have hnot1 : ¬ D2.IsExtra g1 := hne_extra hg1 hg2 hdisj_J hker
  have hnot2 : ¬ D2.IsExtra g2 := hne_extra hg2 hg1 (fun m hm => (hdisj_J m hm).symm) hker.symm
  have hI1_ne : (missedPure D2.M D2.P g1).Nonempty := by
    obtain ⟨m, hmJ⟩ := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset (missedPure_ssubset D2.hsum D2.hpure hg2))
    exact ⟨m, (hdisj_J m (Finset.mem_sdiff.mp hmJ).1).resolve_right (Finset.mem_sdiff.mp hmJ).2⟩
  have hI2_ne : (missedPure D2.M D2.P g2).Nonempty := by
    obtain ⟨m, hmJ⟩ := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset (missedPure_ssubset D2.hsum D2.hpure hg1))
    exact ⟨m, (hdisj_J m (Finset.mem_sdiff.mp hmJ).1).resolve_left (Finset.mem_sdiff.mp hmJ).2⟩
  have hfind_pair : ∀ {a b : F.RayIdx}, a ∉ D2.M → b ∉ D2.M → ¬ D2.IsExtra a →
      (missedPure D2.M D2.P a).Nonempty →
      (∀ m ∈ D2.M, m ∈ missedPure D2.M D2.P a ∨ m ∈ missedPure D2.M D2.P b) →
      D2.kerRay a = D2.kerRay b → D2.identR a = {b} := by
    intro a b ha hb hnotex hIa hdisj hkab
    have hsp := D2.identR_spec ha hIa
    have hcard1 : (D2.identR a).card = 1 := by
      have h1 := hsp.2.2.1; have h2 := hsp.2.2.2.1
      by_contra hne'; exact hnotex ⟨ha, hIa, by omega⟩
    obtain ⟨h, hReq⟩ := Finset.card_eq_one.mp hcard1
    have hhR : h ∈ D2.identR a := hReq ▸ Finset.mem_singleton_self h
    have hhM : h ∉ D2.M := Finset.disjoint_left.mp hsp.1 hhR
    have hker_h : D2.kerRay h = D2.kerRay b := by
      have hk := D2.kerRay_eq_sum_identR ha hIa
      rw [hReq, Finset.sum_singleton] at hk; rw [← hk, hkab]
    obtain ⟨m, hmJ⟩ := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset (missedPure_ssubset D2.hsum D2.hpure hb))
    have hmM : m ∈ D2.M := (Finset.mem_sdiff.mp hmJ).1
    have hm_notb : m ∉ missedPure D2.M D2.P b := (Finset.mem_sdiff.mp hmJ).2
    have hma : m ∈ missedPure D2.M D2.P a := (hdisj m hmM).resolve_right hm_notb
    obtain ⟨σ, hσ2, hσR⟩ := hsp.2.2.2.2.2.2.2.2.2.1 m hma
    obtain ⟨kh, hkh⟩ := exists_coneRay_of_D_eq_zero (hσR h hhR)
    let rh : (D2.pureFan hmM).RayIdx := ⟨h, hhM, ⟨σ, hσ2⟩, kh, hkh⟩
    obtain ⟨rb, hrb⟩ := D2.mem_pureRay_of_not_missed hmM hb hm_notb
    have heq : rh = rb := D2.pureFan_ray_injective hmM (by change D2.kerRay h = D2.kerRay rb.1; rw [hrb, hker_h])
    have hhb : h = b := (congrArg Subtype.val heq).trans hrb
    rw [hReq, hhb]
  have hR1 : D2.identR g1 = {g2} := hfind_pair hg1 hg2 hnot1 hI1_ne hdisj_J hker
  have hR2 : D2.identR g2 = {g1} := hfind_pair hg2 hg1 hnot2 hI2_ne (fun m hm => (hdisj_J m hm).symm) hker.symm
  have hI2_eq : missedPure D2.M D2.P g2 = D2.M \ missedPure D2.M D2.P g1 := by
    ext m
    simp only [Finset.mem_sdiff]
    constructor
    · intro hm2
      have hmM : m ∈ D2.M := (mem_missedPure_iff.mp hm2).1
      refine ⟨hmM, fun hm1 => ?_⟩
      have hsp := D2.identR_spec hg1 hI1_ne
      obtain ⟨σ, hσ2, hσR⟩ := hsp.2.2.2.2.2.2.2.2.2.1 m hm1
      exact (mem_missedPure_iff.mp hm2).2 σ hσ2 (hσR g2 (hR1 ▸ Finset.mem_singleton_self g2))
    · rintro ⟨hmM, hm_not1⟩
      exact (hdisj_J m hmM).resolve_left hm_not1
  exact ⟨hnot1, hnot2, hI1_ne, hI2_ne, hR1, hR2, hI2_eq⟩

/-- Every extra ray `g` is the UNIQUE non-mass ray with its `kerRay`. -/
lemma extra_kerRay_unique {g g' : F.RayIdx} (hex : D2.IsExtra g) (hg' : g' ∉ D2.M)
    (hker : D2.kerRay g' = D2.kerRay g) : g' = g := by
  by_contra hne
  exact (D2.kerRay_eq_classify hg' hex.1 hne hker).2.1 hex

/-- **Exact neighborhood of an extra ray `g` inside any pure fan `pureFan j` (`j ∈ M \ I(g)`):**
    1. No ray of `pureFan j` other than `g` lies in `openCone(kerRay h1, kerRay h2)`.
    2. Both `{h1, g}` and `{g, h2}` occur as maximal cones of `pureFan j`.
    3. Every maximal cone of `pureFan j` containing `g` has its other ray equal to `h1` or `h2`. -/
lemma extra_cones_in_pureFan {g h1 h2 : F.RayIdx} (hex : D2.IsExtra g)
    (h12 : h1 ≠ h2) (hReq : D2.identR g = {h1, h2})
    {j : F.RayIdx} (hj : j ∈ D2.M) (hj_notI : j ∉ missedPure D2.M D2.P g) :
    let u1 := D2.kerRay h1
    let u2 := D2.kerRay h2
    (∀ r : (D2.pureFan hj).RayIdx, r.1 ≠ g →
      ∀ a b : ℝ, 0 < a → 0 < b → toReal (D2.kerRay r.1) ≠ a • toReal u1 + b • toReal u2) ∧
    (∃ τ1 : (D2.pureFan hj).ConeIdx,
      ({((D2.pureFan hj).coneRays τ1 0).1, ((D2.pureFan hj).coneRays τ1 1).1} : Finset F.RayIdx) = {h1, g}) ∧
    (∃ τ2 : (D2.pureFan hj).ConeIdx,
      ({((D2.pureFan hj).coneRays τ2 0).1, ((D2.pureFan hj).coneRays τ2 1).1} : Finset F.RayIdx) = {g, h2}) ∧
    (∀ (τ : (D2.pureFan hj).ConeIdx) (k : Fin 2),
      ((D2.pureFan hj).coneRays τ k).1 = g →
      ((D2.pureFan hj).coneRays τ (other2 k)).1 = h1 ∨
      ((D2.pureFan hj).coneRays τ (other2 k)).1 = h2) := by
  intro u1 u2
  obtain ⟨h1', h2', h12', hReq', hh1'M, hh2'M, hI1', hI2', hsum_g', hdet', hcones'⟩ :=
    D2.extra_pair_spec hex
  have hpair_eq : (h1 = h1' ∧ h2 = h2') ∨ (h1 = h2' ∧ h2 = h1') := by
    have h1m : h1 ∈ ({h1', h2'} : Finset F.RayIdx) := by rw [← hReq', hReq]; simp
    have h2m : h2 ∈ ({h1', h2'} : Finset F.RayIdx) := by rw [← hReq', hReq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
    rcases h1m with rfl | rfl <;> rcases h2m with rfl | rfl
    · exact absurd rfl h12
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl h12
  have hh1M : h1 ∉ D2.M := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hh2M : h2 ∉ D2.M := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hI1 : missedPure D2.M D2.P h1 = ∅ := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hI2 : missedPure D2.M D2.P h2 = ∅ := by rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hsum_g : D2.kerRay g = u1 + u2 := by
    rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsum_g'
    · rw [hsum_g', add_comm]
  have hdet : |det2 u1 u2| = 1 := by
    rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdet'
    · have hneg : det2 u1 u2 = -det2 u2 u1 := by dsimp [det2]; ring
      rw [hneg, abs_neg]; exact hdet'
  -- Helper: any non-extra ray `r ∉ M` cannot lie in `openCone(u1, u2)` (use `pureFan i0` for `i0 ∈ I(g)`!).
  obtain ⟨i0, hi0I⟩ := hex.2.1
  have hi0M : i0 ∈ D2.M := Finset.filter_subset _ _ hi0I
  obtain ⟨σi, hσi⟩ := hcones' i0 hi0I
  have hσi_eq : ({((D2.pureFan hi0M).coneRays σi 0).1, ((D2.pureFan hi0M).coneRays σi 1).1} : Finset F.RayIdx) = {h1, h2} := by
    rw [hσi]; rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  have hno_common_in_open : ∀ r : F.RayIdx, r ∉ D2.M → ¬ D2.IsExtra r →
      ∀ a b : ℝ, 0 < a → 0 < b → toReal (D2.kerRay r) ≠ a • toReal u1 + b • toReal u2 := by
    intro r hrM hnotex a b ha hb hcomb
    obtain ⟨ri, hri⟩ := D2.common_meets_every_pure hrM hnotex hi0M
    have hpair_ord : (((D2.pureFan hi0M).coneRays σi 0).1 = h1 ∧ ((D2.pureFan hi0M).coneRays σi 1).1 = h2) ∨
        (((D2.pureFan hi0M).coneRays σi 0).1 = h2 ∧ ((D2.pureFan hi0M).coneRays σi 1).1 = h1) := by
      have hm1 : h1 ∈ ({((D2.pureFan hi0M).coneRays σi 0).1, ((D2.pureFan hi0M).coneRays σi 1).1} : Finset F.RayIdx) := by
        rw [hσi_eq]; simp
      have hm2 : h2 ∈ ({((D2.pureFan hi0M).coneRays σi 0).1, ((D2.pureFan hi0M).coneRays σi 1).1} : Finset F.RayIdx) := by
        rw [hσi_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h10 | h11 <;> rcases hm2 with h20 | h21
      · exact absurd (h10.trans h20.symm) h12
      · exact Or.inl ⟨h10.symm, h21.symm⟩
      · exact Or.inr ⟨h20.symm, h11.symm⟩
      · exact absurd (h11.trans h21.symm) h12
    have hri_not : ∀ k : Fin 2, (D2.pureFan hi0M).coneRays σi k ≠ ri := by
      intro k hk
      have hkr : D2.kerRay ((D2.pureFan hi0M).coneRays σi k).1 = D2.kerRay r := by
        rw [hk]; exact hri
      have hcomb' : toReal (D2.kerRay ((D2.pureFan hi0M).coneRays σi k).1) = a • toReal u1 + b • toReal u2 := by
        rw [hkr]; exact hcomb
      rcases hpair_ord with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ <;> rcases fin2_eq_or 0 k with rfl | rfl
      · rw [hc0] at hcomb'
        have h2 : (1 : ℝ) • toReal u1 + (0 : ℝ) • toReal u2 = a • toReal u1 + b • toReal u2 := by simpa [u1] using hcomb'
        obtain ⟨_, hb0⟩ := unimod2_real_unique hdet h2; linarith
      · change toReal (D2.kerRay ((D2.pureFan hi0M).coneRays σi 1).1) = _ at hcomb'
        rw [hc1] at hcomb'
        have h2 : (0 : ℝ) • toReal u1 + (1 : ℝ) • toReal u2 = a • toReal u1 + b • toReal u2 := by simpa [u2] using hcomb'
        obtain ⟨ha0, _⟩ := unimod2_real_unique hdet h2; linarith
      · rw [hc0] at hcomb'
        have h2 : (0 : ℝ) • toReal u1 + (1 : ℝ) • toReal u2 = a • toReal u1 + b • toReal u2 := by simpa [u2] using hcomb'
        obtain ⟨ha0, _⟩ := unimod2_real_unique hdet h2; linarith
      · change toReal (D2.kerRay ((D2.pureFan hi0M).coneRays σi 1).1) = _ at hcomb'
        rw [hc1] at hcomb'
        have h2 : (1 : ℝ) • toReal u1 + (0 : ℝ) • toReal u2 = a • toReal u1 + b • toReal u2 := by simpa [u1] using hcomb'
        obtain ⟨_, hb0⟩ := unimod2_real_unique hdet h2; linarith
    rcases hpair_ord with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · exact D2.pureFan_noRayInCone2D hi0M σi ri hri_not a b (le_of_lt ha) (le_of_lt hb)
        (by change toReal (D2.kerRay ri.1) = a • toReal (D2.kerRay ((D2.pureFan hi0M).coneRays σi 0).1) +
            b • toReal (D2.kerRay ((D2.pureFan hi0M).coneRays σi 1).1)
            rw [hri, hc0, hc1]; exact hcomb)
    · exact D2.pureFan_noRayInCone2D hi0M σi ri hri_not b a (le_of_lt hb) (le_of_lt ha)
        (by change toReal (D2.kerRay ri.1) = b • toReal (D2.kerRay ((D2.pureFan hi0M).coneRays σi 0).1) +
            a • toReal (D2.kerRay ((D2.pureFan hi0M).coneRays σi 1).1)
            rw [hri, hc0, hc1, add_comm]; exact hcomb)
  -- Part 1: No ray `r` of `pureFan hj` with `r.1 ≠ g` lies in `openCone(u1, u2)`!
  have hpart1 : ∀ r : (D2.pureFan hj).RayIdx, r.1 ≠ g →
      ∀ a b : ℝ, 0 < a → 0 < b → toReal (D2.kerRay r.1) ≠ a • toReal u1 + b • toReal u2 := by
    intro r hrg a b ha hb hcomb
    by_cases hexr : D2.IsExtra r.1
    · obtain ⟨k1, k2, hk12, _, hk1M, hk2M, hIk1, hIk2, hsum_r, hdet_k, hcones_k⟩ :=
        D2.extra_pair_spec hexr
      have hnotex_k1 : ¬ D2.IsExtra k1 := fun hx => by have h := hx.2.1; rw [hIk1] at h; exact Finset.not_nonempty_empty h
      have hnotex_k2 : ¬ D2.IsExtra k2 := fun hx => by have h := hx.2.1; rw [hIk2] at h; exact Finset.not_nonempty_empty h
      have hnotex_h1 : ¬ D2.IsExtra h1 := fun hx => by have h := hx.2.1; rw [hI1] at h; exact Finset.not_nonempty_empty h
      have hnotex_h2 : ¬ D2.IsExtra h2 := fun hx => by have h := hx.2.1; rw [hI2] at h; exact Finset.not_nonempty_empty h
      -- Neither `h1, h2` lies in `openCone(k1, k2)` (use `pureFan i'` for `i' ∈ I(r.1)`!).
      have hno_in_k : ∀ s : F.RayIdx, s ∉ D2.M → ¬ D2.IsExtra s →
          ∀ c d : ℝ, 0 < c → 0 < d → toReal (D2.kerRay s) ≠ c • toReal (D2.kerRay k1) + d • toReal (D2.kerRay k2) := by
        intro s hsM hnotex_s c d hc hd hcs
        obtain ⟨i', hi'⟩ := hexr.2.1
        have hi'M := Finset.filter_subset _ _ hi'
        obtain ⟨si, hsi⟩ := hcones_k i' hi'
        obtain ⟨rs, hrs⟩ := D2.common_meets_every_pure hsM hnotex_s hi'M
        have hp_k : (((D2.pureFan hi'M).coneRays si 0).1 = k1 ∧ ((D2.pureFan hi'M).coneRays si 1).1 = k2) ∨
            (((D2.pureFan hi'M).coneRays si 0).1 = k2 ∧ ((D2.pureFan hi'M).coneRays si 1).1 = k1) := by
          have hm1 : k1 ∈ ({((D2.pureFan hi'M).coneRays si 0).1, ((D2.pureFan hi'M).coneRays si 1).1} : Finset F.RayIdx) := by
            rw [hsi]; simp
          have hm2 : k2 ∈ ({((D2.pureFan hi'M).coneRays si 0).1, ((D2.pureFan hi'M).coneRays si 1).1} : Finset F.RayIdx) := by
            rw [hsi]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h10 | h11 <;> rcases hm2 with h20 | h21
          · exact absurd (h10.trans h20.symm) hk12
          · exact Or.inl ⟨h10.symm, h21.symm⟩
          · exact Or.inr ⟨h20.symm, h11.symm⟩
          · exact absurd (h11.trans h21.symm) hk12
        have hrs_not : ∀ idx : Fin 2, (D2.pureFan hi'M).coneRays si idx ≠ rs := by
          intro idx hidx
          have hks : D2.kerRay ((D2.pureFan hi'M).coneRays si idx).1 = D2.kerRay s := by rw [hidx]; exact hrs
          have hcs' : toReal (D2.kerRay ((D2.pureFan hi'M).coneRays si idx).1) =
              c • toReal (D2.kerRay k1) + d • toReal (D2.kerRay k2) := by rw [hks]; exact hcs
          rcases hp_k with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ <;> rcases fin2_eq_or 0 idx with rfl | rfl
          · rw [hc0] at hcs'
            have h2 : (1 : ℝ) • toReal (D2.kerRay k1) + (0 : ℝ) • toReal (D2.kerRay k2) =
                c • toReal (D2.kerRay k1) + d • toReal (D2.kerRay k2) := by simpa using hcs'
            obtain ⟨_, hd0⟩ := unimod2_real_unique hdet_k h2; linarith
          · change toReal (D2.kerRay ((D2.pureFan hi'M).coneRays si 1).1) = _ at hcs'; rw [hc1] at hcs'
            have h2 : (0 : ℝ) • toReal (D2.kerRay k1) + (1 : ℝ) • toReal (D2.kerRay k2) =
                c • toReal (D2.kerRay k1) + d • toReal (D2.kerRay k2) := by simpa using hcs'
            obtain ⟨hc0', _⟩ := unimod2_real_unique hdet_k h2; linarith
          · rw [hc0] at hcs'
            have h2 : (0 : ℝ) • toReal (D2.kerRay k1) + (1 : ℝ) • toReal (D2.kerRay k2) =
                c • toReal (D2.kerRay k1) + d • toReal (D2.kerRay k2) := by simpa using hcs'
            obtain ⟨hc0', _⟩ := unimod2_real_unique hdet_k h2; linarith
          · change toReal (D2.kerRay ((D2.pureFan hi'M).coneRays si 1).1) = _ at hcs'; rw [hc1] at hcs'
            have h2 : (1 : ℝ) • toReal (D2.kerRay k1) + (0 : ℝ) • toReal (D2.kerRay k2) =
                c • toReal (D2.kerRay k1) + d • toReal (D2.kerRay k2) := by simpa using hcs'
            obtain ⟨_, hd0⟩ := unimod2_real_unique hdet_k h2; linarith
        rcases hp_k with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
        · exact D2.pureFan_noRayInCone2D hi'M si rs hrs_not c d (le_of_lt hc) (le_of_lt hd)
            (by change toReal (D2.kerRay rs.1) = c • toReal (D2.kerRay ((D2.pureFan hi'M).coneRays si 0).1) +
                d • toReal (D2.kerRay ((D2.pureFan hi'M).coneRays si 1).1)
                rw [hrs, hc0, hc1]; exact hcs)
        · exact D2.pureFan_noRayInCone2D hi'M si rs hrs_not d c (le_of_lt hd) (le_of_lt hc)
            (by change toReal (D2.kerRay rs.1) = d • toReal (D2.kerRay ((D2.pureFan hi'M).coneRays si 0).1) +
                c • toReal (D2.kerRay ((D2.pureFan hi'M).coneRays si 1).1)
                rw [hrs, hc0, hc1, add_comm]; exact hcs)
      have hmeet : (1 : ℝ) • toReal (D2.kerRay k1) + (1 : ℝ) • toReal (D2.kerRay k2) = a • toReal u1 + b • toReal u2 := by
        rw [one_smul, one_smul, ← toReal_add, ← hsum_r]; exact hcomb
      have hcoin := unimod2_openCones_disjoint_or_eq hdet hdet_k
        (hno_common_in_open k1 hk1M hnotex_k1) (hno_common_in_open k2 hk2M hnotex_k2)
        (hno_in_k h1 hh1M hnotex_h1) (hno_in_k h2 hh2M hnotex_h2)
        zero_lt_one zero_lt_one ha hb hmeet
      have hker_eq : D2.kerRay r.1 = D2.kerRay g := by
        rw [hsum_r, hsum_g]; rcases hcoin with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, add_comm]
      exact hrg (D2.extra_kerRay_unique hex r.2.1 hker_eq)
    · exact hno_common_in_open r.1 r.2.1 hexr a b ha hb hcomb
  -- Helper: rays `h1, h2, g` are all in `pureFan hj`.
  obtain ⟨rh1, hrh1⟩ := D2.mem_pureRay_of_not_missed hj hh1M (by rw [hI1]; simp)
  obtain ⟨rh2, hrh2⟩ := D2.mem_pureRay_of_not_missed hj hh2M (by rw [hI2]; simp)
  obtain ⟨rg, hrg⟩ := D2.mem_pureRay_of_not_missed hj hex.1 hj_notI
  -- Helper: for `w = (1 + δ1) u1 + (1 + δ2) u2` lying in `openCone(u_a, u_g)` where `{a, b} = {1, 2}`,
  -- the cone of `pureFan hj` containing `w` must have rays `{h_a, g}`!
  have hfind_subcone : ∀ (ha_ray hb_ray : F.RayIdx),
      ((ha_ray = h1 ∧ hb_ray = h2) ∨ (ha_ray = h2 ∧ hb_ray = h1)) →
      ∃ τ : (D2.pureFan hj).ConeIdx,
        ({((D2.pureFan hj).coneRays τ 0).1, ((D2.pureFan hj).coneRays τ 1).1} : Finset F.RayIdx) = {ha_ray, g} := by
    intro ha_ray hb_ray hord
    let ua := D2.kerRay ha_ray
    let ub := D2.kerRay hb_ray
    let ug := D2.kerRay g
    have hug : ug = ua + ub := by
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsum_g
      · dsimp [ug, ua, ub]; rw [hsum_g, add_comm]
    have hdet_ab : |det2 ua ub| = 1 := by
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdet
      · have : det2 ua ub = -det2 u1 u2 := by dsimp [ua, ub, u1, u2, det2]; ring
        rw [this, abs_neg]; exact hdet
    have hdet_ag : |det2 ua ug| = 1 := by
      have : det2 ua ug = det2 ua ub := by rw [hug]; dsimp [det2]; ring
      rw [this]; exact hdet_ab
    have hno_in_ag : ∀ r : (D2.pureFan hj).RayIdx, ∀ a b : ℝ, 0 < a → 0 < b →
        toReal (D2.kerRay r.1) ≠ a • toReal ua + b • toReal ug := by
      intro r a b ha hb hcomb
      have hcomb_ab : toReal (D2.kerRay r.1) = (a + b) • toReal ua + b • toReal ub := by
        rw [hcomb, hug, toReal_add]; ext k; simp; ring
      have hr_ne_g : r.1 ≠ g := by
        intro heq; rw [heq] at hcomb
        have h2 : (0 : ℝ) • toReal ua + (1 : ℝ) • toReal ug = a • toReal ua + b • toReal ug := by simpa [ug] using hcomb
        obtain ⟨ha0, _⟩ := unimod2_real_unique hdet_ag h2; linarith
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpart1 r hr_ne_g (a + b) b (by linarith) hb hcomb_ab
      · exact hpart1 r hr_ne_g b (a + b) hb (by linarith) (by rw [hcomb_ab, add_comm])
    let w : Fin 2 → ℝ := (1 : ℝ) • toReal ua + (1 : ℝ) • toReal ug
    obtain ⟨τ, c, hc0, hw⟩ := (D2.pureFan hj).complete w
    rw [Fin.sum_univ_two] at hw
    let r0 := (D2.pureFan hj).coneRays τ 0
    let r1 := (D2.pureFan hj).coneRays τ 1
    have hdet_τ : |det2 (D2.kerRay r0.1) (D2.kerRay r1.1)| = 1 := det2_coneRays (D2.pureFan hj) τ
    have hc0_pos : 0 < c 0 := by
      rcases eq_or_lt_of_le (hc0 0) with hc00 | hpos
      · exfalso
        rw [← hc00, zero_smul, zero_add] at hw
        rcases eq_or_lt_of_le (hc0 1) with hc10 | hc1pos
        · rw [← hc10, zero_smul] at hw
          have h2 : (1 : ℝ) • toReal ua + (1 : ℝ) • toReal ug = (0 : ℝ) • toReal ua + (0 : ℝ) • toReal ug := by
            simpa [w] using hw
          obtain ⟨h10, _⟩ := unimod2_real_unique hdet_ag h2; linarith
        · apply hno_in_ag r1 (1 / c 1) (1 / c 1) (one_div_pos.mpr hc1pos) (one_div_pos.mpr hc1pos)
          ext k; have hk := congrFun hw k
          simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at hk ⊢
          change toReal ua k + toReal ug k = c 1 * toReal (D2.kerRay r1.1) k at hk
          field_simp [ne_of_gt hc1pos]; linarith
      · exact hpos
    have hc1_pos : 0 < c 1 := by
      rcases eq_or_lt_of_le (hc0 1) with hc10 | hpos
      · exfalso
        rw [← hc10, zero_smul, add_zero] at hw
        apply hno_in_ag r0 (1 / c 0) (1 / c 0) (one_div_pos.mpr hc0_pos) (one_div_pos.mpr hc0_pos)
        ext k; have hk := congrFun hw k
        simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at hk ⊢
        change toReal ua k + toReal ug k = c 0 * toReal (D2.kerRay r0.1) k at hk
        field_simp [ne_of_gt hc0_pos]; linarith
      · exact hpos
    have hout_τ : ∀ (s : (D2.pureFan hj).RayIdx) (x y : ℝ), 0 < x → 0 < y →
        toReal (D2.kerRay s.1) ≠ x • toReal (D2.kerRay r0.1) + y • toReal (D2.kerRay r1.1) := by
      intro s x y hx hy hcs
      by_cases hmem : ∃ l : Fin 2, (D2.pureFan hj).coneRays τ l = s
      · obtain ⟨l, hl⟩ := hmem
        rcases fin2_eq_or 0 l with rfl | rfl
        · have h2 : (1 : ℝ) • toReal (D2.kerRay r0.1) + (0 : ℝ) • toReal (D2.kerRay r1.1) =
              x • toReal (D2.kerRay r0.1) + y • toReal (D2.kerRay r1.1) := by
            simp only [one_smul, zero_smul, add_zero]; change toReal (D2.kerRay ((D2.pureFan hj).coneRays τ 0).1) = _
            rw [hl]; exact hcs
          obtain ⟨_, hy0⟩ := unimod2_real_unique hdet_τ h2; linarith
        · have h2 : (0 : ℝ) • toReal (D2.kerRay r0.1) + (1 : ℝ) • toReal (D2.kerRay r1.1) =
              x • toReal (D2.kerRay r0.1) + y • toReal (D2.kerRay r1.1) := by
            simp only [one_smul, zero_smul, zero_add]; change toReal (D2.kerRay ((D2.pureFan hj).coneRays τ (other2 0)).1) = _
            rw [hl]; exact hcs
          obtain ⟨hx0, _⟩ := unimod2_real_unique hdet_τ h2; linarith
      · push Not at hmem
        exact D2.pureFan_noRayInCone2D hj τ s hmem x y (le_of_lt hx) (le_of_lt hy) hcs
    let rha : (D2.pureFan hj).RayIdx := if ha_ray = h1 then rh1 else rh2
    have hrha : rha.1 = ha_ray := by
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [rha, hrh1]
      · simp [rha, h12.symm, hrh2]
    have hcoin := unimod2_openCones_disjoint_or_eq hdet_ag hdet_τ
      (hno_in_ag r0) (hno_in_ag r1)
      (by simpa [ua, hrha] using hout_τ rha) (by simpa [ug, hrg] using hout_τ rg)
      hc0_pos hc1_pos zero_lt_one zero_lt_one hw.symm
    refine ⟨τ, ?_⟩
    rcases hcoin with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · have er0 : r0.1 = ha_ray := (congrArg Subtype.val (D2.pureFan_ray_injective hj (by change D2.kerRay r0.1 = D2.kerRay rha.1; rw [hrha]; exact e0))).trans hrha
      have er1 : r1.1 = g := (congrArg Subtype.val (D2.pureFan_ray_injective hj (by change D2.kerRay r1.1 = D2.kerRay rg.1; rw [hrg]; exact e1))).trans hrg
      change ({r0.1, r1.1} : Finset F.RayIdx) = {ha_ray, g}
      rw [er0, er1]
    · have er0 : r0.1 = g := (congrArg Subtype.val (D2.pureFan_ray_injective hj (by change D2.kerRay r0.1 = D2.kerRay rg.1; rw [hrg]; exact e0))).trans hrg
      have er1 : r1.1 = ha_ray := (congrArg Subtype.val (D2.pureFan_ray_injective hj (by change D2.kerRay r1.1 = D2.kerRay rha.1; rw [hrha]; exact e1))).trans hrha
      change ({r0.1, r1.1} : Finset F.RayIdx) = {ha_ray, g}
      rw [er0, er1, Finset.pair_comm]
  refine ⟨hpart1, hfind_subcone h1 h2 (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
  · obtain ⟨τ2, hτ2⟩ := hfind_subcone h2 h1 (Or.inr ⟨rfl, rfl⟩)
    exact ⟨τ2, by rw [hτ2, Finset.pair_comm]⟩
  · -- Part 4: Any cone `τ` of `pureFan hj` containing `g` has its other ray equal to `h1` or `h2`.
    intro τ k hkg
    let r := (D2.pureFan hj).coneRays τ (other2 k)
    have hrg_ne : r.1 ≠ g := fun heq =>
      other2_ne k ((D2.pureFan hj).coneRays_injective τ (Subtype.ext (heq.trans hkg.symm)))
    obtain ⟨α, β, hr_eq⟩ := unimod2_int_expand hdet (D2.kerRay r.1)
    have hdet_τ := det2_coneRays (D2.pureFan hj) τ
    have hdet_gr : |det2 (D2.kerRay g) (D2.kerRay r.1)| = 1 := by
      rcases fin2_eq_or 0 k with rfl | rfl
      · change ((D2.pureFan hj).coneRays τ 0).1 = g at hkg
        rw [← hkg]; exact hdet_τ
      · change ((D2.pureFan hj).coneRays τ 1).1 = g at hkg
        have hr0 : r = (D2.pureFan hj).coneRays τ 0 := by simp [r, other2]
        have hneg : det2 (D2.kerRay g) (D2.kerRay r.1) = -det2 (D2.kerRay r.1) (D2.kerRay g) := by dsimp [det2]; ring
        rw [hneg, abs_neg, ← hkg, hr0]; exact hdet_τ
    have hdet_ba : |β - α| = 1 := by
      have h1 : det2 (D2.kerRay g) (D2.kerRay r.1) = (β - α) * det2 u1 u2 := by
        rw [hsum_g, hr_eq]; dsimp [det2]; ring
      rw [h1, abs_mul, hdet, mul_one] at hdet_gr; exact hdet_gr
    have hnot_in_τ : ∀ (s : (D2.pureFan hj).RayIdx) (c d : ℝ), 0 < c → 0 < d →
        toReal (D2.kerRay s.1) = c • toReal (D2.kerRay g) + d • toReal (D2.kerRay r.1) → False := by
      intro s c d hc hd hcs
      have hs_not : ∀ l : Fin 2, (D2.pureFan hj).coneRays τ l ≠ s := by
        intro l hl
        have hls : D2.kerRay ((D2.pureFan hj).coneRays τ l).1 = D2.kerRay s.1 := by rw [hl]
        have hcs' : toReal (D2.kerRay ((D2.pureFan hj).coneRays τ l).1) =
            c • toReal (D2.kerRay g) + d • toReal (D2.kerRay r.1) := by rw [hls]; exact hcs
        rcases fin2_eq_or k l with rfl | rfl
        · rw [hkg] at hcs'
          have h2 : (1 : ℝ) • toReal (D2.kerRay g) + (0 : ℝ) • toReal (D2.kerRay r.1) =
              c • toReal (D2.kerRay g) + d • toReal (D2.kerRay r.1) := by simpa using hcs'
          obtain ⟨_, hd0⟩ := unimod2_real_unique hdet_gr h2; linarith
        · change toReal (D2.kerRay r.1) = _ at hcs'
          have h2 : (0 : ℝ) • toReal (D2.kerRay g) + (1 : ℝ) • toReal (D2.kerRay r.1) =
              c • toReal (D2.kerRay g) + d • toReal (D2.kerRay r.1) := by simpa using hcs'
          obtain ⟨hc0, _⟩ := unimod2_real_unique hdet_gr h2; linarith
      rcases fin2_eq_or 0 k with rfl | rfl
      · exact D2.pureFan_noRayInCone2D hj τ s hs_not c d (le_of_lt hc) (le_of_lt hd)
          (by change toReal (D2.kerRay s.1) = c • toReal (D2.kerRay ((D2.pureFan hj).coneRays τ 0).1) +
              d • toReal (D2.kerRay r.1); rw [hkg]; exact hcs)
      · have hr0 : r = (D2.pureFan hj).coneRays τ 0 := by simp [r, other2]
        exact D2.pureFan_noRayInCone2D hj τ s hs_not d c (le_of_lt hd) (le_of_lt hc)
          (by change toReal (D2.kerRay s.1) = d • toReal (D2.kerRay ((D2.pureFan hj).coneRays τ 0).1) +
              c • toReal (D2.kerRay ((D2.pureFan hj).coneRays τ 1).1)
              rw [← hr0, show ((D2.pureFan hj).coneRays τ 1).1 = g from hkg, add_comm]; exact hcs)
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet_ba with hba | hba
    · -- `β = α + 1`:
      by_cases hα0 : α = 0
      · right
        have hβ1 : β = 1 := by omega
        have hreq : D2.kerRay r.1 = D2.kerRay rh2.1 := by rw [hr_eq, hα0, hβ1, hrh2]; simp [u2]
        exact (congrArg Subtype.val (D2.pureFan_ray_injective hj hreq)).trans hrh2
      · by_cases hαpos : 0 < α
        · exfalso
          exact hpart1 r hrg_ne (α : ℝ) (β : ℝ) (by exact_mod_cast hαpos)
            (by exact_mod_cast (by omega : 0 < β)) (by rw [hr_eq, toReal_add, toReal_smul, toReal_smul])
        · exfalso
          have hαneg : 0 < -α := by omega
          apply hnot_in_τ rh2 ((-α : ℤ) : ℝ) 1 (by exact_mod_cast hαneg) zero_lt_one
          rw [hrh2, hsum_g, hr_eq, toReal_add, toReal_add, toReal_smul, toReal_smul]
          have hβeq : (β : ℝ) = (α : ℝ) + 1 := by exact_mod_cast (by omega : β = α + 1)
          ext idx; simp only [u1, u2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg, one_mul, hβeq]
          ring
    · -- `β = α - 1`:
      by_cases hα1 : α = 1
      · left
        have hβ0 : β = 0 := by omega
        have hreq : D2.kerRay r.1 = D2.kerRay rh1.1 := by rw [hr_eq, hα1, hβ0, hrh1]; simp [u1]
        exact (congrArg Subtype.val (D2.pureFan_ray_injective hj hreq)).trans hrh1
      · by_cases hαge2 : 2 ≤ α
        · exfalso
          exact hpart1 r hrg_ne (α : ℝ) (β : ℝ) (by exact_mod_cast (by omega : 0 < α))
            (by exact_mod_cast (by omega : 0 < β)) (by rw [hr_eq, toReal_add, toReal_smul, toReal_smul])
        · exfalso
          have h1mα : 0 < 1 - α := by omega
          apply hnot_in_τ rh1 ((1 - α : ℤ) : ℝ) 1 (by exact_mod_cast h1mα) zero_lt_one
          rw [hrh1, hsum_g, hr_eq, toReal_add, toReal_add, toReal_smul, toReal_smul]
          have hβeq : (β : ℝ) = (α : ℝ) - 1 := by exact_mod_cast (by omega : β = α - 1)
          ext idx; simp only [u1, u2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_one, one_mul, hβeq]
          ring

/-! #### Common smooth complete 2D fan `commonFan0` (`Σ₀`) -/

/-- Extract an ordered pair `Fin 2 → α` from any 2-element Finset `S`. -/
def pairOfCardTwo {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 2) : Fin 2 → α :=
  let p := Finset.card_eq_two.mp h
  let a := Classical.choose p
  let b := Classical.choose (Classical.choose_spec p)
  fun j => if j = 0 then a else b

lemma pairOfCardTwo_spec {α : Type*} [DecidableEq α] {S : Finset α} (h : S.card = 2) :
    pairOfCardTwo h 0 ≠ pairOfCardTwo h 1 ∧
    ({pairOfCardTwo h 0, pairOfCardTwo h 1} : Finset α) = S := by
  let p := Finset.card_eq_two.mp h
  set a := Classical.choose p
  set hb := Classical.choose_spec p
  set b := Classical.choose hb
  obtain ⟨hab, hS⟩ := Classical.choose_spec hb
  have h0 : pairOfCardTwo h 0 = a := by simp [pairOfCardTwo, a]
  have h1 : pairOfCardTwo h 1 = b := by simp [pairOfCardTwo, b]
  exact ⟨by rw [h0, h1]; exact hab, by rw [h0, h1, ← hS]⟩

/-- Common rays: non-extra rays of `pureFan hm0` (one canonical representative per common kernel direction). -/
abbrev CommonRay := { r : (D2.pureFan D2.hm0).RayIdx // ¬ D2.IsExtra r.1 }

/-- A 2-element set of `CommonRay` is a cone of `Σ₀` iff it is either an uncut cone of `pureFan hm0`
    or the pair `identR g` of an extra ray `g` of `pureFan hm0`. -/
def IsCommonCone (S : Finset D2.CommonRay) : Prop :=
  S.card = 2 ∧
  ((∃ τ : (D2.pureFan D2.hm0).ConeIdx,
      ∀ r : D2.CommonRay, r ∈ S ↔ ∃ j : Fin 2, (D2.pureFan D2.hm0).coneRays τ j = r.1) ∨
   (∃ g : (D2.pureFan D2.hm0).RayIdx, D2.IsExtra g.1 ∧
      ∀ r : D2.CommonRay, r ∈ S ↔ r.1.1 ∈ D2.identR g.1))

abbrev CommonCone := { S : Finset D2.CommonRay // D2.IsCommonCone S }

/-- Every non-mass, non-extra ray `g` has a canonical representative in `CommonRay` with the same `kerRay`. -/
lemma exists_commonRay_of_nonExtra {g : F.RayIdx} (hg : g ∉ D2.M) (hnotex : ¬ D2.IsExtra g) :
    ∃ r : D2.CommonRay, D2.kerRay r.1.1 = D2.kerRay g := by
  obtain ⟨r0, hr0⟩ := D2.common_meets_every_pure hg hnotex D2.hm0
  have hnotex_r0 : ¬ D2.IsExtra r0.1 := fun hex => by
    have heq := D2.extra_kerRay_unique hex hg hr0.symm
    exact hnotex (heq ▸ hex)
  exact ⟨⟨r0, hnotex_r0⟩, hr0⟩

lemma commonRay_injective : Function.Injective (fun r : D2.CommonRay => D2.kerRay r.1.1) := by
  intro r1 r2 h
  exact Subtype.ext (D2.pureFan_ray_injective D2.hm0 h)

/-- Helper: given a `CommonCone S` and `j : Fin 2`, find a `pureFan hm0` cone `τ` containing
    `r_keep = pairOfCardTwo S (other2 j)` whose other ray is either `r_drop = pairOfCardTwo S j`
    or an extra ray `g` with `kerRay g = kerRay r_drop + kerRay r_keep`. -/
lemma pureFan_cone_of_commonCone (S : D2.CommonCone) (j : Fin 2) :
    let r_drop := pairOfCardTwo S.2.1 j
    let r_keep := pairOfCardTwo S.2.1 (other2 j)
    ∃ (τ : (D2.pureFan D2.hm0).ConeIdx) (k_keep : Fin 2),
      (D2.pureFan D2.hm0).coneRays τ k_keep = r_keep.1 ∧
      let r_other := (D2.pureFan D2.hm0).coneRays τ (other2 k_keep)
      (r_other = r_drop.1 ∨
        (D2.IsExtra r_other.1 ∧ D2.kerRay r_other.1 = D2.kerRay r_drop.1.1 + D2.kerRay r_keep.1.1)) := by
  intro r_drop r_keep
  have hne_rk : r_drop ≠ r_keep := by
    have h01 := (pairOfCardTwo_spec S.2.1).1
    rcases fin2_eq_or 0 j with rfl | rfl
    · exact h01
    · exact h01.symm
  have hS_eq : ({r_drop, r_keep} : Finset D2.CommonRay) = S.1 := by
    have hs := (pairOfCardTwo_spec S.2.1).2
    rcases fin2_eq_or 0 j with rfl | rfl
    · exact hs
    · change ({pairOfCardTwo S.2.1 1, pairOfCardTwo S.2.1 0} : Finset _) = S.1
      rw [Finset.pair_comm]; exact hs
  have hr_drop_mem : r_drop ∈ S.1 := hS_eq ▸ Finset.mem_insert_self r_drop {r_keep}
  have hr_keep_mem : r_keep ∈ S.1 := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r_keep)
  rcases S.2.2 with ⟨τ, hτ⟩ | ⟨g, hg_ex, hg_set⟩
  · obtain ⟨k_keep, hk_keep⟩ := (hτ r_keep).mp hr_keep_mem
    obtain ⟨k_drop, hk_drop⟩ := (hτ r_drop).mp hr_drop_mem
    have hkd_ne : k_drop ≠ k_keep := fun heq =>
      hne_rk (Subtype.ext (hk_drop.symm.trans ((congrArg _ heq).trans hk_keep)))
    have hkd_eq : k_drop = other2 k_keep := by
      rcases fin2_eq_or k_keep k_drop with rfl | rfl
      · exact absurd rfl hkd_ne
      · rfl
    exact ⟨τ, k_keep, hk_keep, Or.inl (hkd_eq ▸ hk_drop)⟩
  · have h_drop_R : r_drop.1.1 ∈ D2.identR g.1 := (hg_set r_drop).mp hr_drop_mem
    have h_keep_R : r_keep.1.1 ∈ D2.identR g.1 := (hg_set r_keep).mp hr_keep_mem
    have hne_val : r_drop.1.1 ≠ r_keep.1.1 := fun h => hne_rk (Subtype.ext (Subtype.ext h))
    have hReq : D2.identR g.1 = {r_keep.1.1, r_drop.1.1} := by
      have hsub : ({r_keep.1.1, r_drop.1.1} : Finset F.RayIdx) ⊆ D2.identR g.1 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h_keep_R
        · rwa [Finset.mem_singleton.mp hx']
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_val.symm, hg_ex.2.2])).symm
    have hm0_notI : D2.m0 ∉ missedPure D2.M D2.P g.1 := D2.not_missed_of_pureRay D2.hm0 g
    obtain ⟨_, ⟨τ, hτ⟩, _, _⟩ := D2.extra_cones_in_pureFan hg_ex hne_val.symm hReq D2.hm0 hm0_notI
    have hmem_k : r_keep.1.1 ∈ ({((D2.pureFan D2.hm0).coneRays τ 0).1, ((D2.pureFan D2.hm0).coneRays τ 1).1} : Finset F.RayIdx) := by
      rw [hτ]; simp
    have hmem_g : g.1 ∈ ({((D2.pureFan D2.hm0).coneRays τ 0).1, ((D2.pureFan D2.hm0).coneRays τ 1).1} : Finset F.RayIdx) := by
      rw [hτ]; simp
    have hkg_ne : r_keep.1.1 ≠ g.1 := fun heq => r_keep.2 (heq ▸ hg_ex)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_k hmem_g
    have hker_g : D2.kerRay g.1 = D2.kerRay r_drop.1.1 + D2.kerRay r_keep.1.1 := by
      rw [D2.kerRay_eq_sum_identR hg_ex.1 hg_ex.2.1, hReq, Finset.sum_pair hne_val.symm, add_comm]
    rcases hmem_k with hk0 | hk1 <;> rcases hmem_g with hg0 | hg1
    · exact absurd (hk0.trans hg0.symm) hkg_ne
    · refine ⟨τ, 0, Subtype.ext hk0.symm, Or.inr ?_⟩
      have hr1 : ((D2.pureFan D2.hm0).coneRays τ (other2 0)).1 = g.1 := hg1.symm
      rw [hr1]; exact ⟨hg_ex, hker_g⟩
    · refine ⟨τ, 1, Subtype.ext hk1.symm, Or.inr ?_⟩
      have hr0 : ((D2.pureFan D2.hm0).coneRays τ (other2 1)).1 = g.1 := hg0.symm
      rw [hr0]; exact ⟨hg_ex, hker_g⟩
    · exact absurd (hk1.trans hg1.symm) hkg_ne

/-- **The common smooth complete 2D fan `Σ₀` (`commonFan0`)** obtained by deleting all extra rays
    from `pureFan hm0` and merging their adjacent cone pairs. -/
def commonFan0 : SmoothFanD 2 :=
  let coneRaysFn (S : D2.CommonCone) (j : Fin 2) : D2.CommonRay := pairOfCardTwo S.2.1 j
  have hcone_unimod : ∀ S : D2.CommonCone,
      |(Matrix.of (fun a b => D2.kerRay (coneRaysFn S a).1.1 b)).det| = 1 := by
    intro S
    obtain ⟨τ, k_keep, hk_keep, hother⟩ := D2.pureFan_cone_of_commonCone S 0
    have hdet_τ := det2_coneRays (D2.pureFan D2.hm0) τ
    have hdet_ord : |det2 (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ (other2 k_keep)).1)
        (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ k_keep).1)| = 1 := by
      rcases fin2_eq_or 0 k_keep with rfl | rfl
      · change |det2 (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1)
            (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1)| = 1
        have : det2 (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1)
            (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1)
            = -det2 (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1)
              (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1) := by dsimp [det2]; ring
        rw [this, abs_neg]; exact hdet_τ
      · exact hdet_τ
    rw [hk_keep] at hdet_ord
    rw [Matrix.det_fin_two]
    change |det2 (D2.kerRay (pairOfCardTwo S.2.1 0).1.1) (D2.kerRay (pairOfCardTwo S.2.1 1).1.1)| = 1
    rcases hother with hEq | ⟨_, hSum⟩
    · rw [hEq] at hdet_ord; exact hdet_ord
    · rw [hSum] at hdet_ord
      have hsame : det2 (D2.kerRay (pairOfCardTwo S.2.1 0).1.1 + D2.kerRay (pairOfCardTwo S.2.1 1).1.1)
          (D2.kerRay (pairOfCardTwo S.2.1 1).1.1)
          = det2 (D2.kerRay (pairOfCardTwo S.2.1 0).1.1) (D2.kerRay (pairOfCardTwo S.2.1 1).1.1) := by
        dsimp [det2]; ring
      rw [← hsame]; exact hdet_ord
  have hcone_ne : Nonempty D2.CommonCone := by
    obtain ⟨τ⟩ := (D2.pureFan D2.hm0).coneNonempty
    let r0 := (D2.pureFan D2.hm0).coneRays τ 0
    let r1 := (D2.pureFan D2.hm0).coneRays τ 1
    by_cases h0ex : D2.IsExtra r0.1
    · obtain ⟨h1, h2, h12, hReq, hh1M, hh2M, hI1, hI2, _, _, _⟩ := D2.extra_pair_spec h0ex
      obtain ⟨c1, hc1⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh1M (by rw [hI1]; simp)
      obtain ⟨c2, hc2⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh2M (by rw [hI2]; simp)
      have hc1_ne : ¬ D2.IsExtra c1.1 := fun hx => by have h := hx.2.1; rw [hc1, hI1] at h; exact Finset.not_nonempty_empty h
      have hc2_ne : ¬ D2.IsExtra c2.1 := fun hx => by have h := hx.2.1; rw [hc2, hI2] at h; exact Finset.not_nonempty_empty h
      let cr1 : D2.CommonRay := ⟨c1, hc1_ne⟩
      let cr2 : D2.CommonRay := ⟨c2, hc2_ne⟩
      have hne12 : cr1 ≠ cr2 := fun heq => h12 (hc1.symm.trans ((congrArg (fun x : D2.CommonRay => x.1.1) heq).trans hc2))
      refine ⟨⟨{cr1, cr2}, Finset.card_pair hne12, Or.inr ⟨r0, h0ex, fun r => ?_⟩⟩⟩
      rw [hReq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · left; exact hc1
        · right; exact hc2
      · rintro (h | h)
        · left; exact Subtype.ext (Subtype.ext (h.trans hc1.symm))
        · right; exact Subtype.ext (Subtype.ext (h.trans hc2.symm))
    · by_cases h1ex : D2.IsExtra r1.1
      · obtain ⟨h1, h2, h12, hReq, hh1M, hh2M, hI1, hI2, _, _, _⟩ := D2.extra_pair_spec h1ex
        obtain ⟨c1, hc1⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh1M (by rw [hI1]; simp)
        obtain ⟨c2, hc2⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh2M (by rw [hI2]; simp)
        have hc1_ne : ¬ D2.IsExtra c1.1 := fun hx => by have h := hx.2.1; rw [hc1, hI1] at h; exact Finset.not_nonempty_empty h
        have hc2_ne : ¬ D2.IsExtra c2.1 := fun hx => by have h := hx.2.1; rw [hc2, hI2] at h; exact Finset.not_nonempty_empty h
        let cr1 : D2.CommonRay := ⟨c1, hc1_ne⟩
        let cr2 : D2.CommonRay := ⟨c2, hc2_ne⟩
        have hne12 : cr1 ≠ cr2 := fun heq => h12 (hc1.symm.trans ((congrArg (fun x : D2.CommonRay => x.1.1) heq).trans hc2))
        refine ⟨⟨{cr1, cr2}, Finset.card_pair hne12, Or.inr ⟨r1, h1ex, fun r => ?_⟩⟩⟩
        rw [hReq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · left; exact hc1
          · right; exact hc2
        · rintro (h | h)
          · left; exact Subtype.ext (Subtype.ext (h.trans hc1.symm))
          · right; exact Subtype.ext (Subtype.ext (h.trans hc2.symm))
      · let cr0 : D2.CommonRay := ⟨r0, h0ex⟩
        let cr1 : D2.CommonRay := ⟨r1, h1ex⟩
        have hne01 : cr0 ≠ cr1 := fun heq => by
          have := (D2.pureFan D2.hm0).coneRays_injective τ (congrArg Subtype.val heq)
          exact absurd this (by decide)
        refine ⟨⟨{cr0, cr1}, Finset.card_pair hne01, Or.inl ⟨τ, fun r => ?_⟩⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨j, hj⟩
          rcases fin2_eq_or 0 j with rfl | rfl
          · left; exact Subtype.ext hj.symm
          · right; exact Subtype.ext hj.symm
  -- Helper: map any `pureFan hm0` cone `τ` into its enclosing `CommonCone`!
  have hcone_of_pure : ∀ τ : (D2.pureFan D2.hm0).ConeIdx,
      ∃ S : D2.CommonCone,
        (∀ j : Fin 2, ¬ D2.IsExtra ((D2.pureFan D2.hm0).coneRays τ j).1 →
          ∃ l : Fin 2, (coneRaysFn S l).1 = (D2.pureFan D2.hm0).coneRays τ j) ∧
        (∀ j : Fin 2, D2.IsExtra ((D2.pureFan D2.hm0).coneRays τ j).1 →
          D2.kerRay ((D2.pureFan D2.hm0).coneRays τ j).1 =
            D2.kerRay (coneRaysFn S 0).1.1 + D2.kerRay (coneRaysFn S 1).1.1) := by
    intro τ
    let r0 := (D2.pureFan D2.hm0).coneRays τ 0
    let r1 := (D2.pureFan D2.hm0).coneRays τ 1
    have hmake_extra : ∀ (k : Fin 2), D2.IsExtra ((D2.pureFan D2.hm0).coneRays τ k).1 →
        ∃ S : D2.CommonCone,
          (∀ j : Fin 2, ¬ D2.IsExtra ((D2.pureFan D2.hm0).coneRays τ j).1 →
            ∃ l : Fin 2, (coneRaysFn S l).1 = (D2.pureFan D2.hm0).coneRays τ j) ∧
          (∀ j : Fin 2, D2.IsExtra ((D2.pureFan D2.hm0).coneRays τ j).1 →
            D2.kerRay ((D2.pureFan D2.hm0).coneRays τ j).1 =
              D2.kerRay (coneRaysFn S 0).1.1 + D2.kerRay (coneRaysFn S 1).1.1) := by
      intro k hkex
      let g := (D2.pureFan D2.hm0).coneRays τ k
      obtain ⟨h1, h2, h12, hReq, hh1M, hh2M, hI1, hI2, hker_g, _, _⟩ := D2.extra_pair_spec hkex
      obtain ⟨c1, hc1⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh1M (by rw [hI1]; simp)
      obtain ⟨c2, hc2⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh2M (by rw [hI2]; simp)
      have hc1_ne : ¬ D2.IsExtra c1.1 := fun hx => by have h := hx.2.1; rw [hc1, hI1] at h; exact Finset.not_nonempty_empty h
      have hc2_ne : ¬ D2.IsExtra c2.1 := fun hx => by have h := hx.2.1; rw [hc2, hI2] at h; exact Finset.not_nonempty_empty h
      let cr1 : D2.CommonRay := ⟨c1, hc1_ne⟩
      let cr2 : D2.CommonRay := ⟨c2, hc2_ne⟩
      have hne12 : cr1 ≠ cr2 := fun heq => h12 (hc1.symm.trans ((congrArg (fun x : D2.CommonRay => x.1.1) heq).trans hc2))
      let S : D2.CommonCone := ⟨{cr1, cr2}, Finset.card_pair hne12, Or.inr ⟨g, hkex, fun r => by
        rw [hReq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · left; exact hc1
          · right; exact hc2
        · rintro (h | h)
          · left; exact Subtype.ext (Subtype.ext (h.trans hc1.symm))
          · right; exact Subtype.ext (Subtype.ext (h.trans hc2.symm))⟩⟩
      have hother_in := (D2.extra_cones_in_pureFan hkex h12 hReq D2.hm0 (D2.not_missed_of_pureRay D2.hm0 g)).2.2.2 τ k rfl
      have hother_notex : ¬ D2.IsExtra ((D2.pureFan D2.hm0).coneRays τ (other2 k)).1 := by
        rcases hother_in with h | h
        · rw [h]; exact fun hx => by have h' := hx.2.1; rw [hI1] at h'; exact Finset.not_nonempty_empty h'
        · rw [h]; exact fun hx => by have h' := hx.2.1; rw [hI2] at h'; exact Finset.not_nonempty_empty h'
      have hSset := (pairOfCardTwo_spec S.2.1).2
      have hS01 := (pairOfCardTwo_spec S.2.1).1
      have hker_S : D2.kerRay (coneRaysFn S 0).1.1 + D2.kerRay (coneRaysFn S 1).1.1 = D2.kerRay h1 + D2.kerRay h2 := by
        have h1' := Finset.sum_pair hS01 (f := fun r : D2.CommonRay => D2.kerRay r.1.1)
        have h2' := Finset.sum_pair hne12 (f := fun r : D2.CommonRay => D2.kerRay r.1.1)
        change D2.kerRay (pairOfCardTwo S.2.1 0).1.1 + D2.kerRay (pairOfCardTwo S.2.1 1).1.1 = _
        rw [← h1', hSset]; change ∑ r ∈ ({cr1, cr2} : Finset D2.CommonRay), D2.kerRay r.1.1 = _
        rw [h2']; dsimp [cr1, cr2]; rw [hc1, hc2]
      refine ⟨S, fun j hjnot => ?_, fun j hjex => ?_⟩
      · rcases fin2_eq_or k j with rfl | rfl
        · exact absurd hkex hjnot
        · have hmemS : (⟨(D2.pureFan D2.hm0).coneRays τ (other2 k), hother_notex⟩ : D2.CommonRay) ∈ S.1 := by
            change _ ∈ ({cr1, cr2} : Finset D2.CommonRay)
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hother_in with h | h
            · left; exact Subtype.ext (Subtype.ext (h.trans hc1.symm))
            · right; exact Subtype.ext (Subtype.ext (h.trans hc2.symm))
          rw [← hSset] at hmemS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmemS
          rcases hmemS with hm0' | hm1'
          · exact ⟨0, (congrArg Subtype.val hm0').symm⟩
          · exact ⟨1, (congrArg Subtype.val hm1').symm⟩
      · rcases fin2_eq_or k j with rfl | rfl
        · rw [hker_S]; exact hker_g
        · exact absurd hjex hother_notex
    by_cases h0ex : D2.IsExtra r0.1
    · exact hmake_extra 0 h0ex
    · by_cases h1ex : D2.IsExtra r1.1
      · exact hmake_extra 1 h1ex
      · let cr0 : D2.CommonRay := ⟨r0, h0ex⟩
        let cr1 : D2.CommonRay := ⟨r1, h1ex⟩
        have hne01 : cr0 ≠ cr1 := fun heq => by
          have := (D2.pureFan D2.hm0).coneRays_injective τ (congrArg Subtype.val heq)
          exact absurd this (by decide)
        let S : D2.CommonCone := ⟨{cr0, cr1}, Finset.card_pair hne01, Or.inl ⟨τ, fun r => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨j, hj⟩
            rcases fin2_eq_or 0 j with rfl | rfl
            · left; exact Subtype.ext hj.symm
            · right; exact Subtype.ext hj.symm⟩⟩
        have hSset := (pairOfCardTwo_spec S.2.1).2
        refine ⟨S, fun j _ => ?_, fun j hjex => ?_⟩
        · rcases fin2_eq_or 0 j with rfl | rfl
          · have hm0' : cr0 ∈ ({pairOfCardTwo S.2.1 0, pairOfCardTwo S.2.1 1} : Finset _) := by rw [hSset]; simp [S]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm0'
            rcases hm0' with h | h
            · exact ⟨0, (congrArg Subtype.val h).symm⟩
            · exact ⟨1, (congrArg Subtype.val h).symm⟩
          · have hm1' : cr1 ∈ ({pairOfCardTwo S.2.1 0, pairOfCardTwo S.2.1 1} : Finset _) := by rw [hSset]; simp [S]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
            rcases hm1' with h | h
            · exact ⟨0, (congrArg Subtype.val h).symm⟩
            · exact ⟨1, (congrArg Subtype.val h).symm⟩
        · rcases fin2_eq_or 0 j with rfl | rfl
          · exact absurd hjex h0ex
          · exact absurd hjex h1ex
  -- Build adjacency via stepping in `pureFan hm0`!
  have hadj_data : ∀ (S : D2.CommonCone) (j : Fin 2),
      ∃ S' : D2.CommonCone,
        (∃ m : Fin 2, coneRaysFn S' m = coneRaysFn S (other2 j)) ∧
        (∀ m : Fin 2, coneRaysFn S' m ≠ coneRaysFn S j) ∧
        (∃ opp : Fin 2, (∀ l : Fin 2, coneRaysFn S l ≠ coneRaysFn S' opp) ∧
          intPairing (D2.kerRay (coneRaysFn S' opp).1.1)
            (fun k => -(unimodInv (Matrix.of (fun a b => D2.kerRay (coneRaysFn S a).1.1 b)) k j)) = 1) := by
    intro S j
    let r_drop := coneRaysFn S j
    let r_keep := coneRaysFn S (other2 j)
    have hdk_ne : r_drop ≠ r_keep := by
      have h01 := (pairOfCardTwo_spec S.2.1).1
      rcases fin2_eq_or 0 j with rfl | rfl
      · exact h01
      · exact h01.symm
    obtain ⟨τ, k_keep, hk_keep, hother⟩ := D2.pureFan_cone_of_commonCone S j
    let k_rel := other2 k_keep
    let e : Fin 2 → ℤ := (D2.pureFan D2.hm0).edgeStep τ k_rel
    -- Prove `e` equals the edge step of `S` releasing `j`!
    have he_eq : (fun k => -(unimodInv (Matrix.of (fun a b => D2.kerRay (coneRaysFn S a).1.1 b)) k j)) = e := by
      apply unimod_edgeStep_unique (hcone_unimod S) j e
      intro l
      change intPairing (D2.kerRay (coneRaysFn S l).1.1) e = if l = j then -1 else 0
      have hpair_keep : intPairing (D2.kerRay r_keep.1.1) e = 0 := by
        rw [← hk_keep]
        have h := (D2.pureFan D2.hm0).intPairing_coneRay_edgeStep τ k_keep k_rel
        have hne : k_keep ≠ k_rel := (other2_ne k_keep).symm
        simpa [e, pureFan, hne] using h
      have hpair_other : intPairing (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ k_rel).1) e = -1 := by
        have h := (D2.pureFan D2.hm0).intPairing_coneRay_edgeStep τ k_rel k_rel
        simpa [e, pureFan] using h
      rcases fin2_eq_or j l with rfl | rfl
      · simp only [ite_true]
        rcases hother with hEq | ⟨_, hSum⟩
        · change intPairing (D2.kerRay r_drop.1.1) e = -1
          rw [← hEq]; exact hpair_other
        · change intPairing (D2.kerRay r_drop.1.1) e = -1
          have hadd := hpair_other
          rw [hSum, intPairing_add_left, hpair_keep, add_zero] at hadd
          exact hadd
      · simp only [ite_eq_right (other2_ne j)]
        exact hpair_keep
    -- Now take `τ' = (pureFan hm0).adj τ k_rel` and find its enclosing `CommonCone S'`!
    let τ' := (D2.pureFan D2.hm0).adj τ k_rel
    obtain ⟨m_keep, hm_keep⟩ := (D2.pureFan D2.hm0).adj_shares τ k_rel k_keep (other2_ne k_keep).symm
    obtain ⟨m_opp, hm_opp_ne, hm_opp_pair⟩ := (D2.pureFan D2.hm0).adj_opp_pairing τ k_rel
    have hm_ne : m_opp ≠ m_keep := fun heq => hm_opp_ne k_keep (heq ▸ hm_keep).symm
    have hkeep_eq : (D2.pureFan D2.hm0).coneRays τ' m_keep = r_keep.1 := hm_keep.trans hk_keep
    have hopp_pair : intPairing (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ' m_opp).1) e = 1 := hm_opp_pair
    obtain ⟨S', hS'_keep, hS'_extra⟩ := hcone_of_pure τ'
    obtain ⟨l_keep, hl_keep⟩ := hS'_keep m_keep (by rw [hkeep_eq]; exact r_keep.2)
    have hl_keep_eq : coneRaysFn S' l_keep = r_keep := Subtype.ext (hl_keep.trans hkeep_eq)
    let opp := other2 l_keep
    have hopp_S'_pair : intPairing (D2.kerRay (coneRaysFn S' opp).1.1) e = 1 := by
      by_cases hex_opp : D2.IsExtra ((D2.pureFan D2.hm0).coneRays τ' m_opp).1
      · have hsum := hS'_extra m_opp hex_opp
        have hsum_ord : D2.kerRay (coneRaysFn S' 0).1.1 + D2.kerRay (coneRaysFn S' 1).1.1
            = D2.kerRay (coneRaysFn S' l_keep).1.1 + D2.kerRay (coneRaysFn S' opp).1.1 := by
          rcases fin2_eq_or 0 l_keep with rfl | rfl
          · rfl
          · change D2.kerRay (coneRaysFn S' 0).1.1 + D2.kerRay (coneRaysFn S' 1).1.1
              = D2.kerRay (coneRaysFn S' 1).1.1 + D2.kerRay (coneRaysFn S' 0).1.1
            exact add_comm _ _
        rw [hsum_ord, hl_keep_eq] at hsum
        rw [hsum, intPairing_add_left] at hopp_pair
        have hpair_keep : intPairing (D2.kerRay r_keep.1.1) e = 0 := by
          rw [← hk_keep]
          have h := (D2.pureFan D2.hm0).intPairing_coneRay_edgeStep τ k_keep k_rel
          have hne : k_keep ≠ k_rel := (other2_ne k_keep).symm
          simpa [e, pureFan, hne] using h
        omega
      · obtain ⟨l_opp, hl_opp⟩ := hS'_keep m_opp hex_opp
        have hl_ne : l_opp ≠ l_keep := fun heq =>
          hm_ne ((D2.pureFan D2.hm0).coneRays_injective τ'
            (hl_opp.symm.trans ((congrArg (fun l => (coneRaysFn S' l).1) heq).trans hl_keep)))
        have hl_opp_eq : l_opp = opp := by
          rcases fin2_eq_or l_keep l_opp with rfl | rfl
          · exact absurd rfl hl_ne
          · rfl
        rw [← hl_opp_eq, hl_opp]; exact hopp_pair
    have hdrop_pair : intPairing (D2.kerRay r_drop.1.1) e = -1 := by
      have hp_keep : intPairing (D2.kerRay r_keep.1.1) e = 0 := by
        rw [← hk_keep]
        have h' := (D2.pureFan D2.hm0).intPairing_coneRay_edgeStep τ k_keep k_rel
        have hne : k_keep ≠ k_rel := (other2_ne k_keep).symm
        simpa [e, pureFan, hne] using h'
      have hp_other : intPairing (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ k_rel).1) e = -1 := by
        have h' := (D2.pureFan D2.hm0).intPairing_coneRay_edgeStep τ k_rel k_rel
        simpa [e, pureFan] using h'
      rcases hother with hEq | ⟨_, hSum⟩
      · rw [← hEq]; exact hp_other
      · rw [hSum, intPairing_add_left, hp_keep, add_zero] at hp_other; exact hp_other
    have hopp_ne_drop : coneRaysFn S' opp ≠ r_drop := fun heq => by
      rw [heq] at hopp_S'_pair; omega
    have hopp_ne_keep : coneRaysFn S' opp ≠ r_keep := fun heq => by
      have h01 := (pairOfCardTwo_spec S'.2.1).1
      rw [← hl_keep_eq] at heq
      rcases fin2_eq_or 0 l_keep with rfl | rfl
      · exact h01 heq.symm
      · exact h01 heq
    refine ⟨S', ⟨l_keep, hl_keep_eq⟩, fun m hm => ?_, ⟨opp, fun l hl => ?_, by rw [he_eq]; exact hopp_S'_pair⟩⟩
    · rcases fin2_eq_or l_keep m with rfl | rfl
      · exact hdk_ne (hm.symm.trans hl_keep_eq)
      · exact hopp_ne_drop hm
    · rcases fin2_eq_or j l with rfl | rfl
      · exact hopp_ne_drop hl.symm
      · exact hopp_ne_keep hl.symm
  letI : Fintype D2.CommonRay :=
    @Subtype.fintype (D2.PureRay D2.m0) _ (Classical.decPred _) (D2.pureFan D2.hm0).rayFintype
  letI : DecidableEq D2.CommonRay := Subtype.instDecidableEq
  letI : Fintype D2.CommonCone :=
    @Subtype.fintype (Finset D2.CommonRay) _ (Classical.decPred _) inferInstance
  letI : DecidableEq D2.CommonCone := Subtype.instDecidableEq
  { RayIdx := D2.CommonRay
    ConeIdx := D2.CommonCone
    coneNonempty := hcone_ne
    ray := fun r => D2.kerRay r.1.1
    coneRays := coneRaysFn
    cone_unimod := hcone_unimod
    complete := fun w => by
      obtain ⟨τ, c, hc0, hw⟩ := (D2.pureFan D2.hm0).complete w
      rw [Fin.sum_univ_two] at hw
      let r0 := (D2.pureFan D2.hm0).coneRays τ 0
      let r1 := (D2.pureFan D2.hm0).coneRays τ 1
      obtain ⟨S, hS_keep, hS_extra⟩ := hcone_of_pure τ
      by_cases h0ex : D2.IsExtra r0.1
      · have h1not : ¬ D2.IsExtra r1.1 := by
          obtain ⟨h1, h2, h12, hReq, _, _, hI1, hI2, _, _, _⟩ := D2.extra_pair_spec h0ex
          have ho := (D2.extra_cones_in_pureFan h0ex h12 hReq D2.hm0 (D2.not_missed_of_pureRay D2.hm0 r0)).2.2.2 τ 0 rfl
          rcases ho with h | h
          · exact fun hx => by have h' := hx.2.1; change (missedPure D2.M D2.P ((D2.pureFan D2.hm0).coneRays τ (other2 0)).1).Nonempty at h'; rw [h, hI1] at h'; exact Finset.not_nonempty_empty h'
          · exact fun hx => by have h' := hx.2.1; change (missedPure D2.M D2.P ((D2.pureFan D2.hm0).coneRays τ (other2 0)).1).Nonempty at h'; rw [h, hI2] at h'; exact Finset.not_nonempty_empty h'
        obtain ⟨l1, hl1⟩ := hS_keep 1 h1not
        have hsum0 := hS_extra 0 h0ex
        refine ⟨S, fun l => if l = l1 then c 0 + c 1 else c 0, fun l => by dsimp only; split_ifs <;> linarith [hc0 0, hc0 1], ?_⟩
        rw [hw, Fin.sum_univ_two]
        change c 0 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1) +
            c 1 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1) = _
        rw [hsum0, toReal_add, ← hl1]
        rcases fin2_eq_or 0 l1 with rfl | rfl
        · simp only [↓reduceIte, Fin.one_eq_zero_iff]
          ext k; simp; ring
        · simp only [show (0 : Fin 2) ≠ other2 0 by decide, ↓reduceIte,
            show (1 : Fin 2) = other2 0 by rfl]
          ext k; simp; ring
      · by_cases h1ex : D2.IsExtra r1.1
        · obtain ⟨l0, hl0⟩ := hS_keep 0 h0ex
          have hsum1 := hS_extra 1 h1ex
          refine ⟨S, fun l => if l = l0 then c 0 + c 1 else c 1, fun l => by dsimp only; split_ifs <;> linarith [hc0 0, hc0 1], ?_⟩
          rw [hw, Fin.sum_univ_two]
          change c 0 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1) +
              c 1 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1) = _
          rw [hsum1, toReal_add, ← hl0]
          rcases fin2_eq_or 0 l0 with rfl | rfl
          · simp only [↓reduceIte, Fin.one_eq_zero_iff]
            ext k; simp; ring
          · simp only [show (0 : Fin 2) ≠ other2 0 by decide, ↓reduceIte,
              show (1 : Fin 2) = other2 0 by rfl]
            ext k; simp; ring
        · obtain ⟨l0, hl0⟩ := hS_keep 0 h0ex
          obtain ⟨l1, hl1⟩ := hS_keep 1 h1ex
          have hl01 : l0 ≠ l1 := fun heq => by
            have := (D2.pureFan D2.hm0).coneRays_injective τ
              (hl0.symm.trans ((congrArg (fun l => (coneRaysFn S l).1) heq).trans hl1))
            exact absurd this (by decide)
          refine ⟨S, fun l => if l = l0 then c 0 else c 1, fun l => by dsimp only; split_ifs <;> [exact hc0 0; exact hc0 1], ?_⟩
          rw [hw, Fin.sum_univ_two]
          rcases fin2_eq_or 0 l0 with rfl | rfl
          · have hl1_eq : l1 = 1 := by rcases fin2_eq_or 0 l1 with rfl | rfl; exact absurd rfl hl01; rfl
            rw [hl1_eq] at hl1
            simp only [↓reduceIte, Fin.one_eq_zero_iff]
            change c 0 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1) +
                c 1 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1) =
              c 0 • toReal (D2.kerRay (coneRaysFn S 0).1.1) + c 1 • toReal (D2.kerRay (coneRaysFn S 1).1.1)
            rw [hl0, hl1]
          · have hl1_eq : l1 = 0 := by rcases fin2_eq_or 0 l1 with rfl | rfl; rfl; exact absurd rfl hl01
            rw [hl1_eq] at hl1
            simp only [show (0 : Fin 2) ≠ other2 0 by decide, ↓reduceIte, show (1 : Fin 2) = other2 0 by rfl]
            change c 0 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1) +
                c 1 • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1) =
              c 1 • toReal (D2.kerRay (coneRaysFn S 0).1.1) + c 0 • toReal (D2.kerRay (coneRaysFn S 1).1.1)
            rw [hl1, show (coneRaysFn S 1).1 = (D2.pureFan D2.hm0).coneRays τ 0 from hl0, add_comm]
    ray_in_cone := fun r => by
      obtain ⟨τ, j, hj⟩ := (D2.pureFan D2.hm0).ray_in_cone r.1
      obtain ⟨S, hS_keep, _⟩ := hcone_of_pure τ
      obtain ⟨l, hl⟩ := hS_keep j (by rw [hj]; exact r.2)
      exact ⟨S, l, Subtype.ext (hl.trans hj)⟩
    adj := fun S j => Classical.choose (hadj_data S j)
    adj_shares := fun S j l hlj => by
      have hl_eq : l = other2 j := by
        rcases fin2_eq_or j l with rfl | rfl
        · exact absurd rfl hlj
        · rfl
      rw [hl_eq]; exact (Classical.choose_spec (hadj_data S j)).1
    adj_not_mem := fun S j m => (Classical.choose_spec (hadj_data S j)).2.1 m
    adj_opp_pairing := fun S j => (Classical.choose_spec (hadj_data S j)).2.2 }

lemma commonFan0_cone_unique (S1 S2 : D2.commonFan0.ConeIdx)
    (h : ({D2.commonFan0.coneRays S1 0, D2.commonFan0.coneRays S1 1} : Finset D2.commonFan0.RayIdx) =
         {D2.commonFan0.coneRays S2 0, D2.commonFan0.coneRays S2 1}) : S1 = S2 := by
  apply Subtype.ext
  rw [← (pairOfCardTwo_spec S1.2.1).2, ← (pairOfCardTwo_spec S2.2.1).2]
  exact h

lemma commonFan0_noRayInCone2D : NoRayInCone2D D2.commonFan0 := by
  intro S r hr a b ha hb hcomb
  rcases S.2.2 with ⟨τ, hτ⟩ | ⟨g, hg_ex, hg_set⟩
  · -- Uncut cone of `pureFan hm0`:
    have hSset := (pairOfCardTwo_spec S.2.1).2
    have hm0' : D2.commonFan0.coneRays S 0 ∈ S.1 := by rw [← hSset]; simp [commonFan0]
    have hm1' : D2.commonFan0.coneRays S 1 ∈ S.1 := by rw [← hSset]; simp [commonFan0]
    obtain ⟨j0, hj0⟩ := (hτ _).mp hm0'
    obtain ⟨j1, hj1⟩ := (hτ _).mp hm1'
    have hj01 : j0 ≠ j1 := fun heq =>
      (pairOfCardTwo_spec S.2.1).1 (Subtype.ext (hj0.symm.trans ((congrArg _ heq).trans hj1)))
    have hr_not : ∀ j : Fin 2, (D2.pureFan D2.hm0).coneRays τ j ≠ r.1 := by
      intro j hj
      have hrS : r ∈ S.1 := (hτ r).mpr ⟨j, hj⟩
      rw [← hSset] at hrS
      rcases Finset.mem_insert.mp hrS with h | h
      · exact hr 0 h.symm
      · exact hr 1 (Finset.mem_singleton.mp h).symm
    rcases fin2_eq_or 0 j0 with rfl | rfl
    · have hj1_eq : j1 = 1 := by rcases fin2_eq_or 0 j1 with rfl | rfl; exact absurd rfl hj01; rfl
      rw [hj1_eq] at hj1
      exact D2.pureFan_noRayInCone2D D2.hm0 τ r.1 hr_not a b ha hb
        (by change toReal (D2.kerRay r.1.1) = a • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1) +
            b • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1); rw [hj0, hj1]; exact hcomb)
    · have hj1_eq : j1 = 0 := by rcases fin2_eq_or 0 j1 with rfl | rfl; rfl; exact absurd rfl hj01
      rw [hj1_eq] at hj1
      exact D2.pureFan_noRayInCone2D D2.hm0 τ r.1 hr_not b a hb ha
        (by change toReal (D2.kerRay r.1.1) = b • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 0).1) +
            a • toReal (D2.kerRay ((D2.pureFan D2.hm0).coneRays τ 1).1)
            rw [hj1, show (D2.pureFan D2.hm0).coneRays τ 1 = (D2.commonFan0.coneRays S 0).1 from hj0, add_comm]
            exact hcomb)
  · -- Merged cone `identR g`: use `pureFan i` for any `i ∈ missedPure M P g`!
    obtain ⟨h1, h2, h12, hReq, _, _, _, _, _, _, hcones⟩ := D2.extra_pair_spec hg_ex
    obtain ⟨i, hiI⟩ := hg_ex.2.1
    have hiM : i ∈ D2.M := Finset.filter_subset _ _ hiI
    obtain ⟨σi, hσi⟩ := hcones i hiI
    obtain ⟨ri, hri⟩ := D2.common_meets_every_pure r.1.2.1 r.2 hiM
    have hSset := (pairOfCardTwo_spec S.2.1).2
    have h0R : (D2.commonFan0.coneRays S 0).1.1 ∈ ({h1, h2} : Finset F.RayIdx) := by
      rw [← hReq]; exact (hg_set _).mp (by rw [← hSset]; simp [commonFan0])
    have h1R : (D2.commonFan0.coneRays S 1).1.1 ∈ ({h1, h2} : Finset F.RayIdx) := by
      rw [← hReq]; exact (hg_set _).mp (by rw [← hSset]; simp [commonFan0])
    have h01_ne : (D2.commonFan0.coneRays S 0).1.1 ≠ (D2.commonFan0.coneRays S 1).1.1 :=
      fun heq => (pairOfCardTwo_spec S.2.1).1 (Subtype.ext (Subtype.ext heq))
    have hset_eq : ({(D2.commonFan0.coneRays S 0).1.1, (D2.commonFan0.coneRays S 1).1.1} : Finset F.RayIdx)
        = {((D2.pureFan hiM).coneRays σi 0).1, ((D2.pureFan hiM).coneRays σi 1).1} := by
      rw [hσi]
      have hsub : ({(D2.commonFan0.coneRays S 0).1.1, (D2.commonFan0.coneRays S 1).1.1} : Finset F.RayIdx) ⊆ {h1, h2} := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h01_ne, Finset.card_pair h12])
    have hord : ((D2.commonFan0.coneRays S 0).1.1 = ((D2.pureFan hiM).coneRays σi 0).1 ∧
                 (D2.commonFan0.coneRays S 1).1.1 = ((D2.pureFan hiM).coneRays σi 1).1) ∨
                ((D2.commonFan0.coneRays S 0).1.1 = ((D2.pureFan hiM).coneRays σi 1).1 ∧
                 (D2.commonFan0.coneRays S 1).1.1 = ((D2.pureFan hiM).coneRays σi 0).1) := by
      have hm0' : (D2.commonFan0.coneRays S 0).1.1 ∈ ({((D2.pureFan hiM).coneRays σi 0).1, ((D2.pureFan hiM).coneRays σi 1).1} : Finset F.RayIdx) := by
        rw [← hset_eq]; simp
      have hm1' : (D2.commonFan0.coneRays S 1).1.1 ∈ ({((D2.pureFan hiM).coneRays σi 0).1, ((D2.pureFan hiM).coneRays σi 1).1} : Finset F.RayIdx) := by
        rw [← hset_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0' hm1'
      rcases hm0' with e0 | e0 <;> rcases hm1' with e1 | e1
      · exact absurd (e0.trans e1.symm) h01_ne
      · exact Or.inl ⟨e0, e1⟩
      · exact Or.inr ⟨e0, e1⟩
      · exact absurd (e0.trans e1.symm) h01_ne
    have hri_not : ∀ j : Fin 2, (D2.pureFan hiM).coneRays σi j ≠ ri := by
      intro j hj
      have hker_eq : D2.kerRay ((D2.pureFan hiM).coneRays σi j).1 = D2.kerRay r.1.1 := by rw [hj]; exact hri
      rcases hord with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rcases fin2_eq_or 0 j with rfl | rfl
      · exact hr 0 (D2.commonRay_injective (by change D2.kerRay (D2.commonFan0.coneRays S 0).1.1 = D2.kerRay r.1.1; rw [e0]; exact hker_eq))
      · exact hr 1 (D2.commonRay_injective (by change D2.kerRay (D2.commonFan0.coneRays S 1).1.1 = D2.kerRay r.1.1; rw [e1]; exact hker_eq))
      · exact hr 1 (D2.commonRay_injective (by change D2.kerRay (D2.commonFan0.coneRays S 1).1.1 = D2.kerRay r.1.1; rw [e1]; exact hker_eq))
      · exact hr 0 (D2.commonRay_injective (by change D2.kerRay (D2.commonFan0.coneRays S 0).1.1 = D2.kerRay r.1.1; rw [e0]; exact hker_eq))
    rcases hord with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact D2.pureFan_noRayInCone2D hiM σi ri hri_not a b ha hb
        (by change toReal (D2.kerRay ri.1) = a • toReal (D2.kerRay ((D2.pureFan hiM).coneRays σi 0).1) +
            b • toReal (D2.kerRay ((D2.pureFan hiM).coneRays σi 1).1); rw [hri, ← e0, ← e1]; exact hcomb)
    · exact D2.pureFan_noRayInCone2D hiM σi ri hri_not b a hb ha
        (by change toReal (D2.kerRay ri.1) = b • toReal (D2.kerRay ((D2.pureFan hiM).coneRays σi 0).1) +
            a • toReal (D2.kerRay ((D2.pureFan hiM).coneRays σi 1).1); rw [hri, ← e0, ← e1, add_comm]; exact hcomb)

/-- Every extra ray `g` (whether meeting `m0` or missing `m0`) corresponds to a unique cone
    `σ : D2.commonFan0.ConeIdx` with `kerRay g = ray (coneRays σ 0) + ray (coneRays σ 1)`
    and boundary rays equal to `identR g`. -/
lemma extra_exists_commonCone {g : F.RayIdx} (hex : D2.IsExtra g) :
    ∃ σ : D2.commonFan0.ConeIdx,
      ({(D2.commonFan0.coneRays σ 0).1.1, (D2.commonFan0.coneRays σ 1).1.1} : Finset F.RayIdx) = D2.identR g ∧
      D2.kerRay g = D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
                    D2.commonFan0.ray (D2.commonFan0.coneRays σ 1) := by
  obtain ⟨h1, h2, h12, hReq, hh1M, hh2M, hI1, hI2, hker_g, _, hcones⟩ := D2.extra_pair_spec hex
  obtain ⟨c1, hc1⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh1M (by rw [hI1]; simp)
  obtain ⟨c2, hc2⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hh2M (by rw [hI2]; simp)
  have hc1_ne : ¬ D2.IsExtra c1.1 := fun hx => by have h := hx.2.1; rw [hc1, hI1] at h; exact Finset.not_nonempty_empty h
  have hc2_ne : ¬ D2.IsExtra c2.1 := fun hx => by have h := hx.2.1; rw [hc2, hI2] at h; exact Finset.not_nonempty_empty h
  let cr1 : D2.CommonRay := ⟨c1, hc1_ne⟩
  let cr2 : D2.CommonRay := ⟨c2, hc2_ne⟩
  have hne12 : cr1 ≠ cr2 := fun heq => h12 (hc1.symm.trans ((congrArg (fun x : D2.CommonRay => x.1.1) heq).trans hc2))
  have hIs : D2.IsCommonCone {cr1, cr2} := by
    refine ⟨Finset.card_pair hne12, ?_⟩
    by_cases hm0I : D2.m0 ∈ missedPure D2.M D2.P g
    · left
      obtain ⟨τ, hτ⟩ := hcones D2.m0 hm0I
      refine ⟨τ, fun r => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · have hm : h1 ∈ ({((D2.pureFan D2.hm0).coneRays τ 0).1, ((D2.pureFan D2.hm0).coneRays τ 1).1} : Finset F.RayIdx) := by
            rw [hτ]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact ⟨0, Subtype.ext (h.symm.trans hc1.symm)⟩
          · exact ⟨1, Subtype.ext (h.symm.trans hc1.symm)⟩
        · have hm : h2 ∈ ({((D2.pureFan D2.hm0).coneRays τ 0).1, ((D2.pureFan D2.hm0).coneRays τ 1).1} : Finset F.RayIdx) := by
            rw [hτ]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact ⟨0, Subtype.ext (h.symm.trans hc2.symm)⟩
          · exact ⟨1, Subtype.ext (h.symm.trans hc2.symm)⟩
      · rintro ⟨j, hj⟩
        have hm : r.1.1 ∈ ({h1, h2} : Finset F.RayIdx) := by
          rw [← hτ]
          rcases fin2_eq_or 0 j with rfl | rfl
          · simp [hj]
          · change (D2.pureFan D2.hm0).coneRays τ 1 = r.1 at hj; simp [hj]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · left; exact Subtype.ext (Subtype.ext (h.trans hc1.symm))
        · right; exact Subtype.ext (Subtype.ext (h.trans hc2.symm))
    · right
      obtain ⟨rg, hrg⟩ := D2.mem_pureRay_of_not_missed D2.hm0 hex.1 hm0I
      refine ⟨rg, hrg ▸ hex, fun r => ?_⟩
      rw [hrg, hReq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl); exact Or.inl hc1; exact Or.inr hc2
      · rintro (h | h)
        · left; exact Subtype.ext (Subtype.ext (h.trans hc1.symm))
        · right; exact Subtype.ext (Subtype.ext (h.trans hc2.symm))
  let σ : D2.commonFan0.ConeIdx := ⟨{cr1, cr2}, hIs⟩
  have hSset := (pairOfCardTwo_spec σ.2.1).2
  have hS01 := (pairOfCardTwo_spec σ.2.1).1
  have hset_val : ({(D2.commonFan0.coneRays σ 0).1.1, (D2.commonFan0.coneRays σ 1).1.1} : Finset F.RayIdx) = D2.identR g := by
    rw [hReq]
    have h1' : (Finset.image (fun r : D2.CommonRay => r.1.1) {pairOfCardTwo σ.2.1 0, pairOfCardTwo σ.2.1 1})
        = Finset.image (fun r : D2.CommonRay => r.1.1) {cr1, cr2} := congrArg _ hSset
    simpa [commonFan0, cr1, cr2, hc1, hc2] using h1'
  have hker_sum : D2.kerRay g = D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
      D2.commonFan0.ray (D2.commonFan0.coneRays σ 1) := by
    have h1' := Finset.sum_pair hS01 (f := fun r : D2.CommonRay => D2.kerRay r.1.1)
    have h2' := Finset.sum_pair hne12 (f := fun r : D2.CommonRay => D2.kerRay r.1.1)
    rw [hker_g]
    change D2.kerRay h1 + D2.kerRay h2 = D2.kerRay (pairOfCardTwo σ.2.1 0).1.1 + D2.kerRay (pairOfCardTwo σ.2.1 1).1.1
    rw [← h1', hSset]; change D2.kerRay h1 + D2.kerRay h2 = ∑ r ∈ ({cr1, cr2} : Finset D2.CommonRay), D2.kerRay r.1.1
    rw [h2']; dsimp [cr1, cr2]; rw [hc1, hc2]
  exact ⟨σ, hset_val, hker_sum⟩

/-! #### Section 5D: Integral fibers `P_a`, `Q_b` as `OptionalInsertPolygon D2.commonFan0` -/

/-- The canonical threshold `B_L(g) = ∑_{i ∈ I} L.h i + ∑_{h ∈ R} L.h h - L.h g`. -/
def fiberBL (L : SmoothPolytopeD F) (g : F.RayIdx) : ℤ :=
  ∑ i ∈ missedPure D2.M D2.P g, L.h i + ∑ h ∈ D2.identR g, L.h h - L.h g

/-- The fiber minimum slack gap `max 0 (a_I - B_L(g))` when `I ≠ ∅`, and `0` when `I = ∅`. -/
def fiberGap (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (g : F.RayIdx) : ℤ :=
  if (missedPure D2.M D2.P g).Nonempty then
    max 0 ((∑ i ∈ missedPure D2.M D2.P g, a i) - D2.fiberBL L g)
  else 0

lemma fiberGap_nonneg (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (g : F.RayIdx) :
    0 ≤ D2.fiberGap L a g := by
  dsimp only [fiberGap]
  split_ifs
  · exact le_max_left _ _
  · exact le_refl 0

/-- Facet identity evaluated at `lift2 L a 0`: relates `baseH2` of `g` and `identR g`. -/
lemma baseH2_facet_id (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m)
    {g : F.RayIdx} (hg : g ∉ D2.M) (hIne : (missedPure D2.M D2.P g).Nonempty) :
    D2.baseH2 L a g + D2.fiberBL L g - ∑ i ∈ missedPure D2.M D2.P g, a i =
      ∑ h ∈ D2.identR g, D2.baseH2 L a h := by
  have hid := (D2.identR_spec hg hIne).2.2.2.2.2.1 L (D2.lift2 L a 0)
  have hbase0 : ∀ r : F.RayIdx, D L r (D2.lift2 L a 0) = D2.baseH2 L a r := fun r => by
    rw [D2.D_lift2 L a 0 r]; simp [intPairing]
  have hmass0 : ∀ i ∈ missedPure D2.M D2.P g, D L i (D2.lift2 L a 0) = a i := fun i hi => by
    have h := D2.DR_lift2R_mass L a hasum 0 (Finset.filter_subset _ _ hi)
    have hlift : toReal (D2.lift2 L a 0) = D2.lift2R L (fun r => (a r : ℝ)) 0 := by
      rw [D2.toReal_lift2, toReal_zero]
    rw [← hlift, DR_toReal] at h
    exact_mod_cast h
  rw [hbase0 g] at hid
  rw [Finset.sum_congr rfl fun i hi => hmass0 i hi,
      Finset.sum_congr rfl fun h _ => hbase0 h] at hid
  exact hid

/-- Convex combination compatibility of `proj2R`. -/
lemma proj2R_sum_convex {ι : Type*} (s : Finset ι) (L : SmoothPolytopeD F)
    (w : ι → ℝ) (hw1 : ∑ t ∈ s, w t = 1) (pts : ι → Fin 4 → ℝ) :
    D2.proj2R L (∑ t ∈ s, w t • pts t) = ∑ t ∈ s, w t • D2.proj2R L (pts t) := by
  ext k
  simp only [proj2R, DR_sum_convex s L _ w hw1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma pairing_proj2R_sum_convex {ι : Type*} (s : Finset ι) (L : SmoothPolytopeD F)
    (v : Fin 2 → ℝ) (w : ι → ℝ) (hw1 : ∑ t ∈ s, w t = 1) (pts : ι → Fin 4 → ℝ) :
    pairing v (D2.proj2R L (∑ t ∈ s, w t • pts t)) =
      ∑ t ∈ s, w t * pairing v (D2.proj2R L (pts t)) := by
  rw [D2.proj2R_sum_convex s L w hw1 pts, pairing_sum_right]
  refine Finset.sum_congr rfl fun t _ => pairing_smul_right _ _ _

/-- Two distinct vertices on the same pure `m`-fiber and same facet `r` of `pureFan m`. -/
lemma pureEdgePts (L : SmoothPolytopeD F) {m : F.RayIdx} (hm : m ∈ D2.M)
    (r : (D2.pureFan hm).RayIdx) :
    ∃ X Y : Fin 4 → ℝ,
      X ∈ L.toSet ∧ Y ∈ L.toSet ∧
      (∀ k ∈ D2.M, DR L k X = if k = m then ((∑ t ∈ D2.M, L.h t : ℤ) : ℝ) else 0) ∧
      (∀ k ∈ D2.M, DR L k Y = if k = m then ((∑ t ∈ D2.M, L.h t : ℤ) : ℝ) else 0) ∧
      DR L r.1 X = 0 ∧ DR L r.1 Y = 0 ∧
      D2.proj2R L X ≠ D2.proj2R L Y := by
  obtain ⟨σ, k, hk⟩ := (D2.pureFan hm).ray_in_cone r
  let σ' : (D2.pureFan hm).ConeIdx := (D2.pureFan hm).adj σ (other2 k)
  obtain ⟨l, hl⟩ := (D2.pureFan hm).adj_shares σ (other2 k) k (other2_ne k).symm
  let X : Fin 4 → ℝ := toReal (L.vertex σ.1)
  let Y : Fin 4 → ℝ := toReal (L.vertex σ'.1)
  have hmass_fn : ∀ (τ : D2.PureCone m) (t : F.RayIdx), t ∈ D2.M →
      DR L t (toReal (L.vertex τ.1)) = if t = m then ((∑ q ∈ D2.M, L.h q : ℤ) : ℝ) else 0 := by
    intro τ t ht
    rw [DR_toReal]
    have htr := D_pure_transfer D2.hsum L hm τ.2
    split_ifs with htm
    · subst htm; exact_mod_cast htr.1
    · rw [htr.2 t ht htm]; simp
  have hrX : DR L r.1 X = 0 := by
    dsimp [X]; rw [DR_toReal]
    have heq : F.coneRays σ.1 (D2.kerSlot hm σ k) = r.1 := congrArg Subtype.val hk
    rw [← heq, D_tight]; simp
  have hrY : DR L r.1 Y = 0 := by
    dsimp [Y]; rw [DR_toReal]
    have heq : F.coneRays σ'.1 (D2.kerSlot hm σ' l) = r.1 := congrArg Subtype.val (hl.trans hk)
    rw [← heq, D_tight]; simp
  have hXY_ne : D2.proj2R L X ≠ D2.proj2R L Y := by
    intro heq
    let aR : F.RayIdx → ℝ := fun t => if t = m then ((∑ q ∈ D2.M, L.h q : ℤ) : ℝ) else 0
    have hX_eq := D2.lift2R_proj2R L aR X (hmass_fn σ)
    have hY_eq := D2.lift2R_proj2R L aR Y (hmass_fn σ')
    have hXY : X = Y := by rw [← hX_eq, ← hY_eq, heq]
    have hv_eq : L.vertex σ.1 = L.vertex σ'.1 := toReal_injective hXY
    have hlen : 1 ≤ L.edgeLength σ.1 (D2.kerSlot hm σ (other2 k)) :=
      L.edgeLength_pos σ.1 (D2.kerSlot hm σ (other2 k))
    have h0 : D L (F.coneRays σ.1 (D2.kerSlot hm σ (other2 k))) (L.vertex σ'.1) = 0 := by
      rw [← hv_eq]; exact D_tight L σ.1 _
    change D L (F.coneRays σ.1 (D2.kerSlot hm σ (other2 k))) (L.vertex σ'.1) ≥ 1 at hlen
    omega
  exact ⟨X, Y, inP_iff.mp (InP.vert L σ.1), inP_iff.mp (InP.vert L σ'.1),
    hmass_fn σ, hmass_fn σ', hrX, hrY, hXY_ne⟩

/-- Two distinct vertices on the same crossing fiber (`m = i ↦ BL`, `m = j ↦ C - BL`)
    and tight on both `g` and `h` for any Type-2 pair `identR g = {h}`. -/
lemma crossingEdgePts (L : SmoothPolytopeD F) {g h : F.RayIdx} (hg : g ∉ D2.M)
    (hIne : (missedPure D2.M D2.P g).Nonempty) (hReq : D2.identR g = {h})
    {i j : F.RayIdx} (hi : i ∈ missedPure D2.M D2.P g)
    (hj : j ∈ D2.M \ missedPure D2.M D2.P g) :
    let BL := D2.fiberBL L g
    let C := ∑ m ∈ D2.M, L.h m
    ∃ X Y : Fin 4 → ℝ,
      X ∈ L.toSet ∧ Y ∈ L.toSet ∧
      (∀ m ∈ D2.M, DR L m X = if m = i then (BL : ℝ) else if m = j then ((C - BL : ℤ) : ℝ) else 0) ∧
      (∀ m ∈ D2.M, DR L m Y = if m = i then (BL : ℝ) else if m = j then ((C - BL : ℤ) : ℝ) else 0) ∧
      DR L g X = 0 ∧ DR L g Y = 0 ∧
      DR L h X = 0 ∧ DR L h Y = 0 ∧
      D2.proj2R L X ≠ D2.proj2R L Y := by
  classical
  intro BL C
  have hiM : i ∈ D2.M := Finset.filter_subset _ _ hi
  have hjM : j ∈ D2.M := (Finset.mem_sdiff.mp hj).1
  have hij : i ≠ j := fun heq => (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)
  have hcard1 : ((D2.M.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hjM⟩),
        Finset.card_erase_of_mem hiM, D2.hcard3]
  obtain ⟨k0, hk0_eq⟩ := Finset.card_eq_one.mp hcard1
  have hk0_mem : k0 ∈ (D2.M.erase i).erase j := hk0_eq ▸ Finset.mem_singleton_self k0
  have hk0_j : k0 ≠ j := (Finset.mem_erase.mp hk0_mem).1
  have hk0_i : k0 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk0_mem).2).1
  have hk0M : k0 ∈ D2.M := (Finset.mem_erase.mp (Finset.mem_erase.mp hk0_mem).2).2
  have hM_eq : D2.M = {i, j, k0} := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hm
      by_cases hmi : m = i
      · exact Or.inl hmi
      · by_cases hmj : m = j
        · exact Or.inr (Or.inl hmj)
        · right; right
          have : m ∈ (D2.M.erase i).erase j :=
            Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hmi, hm⟩⟩
          rw [hk0_eq, Finset.mem_singleton] at this
          exact this
    · rintro (rfl | rfl | rfl) <;> assumption
  obtain ⟨σ, hσg, hσi, hσj, _⟩ := exists_crossing_on_facet D2.hsum D2.hpure hg hi hj
  have hsp := D2.identR_spec hg hIne
  have hhR : h ∈ D2.identR g := hReq ▸ Finset.mem_singleton_self h
  have hhM : h ∉ D2.M := Finset.disjoint_left.mp hsp.1 hhR
  have hgh : g ≠ h := fun heq => hsp.2.1 (heq ▸ hhR)
  have hσ_crossP := hsp.2.2.2.2.2.2.2.2.1 D2.P σ i j hi hj hσg hσi hσj
  have hσ_crossL := hsp.2.2.2.2.2.2.2.2.1 L σ i j hi hj hσg hσi hσj
  have hσhP : D D2.P h (D2.P.vertex σ) = 0 := hσ_crossP.1 h hhR
  have hσk0P : D D2.P k0 (D2.P.vertex σ) = 0 := by
    have htot := D2.hsum (D2.P.vertex σ)
    rw [hM_eq, Finset.sum_insert (by simp [hij, hk0_i.symm]),
        Finset.sum_insert (by simp [hk0_j.symm]), Finset.sum_singleton, hσi, hσj] at htot
    omega
  obtain ⟨lg, hlg⟩ := exists_coneRay_of_D_eq_zero hσg
  obtain ⟨lh, hlh⟩ := exists_coneRay_of_D_eq_zero hσhP
  obtain ⟨lk, hlk⟩ := exists_coneRay_of_D_eq_zero hσk0P
  have hlgh : lg ≠ lh := fun heq => hgh (by rw [← hlg, heq, hlh])
  have hlgk : lg ≠ lk := fun heq => hg (by rw [← hlg, heq, hlk]; exact hk0M)
  have hlhk : lh ≠ lk := fun heq => hhM (by rw [← hlh, heq, hlk]; exact hk0M)
  have hfree_card : (Finset.univ \ ({lg, lh, lk} : Finset (Fin 4))).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp [hlgh, hlgk]),
        Finset.card_insert_of_notMem (by simp [hlhk]), Finset.card_singleton]
  obtain ⟨l_free, hl_free_eq⟩ := Finset.card_eq_one.mp hfree_card
  have hl_free_mem : l_free ∈ Finset.univ \ ({lg, lh, lk} : Finset (Fin 4)) :=
    hl_free_eq ▸ Finset.mem_singleton_self l_free
  have hnot_in3 := (Finset.mem_sdiff.mp hl_free_mem).2
  have hfg : lg ≠ l_free := fun heq => hnot_in3 (by simp [heq])
  have hfh : lh ≠ l_free := fun heq => hnot_in3 (by simp [heq])
  have hfk : lk ≠ l_free := fun heq => hnot_in3 (by simp [heq])
  let σ' := F.adj σ l_free
  obtain ⟨lg', hlg'⟩ := F.adj_shares σ l_free lg hfg
  obtain ⟨lh', hlh'⟩ := F.adj_shares σ l_free lh hfh
  obtain ⟨lk', hlk'⟩ := F.adj_shares σ l_free lk hfk
  have hσ'_g : D L g (L.vertex σ') = 0 := by rw [← hlg, ← hlg']; exact D_tight L σ' lg'
  have hσ'_h : D L h (L.vertex σ') = 0 := by rw [← hlh, ← hlh']; exact D_tight L σ' lh'
  have hσ'_k0 : D L k0 (L.vertex σ') = 0 := by rw [← hlk, ← hlk']; exact D_tight L σ' lk'
  have hσ_gL : D L g (L.vertex σ) = 0 := tight_transfer hσg L
  have hσ_hL : D L h (L.vertex σ) = 0 := hσ_crossL.1 h hhR
  have hσ_k0L : D L k0 (L.vertex σ) = 0 := tight_transfer hσk0P L
  -- Deduce `D L i (L.vertex σ') = BL` and `D L j (L.vertex σ') = C - BL` from the facet identity!
  have hσ'_i : D L i (L.vertex σ') = BL := by
    have hid := hsp.2.2.2.2.2.1 L (L.vertex σ')
    simp only [hReq, Finset.sum_singleton, hσ'_g, hσ'_h] at hid
    have hsumI : ∑ r ∈ missedPure D2.M D2.P g, D L r (L.vertex σ') = D L i (L.vertex σ') := by
      rw [Finset.sum_eq_single i]
      · intro r hr hri
        have hrM : r ∈ D2.M := Finset.filter_subset _ _ hr
        rw [hM_eq] at hrM
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrM
        rcases hrM with rfl | rfl | rfl
        · exact absurd rfl hri
        · exact absurd hr (Finset.mem_sdiff.mp hj).2
        · exact hσ'_k0
      · intro hni; exact absurd hi hni
    rw [hsumI] at hid
    have hBL_eq : ∑ r ∈ missedPure D2.M D2.P g, L.h r + L.h h - L.h g = BL := by
      dsimp only [BL, fiberBL]; rw [hReq, Finset.sum_singleton]
    rw [hBL_eq] at hid
    omega
  have hσ'_j : D L j (L.vertex σ') = C - BL := by
    have htot := sum_D_eq_const D2.hsum L (L.vertex σ')
    change ∑ r ∈ D2.M, D L r (L.vertex σ') = C at htot
    rw [hM_eq, Finset.sum_insert (by simp [hij, hk0_i.symm]),
        Finset.sum_insert (by simp [hk0_j.symm]), Finset.sum_singleton, hσ'_i, hσ'_k0] at htot
    omega
  have hmassX : ∀ m ∈ D2.M, DR L m (toReal (L.vertex σ)) =
      if m = i then (BL : ℝ) else if m = j then ((C - BL : ℤ) : ℝ) else 0 := by
    intro m hm
    rw [DR_toReal]
    rw [hM_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [↓reduceIte]; exact_mod_cast hσ_crossL.2.1
    · simp only [hij.symm, ↓reduceIte]; exact_mod_cast hσ_crossL.2.2
    · simp only [hk0_i, hk0_j, ↓reduceIte, hσ_k0L, Int.cast_zero]
  have hmassY : ∀ m ∈ D2.M, DR L m (toReal (L.vertex σ')) =
      if m = i then (BL : ℝ) else if m = j then ((C - BL : ℤ) : ℝ) else 0 := by
    intro m hm
    rw [DR_toReal]
    rw [hM_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [↓reduceIte]; exact_mod_cast hσ'_i
    · simp only [hij.symm, ↓reduceIte]; exact_mod_cast hσ'_j
    · simp only [hk0_i, hk0_j, ↓reduceIte, hσ'_k0, Int.cast_zero]
  let X : Fin 4 → ℝ := toReal (L.vertex σ)
  let Y : Fin 4 → ℝ := toReal (L.vertex σ')
  have hXY_ne : D2.proj2R L X ≠ D2.proj2R L Y := by
    intro heq
    let aR : F.RayIdx → ℝ := fun m => if m = i then (BL : ℝ) else if m = j then ((C - BL : ℤ) : ℝ) else 0
    have hX_eq := D2.lift2R_proj2R L aR X hmassX
    have hY_eq := D2.lift2R_proj2R L aR Y hmassY
    have hXY : X = Y := by rw [← hX_eq, ← hY_eq, heq]
    have hv_eq : L.vertex σ = L.vertex σ' := toReal_injective hXY
    have hlen : 1 ≤ L.edgeLength σ l_free := L.edgeLength_pos σ l_free
    have h0 : D L (F.coneRays σ l_free) (L.vertex σ') = 0 := by rw [← hv_eq]; exact D_tight L σ l_free
    change 1 ≤ D L (F.coneRays σ l_free) (L.vertex σ') at hlen
    omega
  exact ⟨X, Y, inP_iff.mp (InP.vert L σ), inP_iff.mp (InP.vert L σ'),
    hmassX, hmassY,
    by dsimp [X]; rw [DR_toReal, hσ_gL]; simp,
    by dsimp [Y]; rw [DR_toReal, hσ'_g]; simp,
    by dsimp [X]; rw [DR_toReal, hσ_hL]; simp,
    by dsimp [Y]; rw [DR_toReal, hσ'_h]; simp,
    hXY_ne⟩

/-- Predicate associating an extra ray `g` with its unique enclosing cone `σ` of `commonFan0`. -/
def HasExtraAt (σ : D2.commonFan0.ConeIdx) (g : F.RayIdx) : Prop :=
  D2.IsExtra g ∧
  ({(D2.commonFan0.coneRays σ 0).1.1, (D2.commonFan0.coneRays σ 1).1.1} : Finset F.RayIdx) = D2.identR g ∧
  D2.kerRay g = D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
                D2.commonFan0.ray (D2.commonFan0.coneRays σ 1)

lemma hasExtraAt_unique_ray {σ : D2.commonFan0.ConeIdx} {g1 g2 : F.RayIdx}
    (h1 : D2.HasExtraAt σ g1) (h2 : D2.HasExtraAt σ g2) : g1 = g2 :=
  D2.extra_kerRay_unique h2.1 h1.1.1 (h1.2.2.trans h2.2.2.symm)

/-- Active-cut indicator of the integral fiber `L_a` on `commonFan0`:
    a cone `σ` is cut iff it carries an extra ray `g` with `a_{I(g)} < B_L(g)`. -/
def fiberCut (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (σ : D2.commonFan0.ConeIdx) : Bool :=
  @decide (∃ g : F.RayIdx, D2.HasExtraAt σ g ∧ ∑ i ∈ missedPure D2.M D2.P g, a i < D2.fiberBL L g)
    (Classical.propDecidable _)

lemma fiberCut_eq_true_iff (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) (σ : D2.commonFan0.ConeIdx) :
    D2.fiberCut L a σ = true ↔
      ∃ g : F.RayIdx, D2.HasExtraAt σ g ∧ ∑ i ∈ missedPure D2.M D2.P g, a i < D2.fiberBL L g := by
  simp [fiberCut]

/-- Support function of the integral fiber `L_a` on `subdivideFan commonFan0 (fiberCut L a)`. -/
def fiberH (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ) :
    (subdivideFan D2.commonFan0 (D2.fiberCut L a)).RayIdx → ℤ
  | Sum.inl r => D2.baseH2 L a r.1.1 - D2.fiberGap L a r.1.1
  | Sum.inr ⟨σ, hσ⟩ =>
      let g := Classical.choose ((D2.fiberCut_eq_true_iff L a σ).mp hσ)
      D2.baseH2 L a g

lemma fiberH_inr_eq (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (σ : D2.commonFan0.ConeIdx) (hσ : D2.fiberCut L a σ = true)
    {g : F.RayIdx} (hg : D2.HasExtraAt σ g) :
    D2.fiberH L a (Sum.inr ⟨σ, hσ⟩) = D2.baseH2 L a g := by
  simp only [fiberH]
  have hspec := (Classical.choose_spec ((D2.fiberCut_eq_true_iff L a σ).mp hσ)).1
  rw [D2.hasExtraAt_unique_ray hspec hg]

/-- **Fact A**: `u ∈ ℝ²` lifts into `L_a` iff it satisfies the `subdivideFan commonFan0 (fiberCut L a)`
    inequalities with support function `fiberH L a`. -/
lemma mem_fiberPoly_iff (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (ha0 : ∀ m ∈ D2.M, 0 ≤ a m) (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m)
    (u : Fin 2 → ℝ) :
    D2.lift2R L (fun m => (a m : ℝ)) u ∈ L.toSet ↔
      ∀ r : (subdivideFan D2.commonFan0 (D2.fiberCut L a)).RayIdx,
        pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray r)) u ≤ (D2.fiberH L a r : ℝ) := by
  let x := D2.lift2R L (fun m => (a m : ℝ)) u
  have hDR_le : ∀ g : F.RayIdx,
      0 ≤ DR L g x ↔ pairing (toReal (D2.kerRay g)) u ≤ (D2.baseH2 L a g : ℝ) := fun g => by
    rw [D2.DR_lift2R]; constructor <;> intro h <;> linarith
  constructor
  · intro hx r
    have hxDR : ∀ g : F.RayIdx, 0 ≤ DR L g x := mem_toSet_iff_DR.mp hx
    rcases r with c | ⟨σ, hσ⟩
    · change pairing (toReal (D2.kerRay c.1.1)) u ≤ ((D2.baseH2 L a c.1.1 - D2.fiberGap L a c.1.1 : ℤ) : ℝ)
      have h1 : pairing (toReal (D2.kerRay c.1.1)) u ≤ (D2.baseH2 L a c.1.1 : ℝ) := (hDR_le c.1.1).mp (hxDR c.1.1)
      by_cases hIne : (missedPure D2.M D2.P c.1.1).Nonempty
      · have hsp := D2.identR_spec c.1.2.1 hIne
        have hcard1 : (D2.identR c.1.1).card = 1 := by
          have := hsp.2.2.1; have := hsp.2.2.2.1
          by_contra hne; exact c.2 ⟨c.1.2.1, hIne, by omega⟩
        obtain ⟨h, hReq⟩ := Finset.card_eq_one.mp hcard1
        have hker_h : D2.kerRay h = D2.kerRay c.1.1 := by
          have hk := D2.kerRay_eq_sum_identR c.1.2.1 hIne
          rw [hReq, Finset.sum_singleton] at hk; exact hk.symm
        have h2 : pairing (toReal (D2.kerRay c.1.1)) u ≤ (D2.baseH2 L a h : ℝ) := by
          rw [← hker_h]; exact (hDR_le h).mp (hxDR h)
        have hbid := D2.baseH2_facet_id L a hasum c.1.2.1 hIne
        rw [hReq, Finset.sum_singleton] at hbid
        dsimp only [fiberGap]; simp only [hIne, ↓reduceIte]
        rcases le_total ((∑ i ∈ missedPure D2.M D2.P c.1.1, a i) - D2.fiberBL L c.1.1) 0 with hle | hge
        · rw [max_eq_left hle, sub_zero]; exact h1
        · rw [max_eq_right hge]
          have heq_h : D2.baseH2 L a c.1.1 - ((∑ i ∈ missedPure D2.M D2.P c.1.1, a i) - D2.fiberBL L c.1.1) = D2.baseH2 L a h := by omega
          rw [heq_h]; exact h2
      · dsimp only [fiberGap]; simp only [hIne, ↓reduceIte, sub_zero]; exact h1
    · obtain ⟨g, hg, _⟩ := (D2.fiberCut_eq_true_iff L a σ).mp hσ
      rw [D2.fiberH_inr_eq L a σ hσ hg]
      change pairing (toReal (D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
        D2.commonFan0.ray (D2.commonFan0.coneRays σ 1))) u ≤ (D2.baseH2 L a g : ℝ)
      rw [← hg.2.2]
      exact (hDR_le g).mp (hxDR g)
  · intro hineq
    apply mem_toSet_iff_DR.mpr
    intro g
    by_cases hgM : g ∈ D2.M
    · rw [D2.DR_lift2R_mass L a hasum u hgM]; exact_mod_cast ha0 g hgM
    · rw [hDR_le g]
      by_cases hex : D2.IsExtra g
      · obtain ⟨σ, hσ_set, hσ_sum⟩ := D2.extra_exists_commonCone hex
        have hg_at : D2.HasExtraAt σ g := ⟨hex, hσ_set, hσ_sum⟩
        by_cases hlt : ∑ i ∈ missedPure D2.M D2.P g, a i < D2.fiberBL L g
        · have hcut : D2.fiberCut L a σ = true := (D2.fiberCut_eq_true_iff L a σ).mpr ⟨g, hg_at, hlt⟩
          have h := hineq (Sum.inr ⟨σ, hcut⟩)
          rw [D2.fiberH_inr_eq L a σ hcut hg_at] at h
          change pairing (toReal (D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
            D2.commonFan0.ray (D2.commonFan0.coneRays σ 1))) u ≤ _ at h
          rwa [← hσ_sum] at h
        · -- `fiberBL L g ≤ a_I`: implied by the two bounding rays `c0, c1` of `σ`!
          let c0 := D2.commonFan0.coneRays σ 0
          let c1 := D2.commonFan0.coneRays σ 1
          have hne01 : c0.1.1 ≠ c1.1.1 := fun heq =>
            (pairOfCardTwo_spec σ.2.1).1 (Subtype.ext (Subtype.ext heq))
          have hI0_empty : missedPure D2.M D2.P c0.1.1 = ∅ := by
            have hc0R : c0.1.1 ∈ D2.identR g := by rw [← hσ_set]; simp [c0]
            exact (D2.identR_spec hex.1 hex.2.1).2.2.2.2.2.2.2.2.2.2 (by rw [hex.2.2]) c0.1.1 hc0R
          have hI1_empty : missedPure D2.M D2.P c1.1.1 = ∅ := by
            have hc1R : c1.1.1 ∈ D2.identR g := by rw [← hσ_set]; simp [c1]
            exact (D2.identR_spec hex.1 hex.2.1).2.2.2.2.2.2.2.2.2.2 (by rw [hex.2.2]) c1.1.1 hc1R
          have h0 : pairing (toReal (D2.commonFan0.ray c0)) u ≤ (D2.baseH2 L a c0.1.1 : ℝ) := by
            have h := hineq (Sum.inl c0)
            simpa [subdivideFan, subRay, fiberH, fiberGap, hI0_empty] using h
          have h1 : pairing (toReal (D2.commonFan0.ray c1)) u ≤ (D2.baseH2 L a c1.1.1 : ℝ) := by
            have h := hineq (Sum.inl c1)
            simpa [subdivideFan, subRay, fiberH, fiberGap, hI1_empty] using h
          have hbid := D2.baseH2_facet_id L a hasum hex.1 hex.2.1
          rw [← hσ_set, Finset.sum_pair hne01] at hbid
          have hle_int : D2.baseH2 L a c0.1.1 + D2.baseH2 L a c1.1.1 ≤ D2.baseH2 L a g := by omega
          have hle_r : (D2.baseH2 L a c0.1.1 : ℝ) + (D2.baseH2 L a c1.1.1 : ℝ) ≤ (D2.baseH2 L a g : ℝ) := by
            exact_mod_cast hle_int
          rw [hσ_sum, toReal_add, pairing_add_left]
          linarith
      · obtain ⟨c, hc⟩ := D2.exists_commonRay_of_nonExtra hgM hex
        have h := hineq (Sum.inl c)
        change pairing (toReal (D2.kerRay c.1.1)) u ≤ ((D2.baseH2 L a c.1.1 - D2.fiberGap L a c.1.1 : ℤ) : ℝ) at h
        rw [hc] at h
        by_cases hgc : g = c.1.1
        · subst hgc
          have hgap0 : (0 : ℝ) ≤ (D2.fiberGap L a c.1.1 : ℝ) := by exact_mod_cast D2.fiberGap_nonneg L a c.1.1
          push_cast at h; linarith
        · obtain ⟨_, _, hIc_ne, _, hRc, _, _⟩ := D2.kerRay_eq_classify c.1.2.1 hgM (Ne.symm hgc) hc
          have hbid := D2.baseH2_facet_id L a hasum c.1.2.1 hIc_ne
          rw [hRc, Finset.sum_singleton] at hbid
          have hle_int : D2.baseH2 L a c.1.1 - D2.fiberGap L a c.1.1 ≤ D2.baseH2 L a g := by
            dsimp only [fiberGap]; simp only [hIc_ne, ↓reduceIte]
            omega
          have hle_r : ((D2.baseH2 L a c.1.1 - D2.fiberGap L a c.1.1 : ℤ) : ℝ) ≤ (D2.baseH2 L a g : ℝ) := by
            exact_mod_cast hle_int
          linarith

/-- Helper for Fact B: positive-length edge on any non-mass facet `g` with `I(g) ≠ ∅`
    whenever `∑_{i ∈ I(g)} a i < fiberBL L g`. -/
lemma fiber_pos_edge_of_lt_BL (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (ha0 : ∀ m ∈ D2.M, 0 ≤ a m) (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m)
    {g : F.RayIdx} (hg : g ∉ D2.M) (hIne : (missedPure D2.M D2.P g).Nonempty)
    (hlt : ∑ i ∈ missedPure D2.M D2.P g, a i < D2.fiberBL L g) :
    ∃ X Y : Fin 4 → ℝ,
      X ∈ L.toSet ∧ Y ∈ L.toSet ∧
      (∀ m ∈ D2.M, DR L m X = (a m : ℝ)) ∧
      (∀ m ∈ D2.M, DR L m Y = (a m : ℝ)) ∧
      DR L g X = 0 ∧ DR L g Y = 0 ∧
      D2.proj2R L X ≠ D2.proj2R L Y := by
  classical
  let I := missedPure D2.M D2.P g
  let J := D2.M \ I
  have hIsub : I ⊆ D2.M := Finset.filter_subset _ _
  have hJsub : J ⊆ D2.M := Finset.sdiff_subset
  have hsp := D2.identR_spec hg hIne
  let C : ℤ := ∑ m ∈ D2.M, L.h m
  let B : ℤ := D2.fiberBL L g
  have hB1 : 1 ≤ B := (hsp.2.2.2.2.2.2.2.1 L).1
  have hBC : B ≤ C - 1 := (hsp.2.2.2.2.2.2.2.1 L).2
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hCBpos : (0 : ℝ) < (C : ℝ) - (B : ℝ) := by exact_mod_cast (by omega : 0 < C - B)
  have hCpos : (0 : ℝ) < (C : ℝ) := by linarith
  let aI : ℝ := ∑ i ∈ I, (a i : ℝ)
  let aJ : ℝ := ∑ j ∈ J, (a j : ℝ)
  have haI_lt : aI < (B : ℝ) := by
    have : (∑ i ∈ I, (a i : ℝ)) = ((∑ i ∈ I, a i : ℤ) : ℝ) := (Int.cast_sum _ _).symm
    dsimp only [aI]; rw [this]; exact_mod_cast hlt
  have haI_nn : 0 ≤ aI := Finset.sum_nonneg fun i hi => by exact_mod_cast ha0 i (hIsub hi)
  have haIaJ : aI + aJ = (C : ℝ) := by
    have hdisj : Disjoint I J := Finset.disjoint_sdiff
    have hunion : I ∪ J = D2.M := Finset.union_sdiff_of_subset hIsub
    dsimp only [aI, aJ]
    rw [← Finset.sum_union hdisj, hunion, ← Int.cast_sum, hasum]
  have haJ_pos : 0 < aJ := by linarith
  have h1m_pos : 0 < 1 - aI / (B : ℝ) := by
    have : aI / (B : ℝ) < 1 := (div_lt_one hBpos).mpr haI_lt
    linarith
  have hsum_aI : ∑ i : I, (a i.1 : ℝ) = aI := Finset.sum_coe_sort I (fun m => (a m : ℝ))
  have hsum_aJ : ∑ j : J, (a j.1 : ℝ) = aJ := Finset.sum_coe_sort J (fun m => (a m : ℝ))
  -- Crossing vertices `(i, j) ∈ I × J` with `DR L g = 0`:
  have hσ_c_ex : ∀ p : I × J, ∃ σ : F.ConeIdx,
      D D2.P g (D2.P.vertex σ) = 0 ∧ D D2.P p.1.1 (D2.P.vertex σ) = 1 ∧ D D2.P p.2.1 (D2.P.vertex σ) = 1 :=
    fun p => by
      obtain ⟨σ, h1, h2, h3, _⟩ := exists_crossing_on_facet D2.hsum D2.hpure hg p.1.2 p.2.2
      exact ⟨σ, h1, h2, h3⟩
  let σ_c (p : I × J) : F.ConeIdx := Classical.choose (hσ_c_ex p)
  have hσ_c (p : I × J) := Classical.choose_spec (hσ_c_ex p)
  have hcross_DR : ∀ (p : I × J) (m : F.RayIdx), m ∈ D2.M →
      DR L m (toReal (L.vertex (σ_c p))) =
        if m = p.1.1 then (B : ℝ) else if m = p.2.1 then (C : ℝ) - (B : ℝ) else 0 := by
    intro p m hmM
    rw [DR_toReal]
    have hcr := hsp.2.2.2.2.2.2.2.2.1 L (σ_c p) p.1.1 p.2.1 p.1.2 p.2.2
      (hσ_c p).1 (hσ_c p).2.1 (hσ_c p).2.2
    have hij : p.1.1 ≠ p.2.1 := fun h => (Finset.mem_sdiff.mp p.2.2).2 (h ▸ p.1.2)
    by_cases h1 : m = p.1.1
    · simp only [h1, ↓reduceIte]; exact_mod_cast hcr.2.1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : m = p.2.1
      · simp only [h2, ↓reduceIte]; exact_mod_cast hcr.2.2
      · simp only [h2, ↓reduceIte]
        have h0P : D D2.P m (D2.P.vertex (σ_c p)) = 0 := by
          have htot := D2.hsum (D2.P.vertex (σ_c p))
          have hsub : ({p.1.1, p.2.1, m} : Finset F.RayIdx) ⊆ D2.M := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact hIsub p.1.2
            · exact hJsub p.2.2
            · exact hmM
          have hsum3 : ∑ r ∈ ({p.1.1, p.2.1, m} : Finset F.RayIdx), D D2.P r (D2.P.vertex (σ_c p)) ≤ 2 := by
            rw [← htot]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => InP.vert D2.P (σ_c p) r
          rw [Finset.sum_insert (by simp [hij, Ne.symm h1]),
              Finset.sum_insert (by simp [Ne.symm h2]), Finset.sum_singleton,
              (hσ_c p).2.1, (hσ_c p).2.2] at hsum3
          have := InP.vert D2.P (σ_c p) m
          omega
        rw [tight_transfer h0P L]; simp
  -- Oriented pure edges on every `j ∈ J`:
  let n : Fin 2 → ℤ := D2.kerRay g
  have hn_ne : n ≠ 0 := D2.kerRay_ne_zero hg
  have hpure_pair : ∀ j : J, ∃ p q : Fin 4 → ℝ,
      p ∈ L.toSet ∧ q ∈ L.toSet ∧
      (∀ m ∈ D2.M, DR L m p = if m = j.1 then (C : ℝ) else 0) ∧
      (∀ m ∈ D2.M, DR L m q = if m = j.1 then (C : ℝ) else 0) ∧
      DR L g p = 0 ∧ DR L g q = 0 ∧
      pairing (toReal (rot90 n)) (D2.proj2R L p) < pairing (toReal (rot90 n)) (D2.proj2R L q) := by
    intro j
    have hjM : j.1 ∈ D2.M := hJsub j.2
    have hjnot : j.1 ∉ I := (Finset.mem_sdiff.mp j.2).2
    obtain ⟨rg, hrg⟩ := D2.mem_pureRay_of_not_missed hjM hg hjnot
    obtain ⟨X0, Y0, hX0, hY0, hmX0, hmY0, hgX0, hgY0, hne0⟩ := D2.pureEdgePts L hjM rg
    rw [hrg] at hgX0 hgY0
    have heq_n : pairing (toReal n) (D2.proj2R L X0) = pairing (toReal n) (D2.proj2R L Y0) := by
      let aPure : F.RayIdx → ℤ := fun m => if m = j.1 then C else 0
      have hasum_pure : ∑ m ∈ D2.M, aPure m = ∑ m ∈ D2.M, L.h m := by
        simp [aPure, hjM, C]
      have hX_lift : D2.lift2R L (fun m => (aPure m : ℝ)) (D2.proj2R L X0) = X0 :=
        D2.lift2R_proj2R L (fun m => (aPure m : ℝ)) X0 fun m hm => by
          rw [hmX0 m hm]; dsimp [aPure]; split_ifs <;> simp [C]
      have hY_lift : D2.lift2R L (fun m => (aPure m : ℝ)) (D2.proj2R L Y0) = Y0 :=
        D2.lift2R_proj2R L (fun m => (aPure m : ℝ)) Y0 fun m hm => by
          rw [hmY0 m hm]; dsimp [aPure]; split_ifs <;> simp [C]
      rw [← hX_lift, D2.DR_lift2R] at hgX0
      rw [← hY_lift, D2.DR_lift2R] at hgY0
      dsimp only [n]; linarith
    obtain ⟨uP, uQ, hor, hlt_rot⟩ := orient_pair_rot90 hn_ne hne0 heq_n
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨X0, Y0, hX0, hY0, hmX0, hmY0, hgX0, hgY0, hlt_rot⟩
    · exact ⟨Y0, X0, hY0, hX0, hmY0, hmX0, hgY0, hgX0, hlt_rot⟩
  let pJ (j : J) : Fin 4 → ℝ := Classical.choose (hpure_pair j)
  let qJ (j : J) : Fin 4 → ℝ := Classical.choose (Classical.choose_spec (hpure_pair j))
  have hpqJ (j : J) := Classical.choose_spec (Classical.choose_spec (hpure_pair j))
  let w : (I × J) ⊕ J → ℝ
    | Sum.inl (i, j) => ((a i.1 : ℝ) / (B : ℝ)) * ((a j.1 : ℝ) / aJ)
    | Sum.inr j => (1 - aI / (B : ℝ)) * ((a j.1 : ℝ) / aJ)
  let ptsX : (I × J) ⊕ J → Fin 4 → ℝ
    | Sum.inl p => toReal (L.vertex (σ_c p))
    | Sum.inr j => pJ j
  let ptsY : (I × J) ⊕ J → Fin 4 → ℝ
    | Sum.inl p => toReal (L.vertex (σ_c p))
    | Sum.inr j => qJ j
  have hw0 : ∀ t, 0 ≤ w t := fun t => by
    rcases t with ⟨i, j⟩ | j
    · exact mul_nonneg (div_nonneg (by exact_mod_cast ha0 i.1 (hIsub i.2)) (le_of_lt hBpos))
        (div_nonneg (by exact_mod_cast ha0 j.1 (hJsub j.2)) (le_of_lt haJ_pos))
    · exact mul_nonneg (le_of_lt h1m_pos)
        (div_nonneg (by exact_mod_cast ha0 j.1 (hJsub j.2)) (le_of_lt haJ_pos))
  have hw1 : ∑ t : (I × J) ⊕ J, w t = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∑ i : I, ∑ j : J, w (Sum.inl (i, j)) = aI / (B : ℝ) := by
      have hinner : ∀ i : I, ∑ j : J, w (Sum.inl (i, j)) = (a i.1 : ℝ) / (B : ℝ) := fun i => by
        change ∑ j : J, ((a i.1 : ℝ) / (B : ℝ)) * ((a j.1 : ℝ) / aJ) = _
        rw [← Finset.mul_sum, ← Finset.sum_div, hsum_aJ, div_self (ne_of_gt haJ_pos), mul_one]
      rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.sum_div, hsum_aI]
    have h2 : ∑ j : J, w (Sum.inr j) = 1 - aI / (B : ℝ) := by
      change ∑ j : J, (1 - aI / (B : ℝ)) * ((a j.1 : ℝ) / aJ) = _
      rw [← Finset.mul_sum, ← Finset.sum_div, hsum_aJ, div_self (ne_of_gt haJ_pos), mul_one]
    rw [h1, h2]; ring
  let X : Fin 4 → ℝ := ∑ t : (I × J) ⊕ J, w t • ptsX t
  let Y : Fin 4 → ℝ := ∑ t : (I × J) ⊕ J, w t • ptsY t
  have hX_mem : X ∈ L.toSet := L.convex_toSet.sum_mem (fun t _ => hw0 t) hw1 fun t _ => by
    rcases t with p | j
    · exact inP_iff.mp (InP.vert L (σ_c p))
    · exact (hpqJ j).1
  have hY_mem : Y ∈ L.toSet := L.convex_toSet.sum_mem (fun t _ => hw0 t) hw1 fun t _ => by
    rcases t with p | j
    · exact inP_iff.mp (InP.vert L (σ_c p))
    · exact (hpqJ j).2.1
  have hmass_of : ∀ (pts : (I × J) ⊕ J → Fin 4 → ℝ),
      (∀ p : I × J, pts (Sum.inl p) = toReal (L.vertex (σ_c p))) →
      (∀ (j : J) (m : F.RayIdx), m ∈ D2.M → DR L m (pts (Sum.inr j)) = if m = j.1 then (C : ℝ) else 0) →
      ∀ m ∈ D2.M, DR L m (∑ t : (I × J) ⊕ J, w t • pts t) = (a m : ℝ) := by
    intro pts hptsl hptsr m hmM
    rw [DR_sum_convex Finset.univ L m w hw1, Fintype.sum_sum_type, Fintype.sum_prod_type]
    by_cases hmI : m ∈ I
    · have hright0 : ∑ j : J, w (Sum.inr j) * DR L m (pts (Sum.inr j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : m ≠ j.1 := fun h => (Finset.mem_sdiff.mp j.2).2 (h ▸ hmI)
        rw [hptsr j m hmM]; simp [hne]
      have hleft : ∑ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j))) = (a m : ℝ) := by
        rw [Finset.sum_eq_single (⟨m, hmI⟩ : I)]
        · have hterm : ∀ j : J, w (Sum.inl (⟨m, hmI⟩, j)) * DR L m (pts (Sum.inl (⟨m, hmI⟩, j)))
              = (a m : ℝ) * ((a j.1 : ℝ) / aJ) := by
            intro j; rw [hptsl, hcross_DR (⟨m, hmI⟩, j) m hmM]; simp only [↓reduceIte]
            dsimp [w]; field_simp [ne_of_gt hBpos]
          rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, ← Finset.sum_div,
              hsum_aJ, div_self (ne_of_gt haJ_pos), mul_one]
        · intro i _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hptsl, hcross_DR (i, j) m hmM]
          have hmi : m ≠ i.1 := fun h => hne (Subtype.ext h.symm)
          have hmj : m ≠ j.1 := fun h => (Finset.mem_sdiff.mp j.2).2 (h ▸ hmI)
          simp [hmi, hmj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hleft, hright0, add_zero]
    · have hmJ : m ∈ J := Finset.mem_sdiff.mpr ⟨hmM, hmI⟩
      have hleft : ∑ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j)))
          = (aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) * ((a m : ℝ) / aJ) := by
        have hinner : ∀ i : I, ∑ j : J, w (Sum.inl (i, j)) * DR L m (pts (Sum.inl (i, j)))
            = ((a i.1 : ℝ) / (B : ℝ)) * (((C : ℝ) - (B : ℝ)) * ((a m : ℝ) / aJ)) := by
          intro i
          rw [Finset.sum_eq_single (⟨m, hmJ⟩ : J)]
          · rw [hptsl, hcross_DR (i, ⟨m, hmJ⟩) m hmM]
            have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
            simp only [hmi, ↓reduceIte]; dsimp [w]; ring
          · intro j _ hne
            rw [hptsl, hcross_DR (i, j) m hmM]
            have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
            have hmj : m ≠ j.1 := fun h => hne (Subtype.ext h.symm)
            simp [hmi, hmj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.sum_mul, ← Finset.sum_div, hsum_aI]; ring
      have hright : ∑ j : J, w (Sum.inr j) * DR L m (pts (Sum.inr j))
          = (1 - aI / (B : ℝ)) * (C : ℝ) * ((a m : ℝ) / aJ) := by
        rw [Finset.sum_eq_single (⟨m, hmJ⟩ : J)]
        · rw [hptsr ⟨m, hmJ⟩ m hmM]; simp only [↓reduceIte]; dsimp [w]; ring
        · intro j _ hne
          have hmj : m ≠ j.1 := fun h => hne (Subtype.ext h.symm)
          rw [hptsr j m hmM]; simp [hmj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hleft, hright]
      have hC_eq : (aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) + (1 - aI / (B : ℝ)) * (C : ℝ) = aJ := by
        have : (aI / (B : ℝ)) * (B : ℝ) = aI := div_mul_cancel₀ _ (ne_of_gt hBpos)
        linarith
      calc (aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) * ((a m : ℝ) / aJ) +
            (1 - aI / (B : ℝ)) * (C : ℝ) * ((a m : ℝ) / aJ)
          = ((aI / (B : ℝ)) * ((C : ℝ) - (B : ℝ)) + (1 - aI / (B : ℝ)) * (C : ℝ)) * ((a m : ℝ) / aJ) := by ring
        _ = aJ * ((a m : ℝ) / aJ) := by rw [hC_eq]
        _ = (a m : ℝ) := mul_div_cancel₀ _ (ne_of_gt haJ_pos)
  have hgX : DR L g X = 0 := by
    rw [DR_sum_convex Finset.univ L g w hw1]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases t with p | j
    · dsimp [ptsX]; rw [DR_toReal, tight_transfer (hσ_c p).1 L]; simp
    · dsimp [ptsX]; rw [(hpqJ j).2.2.2.2.1, mul_zero]
  have hgY : DR L g Y = 0 := by
    rw [DR_sum_convex Finset.univ L g w hw1]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases t with p | j
    · dsimp [ptsY]; rw [DR_toReal, tight_transfer (hσ_c p).1 L]; simp
    · dsimp [ptsY]; rw [(hpqJ j).2.2.2.2.2.1, mul_zero]
  have hXY_ne : D2.proj2R L X ≠ D2.proj2R L Y := by
    intro heq
    have hlt_pair : pairing (toReal (rot90 n)) (D2.proj2R L X) <
        pairing (toReal (rot90 n)) (D2.proj2R L Y) := by
      rw [D2.pairing_proj2R_sum_convex Finset.univ L _ w hw1 ptsX,
          D2.pairing_proj2R_sum_convex Finset.univ L _ w hw1 ptsY]
      -- Find `j0 : J` with `0 < a j0.1`:
      have hex_j0 : ∃ j0 : J, (0 : ℝ) < (a j0.1 : ℝ) := by
        by_contra hno; push Not at hno
        have hle0 : aJ ≤ 0 := by rw [← hsum_aJ]; exact Finset.sum_nonpos fun j _ => hno j
        linarith
      obtain ⟨j0, hj0_pos⟩ := hex_j0
      refine Finset.sum_lt_sum (fun t _ => ?_) ⟨Sum.inr j0, Finset.mem_univ _, ?_⟩
      · rcases t with p | j
        · exact le_refl _
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hpqJ j).2.2.2.2.2.2) (hw0 (Sum.inr j))
      · have hwj0 : 0 < w (Sum.inr j0) := mul_pos h1m_pos (div_pos hj0_pos haJ_pos)
        exact mul_lt_mul_of_pos_left (hpqJ j0).2.2.2.2.2.2 hwj0
    rw [heq] at hlt_pair
    exact lt_irrefl _ hlt_pair
  exact ⟨X, Y, hX_mem, hY_mem,
    hmass_of ptsX (fun _ => rfl) (fun j => (hpqJ j).2.2.1),
    hmass_of ptsY (fun _ => rfl) (fun j => (hpqJ j).2.2.2.1),
    hgX, hgY, hXY_ne⟩

/-- **Fact B**: Every ray of `subdivideFan commonFan0 (fiberCut L a)` supports a positive-length
    edge of the integral fiber `L_a`. -/
lemma fiberH_positive_edges (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (ha0 : ∀ m ∈ D2.M, 0 ≤ a m) (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m)
    (r : (subdivideFan D2.commonFan0 (D2.fiberCut L a)).RayIdx) :
    ∃ X Y : Fin 2 → ℝ, X ≠ Y ∧
      (∀ s : (subdivideFan D2.commonFan0 (D2.fiberCut L a)).RayIdx,
        pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray s)) X ≤ (D2.fiberH L a s : ℝ)) ∧
      (∀ s : (subdivideFan D2.commonFan0 (D2.fiberCut L a)).RayIdx,
        pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray s)) Y ≤ (D2.fiberH L a s : ℝ)) ∧
      pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray r)) X = (D2.fiberH L a r : ℝ) ∧
      pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray r)) Y = (D2.fiberH L a r : ℝ) := by
  classical
  -- Helper converting a lifted pair `(X4, Y4) ∈ L_a` into projected `uX, uY : Fin 2 → ℝ`:
  have hproj_ok : ∀ (X4 Y4 : Fin 4 → ℝ), X4 ∈ L.toSet → Y4 ∈ L.toSet →
      (∀ m ∈ D2.M, DR L m X4 = (a m : ℝ)) → (∀ m ∈ D2.M, DR L m Y4 = (a m : ℝ)) →
      D2.proj2R L X4 ≠ D2.proj2R L Y4 →
      pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray r)) (D2.proj2R L X4) = (D2.fiberH L a r : ℝ) →
      pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray r)) (D2.proj2R L Y4) = (D2.fiberH L a r : ℝ) →
      ∃ X Y : Fin 2 → ℝ, X ≠ Y ∧
        (∀ s, pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray s)) X ≤ (D2.fiberH L a s : ℝ)) ∧
        (∀ s, pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray s)) Y ≤ (D2.fiberH L a s : ℝ)) ∧
        pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray r)) X = (D2.fiberH L a r : ℝ) ∧
        pairing (toReal ((subdivideFan D2.commonFan0 (D2.fiberCut L a)).ray r)) Y = (D2.fiberH L a r : ℝ) := by
    intro X4 Y4 hX4 hY4 hmX4 hmY4 hne htX htY
    have hXl : D2.lift2R L (fun m => (a m : ℝ)) (D2.proj2R L X4) ∈ L.toSet := by
      rw [D2.lift2R_proj2R L (fun m => (a m : ℝ)) X4 hmX4]; exact hX4
    have hYl : D2.lift2R L (fun m => (a m : ℝ)) (D2.proj2R L Y4) ∈ L.toSet := by
      rw [D2.lift2R_proj2R L (fun m => (a m : ℝ)) Y4 hmY4]; exact hY4
    exact ⟨D2.proj2R L X4, D2.proj2R L Y4, hne,
      (D2.mem_fiberPoly_iff L a ha0 hasum _).mp hXl,
      (D2.mem_fiberPoly_iff L a ha0 hasum _).mp hYl, htX, htY⟩
  have htight_of_DR0 : ∀ (g : F.RayIdx) (X4 : Fin 4 → ℝ),
      (∀ m ∈ D2.M, DR L m X4 = (a m : ℝ)) → DR L g X4 = 0 →
      pairing (toReal (D2.kerRay g)) (D2.proj2R L X4) = (D2.baseH2 L a g : ℝ) := by
    intro g X4 hmX4 hg0
    have hXl := D2.lift2R_proj2R L (fun m => (a m : ℝ)) X4 hmX4
    rw [← hXl, D2.DR_lift2R] at hg0
    linarith
  let C : ℤ := ∑ m ∈ D2.M, L.h m
  have hC1 : 1 ≤ C := sum_h_pos D2.hsum L D2.M_nonempty D2.hpure
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  rcases r with c | ⟨σ, hσ⟩
  · let g := c.1.1
    have hgM : g ∉ D2.M := c.1.2.1
    by_cases hIne : (missedPure D2.M D2.P g).Nonempty
    · -- Type-2 common ray `g` with `identR g = {h}`:
      have hsp := D2.identR_spec hgM hIne
      have hcard1 : (D2.identR g).card = 1 := by
        have h1 := hsp.2.2.1; have h2 := hsp.2.2.2.1
        by_contra hne; dsimp only [g] at h1 h2 hne; exact c.2 ⟨hgM, hIne, by omega⟩
      obtain ⟨h, hReq⟩ := Finset.card_eq_one.mp hcard1
      have hhR : h ∈ D2.identR g := hReq ▸ Finset.mem_singleton_self h
      have hhM : h ∉ D2.M := Finset.disjoint_left.mp hsp.1 hhR
      have hgh : g ≠ h := fun heq => hsp.2.1 (heq ▸ hhR)
      have hker_h : D2.kerRay h = D2.kerRay g := by
        have hk := D2.kerRay_eq_sum_identR hgM hIne
        rw [hReq, Finset.sum_singleton] at hk; exact hk.symm
      rcases lt_trichotomy (∑ i ∈ missedPure D2.M D2.P g, a i) (D2.fiberBL L g) with hlt | heq_B | hgt
      · -- Subcase `a_I < B_L(g)`:
        obtain ⟨X4, Y4, hX4, hY4, hmX4, hmY4, hgX, hgY, hne⟩ :=
          D2.fiber_pos_edge_of_lt_BL L a ha0 hasum hgM hIne hlt
        have hgap0 : D2.fiberGap L a g = 0 := by
          dsimp only [fiberGap]; simp only [hIne, ↓reduceIte]; omega
        have hH_eq : D2.fiberH L a (Sum.inl c) = D2.baseH2 L a g := by
          simp only [fiberH]; change D2.baseH2 L a g - D2.fiberGap L a g = _; rw [hgap0, sub_zero]
        exact hproj_ok X4 Y4 hX4 hY4 hmX4 hmY4 hne
          (by rw [hH_eq]; exact htight_of_DR0 g X4 hmX4 hgX)
          (by rw [hH_eq]; exact htight_of_DR0 g Y4 hmY4 hgY)
      · -- Subcase `a_I = B_L(g)`: use oriented `crossingEdgePts`!
        let I := missedPure D2.M D2.P g
        let J := D2.M \ I
        have hIsub : I ⊆ D2.M := Finset.filter_subset _ _
        have hJsub : J ⊆ D2.M := Finset.sdiff_subset
        let B : ℤ := D2.fiberBL L g
        have hB1 : 1 ≤ B := (hsp.2.2.2.2.2.2.2.1 L).1
        have hBC : B ≤ C - 1 := (hsp.2.2.2.2.2.2.2.1 L).2
        have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
        have hCBpos : (0 : ℝ) < (C : ℝ) - (B : ℝ) := by exact_mod_cast (by omega : 0 < C - B)
        have hsum_aI : ∑ i : I, (a i.1 : ℝ) = (B : ℝ) := by
          rw [Finset.sum_coe_sort I (fun m => (a m : ℝ)), ← Int.cast_sum]
          exact_mod_cast heq_B
        have hsum_aJ : ∑ j : J, (a j.1 : ℝ) = (C : ℝ) - (B : ℝ) := by
          rw [Finset.sum_coe_sort J (fun m => (a m : ℝ)), ← Int.cast_sum]
          have hdisj : Disjoint I J := Finset.disjoint_sdiff
          have hunion : I ∪ J = D2.M := Finset.union_sdiff_of_subset hIsub
          have hadd : ∑ i ∈ I, a i + ∑ j ∈ J, a j = C := by
            rw [← Finset.sum_union hdisj, hunion, hasum]
          have hIB : ∑ i ∈ I, a i = B := heq_B
          have hJint : ∑ j ∈ J, a j = C - B := by omega
          rw [hJint]; push_cast; ring
        let n : Fin 2 → ℤ := D2.kerRay g
        have hn_ne : n ≠ 0 := D2.kerRay_ne_zero hgM
        have hcr_pair : ∀ p : I × J, ∃ p0 q0 : Fin 4 → ℝ,
            p0 ∈ L.toSet ∧ q0 ∈ L.toSet ∧
            (∀ m ∈ D2.M, DR L m p0 = if m = p.1.1 then (B : ℝ) else if m = p.2.1 then (C : ℝ) - (B : ℝ) else 0) ∧
            (∀ m ∈ D2.M, DR L m q0 = if m = p.1.1 then (B : ℝ) else if m = p.2.1 then (C : ℝ) - (B : ℝ) else 0) ∧
            DR L g p0 = 0 ∧ DR L g q0 = 0 ∧
            pairing (toReal (rot90 n)) (D2.proj2R L p0) < pairing (toReal (rot90 n)) (D2.proj2R L q0) := by
          intro p
          obtain ⟨X0, Y0, hX0, hY0, hmX0, hmY0, hgX0, hgY0, _, _, hne0⟩ :=
            D2.crossingEdgePts L hgM hIne hReq p.1.2 p.2.2
          have hmX0' : ∀ m ∈ D2.M, DR L m X0 = if m = p.1.1 then (B : ℝ) else if m = p.2.1 then (C : ℝ) - (B : ℝ) else 0 := by
            intro m hm; rw [hmX0 m hm]; split_ifs <;> simp [B, C]
          have hmY0' : ∀ m ∈ D2.M, DR L m Y0 = if m = p.1.1 then (B : ℝ) else if m = p.2.1 then (C : ℝ) - (B : ℝ) else 0 := by
            intro m hm; rw [hmY0 m hm]; split_ifs <;> simp [B, C]
          have heq_n : pairing (toReal n) (D2.proj2R L X0) = pairing (toReal n) (D2.proj2R L Y0) := by
            let aCr : F.RayIdx → ℤ := fun m => if m = p.1.1 then B else if m = p.2.1 then C - B else 0
            have hXl : D2.lift2R L (fun m => (aCr m : ℝ)) (D2.proj2R L X0) = X0 :=
              D2.lift2R_proj2R L (fun m => (aCr m : ℝ)) X0 fun m hm => by
                rw [hmX0' m hm]; dsimp [aCr]; split_ifs <;> simp
            have hYl : D2.lift2R L (fun m => (aCr m : ℝ)) (D2.proj2R L Y0) = Y0 :=
              D2.lift2R_proj2R L (fun m => (aCr m : ℝ)) Y0 fun m hm => by
                rw [hmY0' m hm]; dsimp [aCr]; split_ifs <;> simp
            rw [← hXl, D2.DR_lift2R] at hgX0
            rw [← hYl, D2.DR_lift2R] at hgY0
            dsimp only [n]; linarith
          obtain ⟨uP, uQ, hor, hlt_rot⟩ := orient_pair_rot90 hn_ne hne0 heq_n
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨X0, Y0, hX0, hY0, hmX0', hmY0', hgX0, hgY0, hlt_rot⟩
          · exact ⟨Y0, X0, hY0, hX0, hmY0', hmX0', hgY0, hgX0, hlt_rot⟩
        let pC (p : I × J) := Classical.choose (hcr_pair p)
        let qC (p : I × J) := Classical.choose (Classical.choose_spec (hcr_pair p))
        have hpqC (p : I × J) := Classical.choose_spec (Classical.choose_spec (hcr_pair p))
        let w : I × J → ℝ := fun p => ((a p.1.1 : ℝ) / (B : ℝ)) * ((a p.2.1 : ℝ) / ((C : ℝ) - (B : ℝ)))
        have hw0 : ∀ p, 0 ≤ w p := fun p =>
          mul_nonneg (div_nonneg (by exact_mod_cast ha0 p.1.1 (hIsub p.1.2)) (le_of_lt hBpos))
            (div_nonneg (by exact_mod_cast ha0 p.2.1 (hJsub p.2.2)) (le_of_lt hCBpos))
        have hw1 : ∑ p : I × J, w p = 1 := by
          rw [Fintype.sum_prod_type]
          have hinner : ∀ i : I, ∑ j : J, w (i, j) = (a i.1 : ℝ) / (B : ℝ) := fun i => by
            change ∑ j : J, ((a i.1 : ℝ) / (B : ℝ)) * ((a j.1 : ℝ) / ((C : ℝ) - (B : ℝ))) = _
            rw [← Finset.mul_sum, ← Finset.sum_div, hsum_aJ, div_self (ne_of_gt hCBpos), mul_one]
          rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.sum_div, hsum_aI, div_self (ne_of_gt hBpos)]
        let X4 : Fin 4 → ℝ := ∑ p : I × J, w p • pC p
        let Y4 : Fin 4 → ℝ := ∑ p : I × J, w p • qC p
        have hX4 : X4 ∈ L.toSet := L.convex_toSet.sum_mem (fun p _ => hw0 p) hw1 fun p _ => (hpqC p).1
        have hY4 : Y4 ∈ L.toSet := L.convex_toSet.sum_mem (fun p _ => hw0 p) hw1 fun p _ => (hpqC p).2.1
        have hmass_cr : ∀ (pts : I × J → Fin 4 → ℝ),
            (∀ (p : I × J) (m : F.RayIdx), m ∈ D2.M →
              DR L m (pts p) = if m = p.1.1 then (B : ℝ) else if m = p.2.1 then (C : ℝ) - (B : ℝ) else 0) →
            ∀ m ∈ D2.M, DR L m (∑ p : I × J, w p • pts p) = (a m : ℝ) := by
          intro pts hpts m hmM
          rw [DR_sum_convex Finset.univ L m w hw1, Fintype.sum_prod_type]
          by_cases hmI : m ∈ I
          · rw [Finset.sum_eq_single (⟨m, hmI⟩ : I)]
            · have hterm : ∀ j : J, w (⟨m, hmI⟩, j) * DR L m (pts (⟨m, hmI⟩, j))
                  = (a m : ℝ) * ((a j.1 : ℝ) / ((C : ℝ) - (B : ℝ))) := fun j => by
                rw [hpts _ m hmM]; simp only [↓reduceIte]; dsimp [w]; field_simp [ne_of_gt hBpos]
              rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, ← Finset.sum_div,
                  hsum_aJ, div_self (ne_of_gt hCBpos), mul_one]
            · intro i _ hne
              refine Finset.sum_eq_zero fun j _ => ?_
              have hmi : m ≠ i.1 := fun h => hne (Subtype.ext h.symm)
              have hmj : m ≠ j.1 := fun h => (Finset.mem_sdiff.mp j.2).2 (h ▸ hmI)
              rw [hpts _ m hmM]; simp [hmi, hmj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hmJ : m ∈ J := Finset.mem_sdiff.mpr ⟨hmM, hmI⟩
            have hinner : ∀ i : I, ∑ j : J, w (i, j) * DR L m (pts (i, j))
                = ((a i.1 : ℝ) / (B : ℝ)) * (a m : ℝ) := fun i => by
              rw [Finset.sum_eq_single (⟨m, hmJ⟩ : J)]
              · have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
                rw [hpts _ m hmM]; simp only [hmi, ↓reduceIte]; dsimp [w]; field_simp [ne_of_gt hCBpos]
              · intro j _ hne
                have hmi : m ≠ i.1 := fun h => hmI (h ▸ i.2)
                have hmj : m ≠ j.1 := fun h => hne (Subtype.ext h.symm)
                rw [hpts _ m hmM]; simp [hmi, hmj]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.sum_mul, ← Finset.sum_div,
                hsum_aI, div_self (ne_of_gt hBpos), one_mul]
        have hgX : DR L g X4 = 0 := by
          rw [DR_sum_convex Finset.univ L g w hw1]
          exact Finset.sum_eq_zero fun p _ => by rw [(hpqC p).2.2.2.2.1, mul_zero]
        have hgY : DR L g Y4 = 0 := by
          rw [DR_sum_convex Finset.univ L g w hw1]
          exact Finset.sum_eq_zero fun p _ => by rw [(hpqC p).2.2.2.2.2.1, mul_zero]
        have hne : D2.proj2R L X4 ≠ D2.proj2R L Y4 := by
          intro heq
          have hex_i0 : ∃ i0 : I, (0 : ℝ) < (a i0.1 : ℝ) := by
            by_contra hno; push Not at hno
            have : (B : ℝ) ≤ 0 := by rw [← hsum_aI]; exact Finset.sum_nonpos fun i _ => hno i
            linarith
          have hex_j0 : ∃ j0 : J, (0 : ℝ) < (a j0.1 : ℝ) := by
            by_contra hno; push Not at hno
            have : (C : ℝ) - (B : ℝ) ≤ 0 := by rw [← hsum_aJ]; exact Finset.sum_nonpos fun j _ => hno j
            linarith
          obtain ⟨i0, hi0⟩ := hex_i0
          obtain ⟨j0, hj0⟩ := hex_j0
          have hlt_rot : pairing (toReal (rot90 n)) (D2.proj2R L X4) <
              pairing (toReal (rot90 n)) (D2.proj2R L Y4) := by
            rw [D2.pairing_proj2R_sum_convex Finset.univ L _ w hw1 pC,
                D2.pairing_proj2R_sum_convex Finset.univ L _ w hw1 qC]
            refine Finset.sum_lt_sum
              (fun p _ => mul_le_mul_of_nonneg_left (le_of_lt (hpqC p).2.2.2.2.2.2) (hw0 p))
              ⟨(i0, j0), Finset.mem_univ _,
                mul_lt_mul_of_pos_left (hpqC (i0, j0)).2.2.2.2.2.2
                  (mul_pos (div_pos hi0 hBpos) (div_pos hj0 hCBpos))⟩
          rw [heq] at hlt_rot; exact lt_irrefl _ hlt_rot
        have hgap0 : D2.fiberGap L a g = 0 := by
          dsimp only [fiberGap]; simp only [hIne, ↓reduceIte]; omega
        have hH_eq : D2.fiberH L a (Sum.inl c) = D2.baseH2 L a g := by
          simp only [fiberH]; change D2.baseH2 L a g - D2.fiberGap L a g = _; rw [hgap0, sub_zero]
        exact hproj_ok X4 Y4 hX4 hY4
          (hmass_cr pC fun p => (hpqC p).2.2.1) (hmass_cr qC fun p => (hpqC p).2.2.2.1) hne
          (by rw [hH_eq]; exact htight_of_DR0 g X4 (hmass_cr pC fun p => (hpqC p).2.2.1) hgX)
          (by rw [hH_eq]; exact htight_of_DR0 g Y4 (hmass_cr qC fun p => (hpqC p).2.2.2.1) hgY)
      · -- Subcase `B_L(g) < a_I`: apply `fiber_pos_edge_of_lt_BL` to `h`!
        obtain ⟨_, _, _, hIh_ne, _, hRh, hIh_eq⟩ := D2.kerRay_eq_classify hgM hhM hgh hker_h.symm
        have hIsub : missedPure D2.M D2.P g ⊆ D2.M := Finset.filter_subset _ _
        have hBL_sum : D2.fiberBL L g + D2.fiberBL L h = C := by
          dsimp only [fiberBL]
          rw [hReq, hRh, Finset.sum_singleton, Finset.sum_singleton, hIh_eq]
          have hdisj : Disjoint (missedPure D2.M D2.P g) (D2.M \ missedPure D2.M D2.P g) := Finset.disjoint_sdiff
          have hunion : missedPure D2.M D2.P g ∪ (D2.M \ missedPure D2.M D2.P g) = D2.M :=
            Finset.union_sdiff_of_subset hIsub
          have hadd : ∑ i ∈ missedPure D2.M D2.P g, L.h i +
              ∑ j ∈ D2.M \ missedPure D2.M D2.P g, L.h j = C := by
            rw [← Finset.sum_union hdisj, hunion]
          omega
        have ha_sum : ∑ i ∈ missedPure D2.M D2.P g, a i + ∑ j ∈ missedPure D2.M D2.P h, a j = C := by
          rw [hIh_eq, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hIsub, hasum]
        have hlt_h : ∑ j ∈ missedPure D2.M D2.P h, a j < D2.fiberBL L h := by omega
        obtain ⟨X4, Y4, hX4, hY4, hmX4, hmY4, hhX, hhY, hne⟩ :=
          D2.fiber_pos_edge_of_lt_BL L a ha0 hasum hhM hIh_ne hlt_h
        have hbid := D2.baseH2_facet_id L a hasum hgM hIne
        rw [hReq, Finset.sum_singleton] at hbid
        have hH_eq : D2.fiberH L a (Sum.inl c) = D2.baseH2 L a h := by
          simp only [fiberH]
          change D2.baseH2 L a g - D2.fiberGap L a g = D2.baseH2 L a h
          dsimp only [fiberGap]; simp only [hIne, ↓reduceIte]
          omega
        exact hproj_ok X4 Y4 hX4 hY4 hmX4 hmY4 hne
          (by rw [hH_eq]; change pairing (toReal (D2.kerRay g)) _ = _; rw [← hker_h]; exact htight_of_DR0 h X4 hmX4 hhX)
          (by rw [hH_eq]; change pairing (toReal (D2.kerRay g)) _ = _; rw [← hker_h]; exact htight_of_DR0 h Y4 hmY4 hhY)
    · -- Type-1 common ray (`missedPure M P g = ∅`): convex combination of oriented `pureEdgePts`!
      have hIempty : missedPure D2.M D2.P g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIne
      let n : Fin 2 → ℤ := D2.kerRay g
      have hn_ne : n ≠ 0 := D2.kerRay_ne_zero hgM
      have hpure_pair : ∀ m : D2.M, ∃ p q : Fin 4 → ℝ,
          p ∈ L.toSet ∧ q ∈ L.toSet ∧
          (∀ k ∈ D2.M, DR L k p = if k = m.1 then (C : ℝ) else 0) ∧
          (∀ k ∈ D2.M, DR L k q = if k = m.1 then (C : ℝ) else 0) ∧
          DR L g p = 0 ∧ DR L g q = 0 ∧
          pairing (toReal (rot90 n)) (D2.proj2R L p) < pairing (toReal (rot90 n)) (D2.proj2R L q) := by
        intro m
        obtain ⟨rg, hrg⟩ := D2.mem_pureRay_of_not_missed m.2 hgM (by rw [hIempty]; simp)
        obtain ⟨X0, Y0, hX0, hY0, hmX0, hmY0, hgX0, hgY0, hne0⟩ := D2.pureEdgePts L m.2 rg
        rw [hrg] at hgX0 hgY0
        have heq_n : pairing (toReal n) (D2.proj2R L X0) = pairing (toReal n) (D2.proj2R L Y0) := by
          let aPure : F.RayIdx → ℤ := fun k => if k = m.1 then C else 0
          have hXl : D2.lift2R L (fun k => (aPure k : ℝ)) (D2.proj2R L X0) = X0 :=
            D2.lift2R_proj2R L (fun k => (aPure k : ℝ)) X0 fun k hk => by
              rw [hmX0 k hk]; dsimp [aPure]; split_ifs <;> simp [C]
          have hYl : D2.lift2R L (fun k => (aPure k : ℝ)) (D2.proj2R L Y0) = Y0 :=
            D2.lift2R_proj2R L (fun k => (aPure k : ℝ)) Y0 fun k hk => by
              rw [hmY0 k hk]; dsimp [aPure]; split_ifs <;> simp [C]
          rw [← hXl, D2.DR_lift2R] at hgX0
          rw [← hYl, D2.DR_lift2R] at hgY0
          dsimp only [n]; linarith
        obtain ⟨uP, uQ, hor, hlt_rot⟩ := orient_pair_rot90 hn_ne hne0 heq_n
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨X0, Y0, hX0, hY0, hmX0, hmY0, hgX0, hgY0, hlt_rot⟩
        · exact ⟨Y0, X0, hY0, hX0, hmY0, hmX0, hgY0, hgX0, hlt_rot⟩
      let pM (m : D2.M) := Classical.choose (hpure_pair m)
      let qM (m : D2.M) := Classical.choose (Classical.choose_spec (hpure_pair m))
      have hpqM (m : D2.M) := Classical.choose_spec (Classical.choose_spec (hpure_pair m))
      let w : D2.M → ℝ := fun m => (a m.1 : ℝ) / (C : ℝ)
      have hw0 : ∀ m, 0 ≤ w m := fun m => div_nonneg (by exact_mod_cast ha0 m.1 m.2) (le_of_lt hCpos)
      have hsum_aM : ∑ m : D2.M, (a m.1 : ℝ) = (C : ℝ) := by
        rw [Finset.sum_coe_sort D2.M (fun m => (a m : ℝ)), ← Int.cast_sum, hasum]
      have hw1 : ∑ m : D2.M, w m = 1 := by
        change ∑ m : D2.M, (a m.1 : ℝ) / (C : ℝ) = 1
        rw [← Finset.sum_div, hsum_aM, div_self (ne_of_gt hCpos)]
      let X4 : Fin 4 → ℝ := ∑ m : D2.M, w m • pM m
      let Y4 : Fin 4 → ℝ := ∑ m : D2.M, w m • qM m
      have hX4 : X4 ∈ L.toSet := L.convex_toSet.sum_mem (fun m _ => hw0 m) hw1 fun m _ => (hpqM m).1
      have hY4 : Y4 ∈ L.toSet := L.convex_toSet.sum_mem (fun m _ => hw0 m) hw1 fun m _ => (hpqM m).2.1
      have hmass_p : ∀ (pts : D2.M → Fin 4 → ℝ),
          (∀ (m : D2.M) (k : F.RayIdx), k ∈ D2.M → DR L k (pts m) = if k = m.1 then (C : ℝ) else 0) →
          ∀ k ∈ D2.M, DR L k (∑ m : D2.M, w m • pts m) = (a k : ℝ) := by
        intro pts hpts k hk
        rw [DR_sum_convex Finset.univ L k w hw1, Finset.sum_eq_single (⟨k, hk⟩ : D2.M)]
        · rw [hpts ⟨k, hk⟩ k hk]; simp only [↓reduceIte]; dsimp [w]; exact div_mul_cancel₀ _ (ne_of_gt hCpos)
        · intro m _ hne
          have hkm : k ≠ m.1 := fun h => hne (Subtype.ext h.symm)
          rw [hpts m k hk]; simp [hkm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hgX : DR L g X4 = 0 := by
        rw [DR_sum_convex Finset.univ L g w hw1]
        exact Finset.sum_eq_zero fun m _ => by rw [(hpqM m).2.2.2.2.1, mul_zero]
      have hgY : DR L g Y4 = 0 := by
        rw [DR_sum_convex Finset.univ L g w hw1]
        exact Finset.sum_eq_zero fun m _ => by rw [(hpqM m).2.2.2.2.2.1, mul_zero]
      have hne : D2.proj2R L X4 ≠ D2.proj2R L Y4 := by
        intro heq
        have hex_m0 : ∃ m0 : D2.M, (0 : ℝ) < (a m0.1 : ℝ) := by
          by_contra hno; push Not at hno
          have : (C : ℝ) ≤ 0 := by rw [← hsum_aM]; exact Finset.sum_nonpos fun m _ => hno m
          linarith
        obtain ⟨m0, hm0_pos⟩ := hex_m0
        have hlt_rot : pairing (toReal (rot90 n)) (D2.proj2R L X4) <
            pairing (toReal (rot90 n)) (D2.proj2R L Y4) := by
          rw [D2.pairing_proj2R_sum_convex Finset.univ L _ w hw1 pM,
              D2.pairing_proj2R_sum_convex Finset.univ L _ w hw1 qM]
          refine Finset.sum_lt_sum
            (fun m _ => mul_le_mul_of_nonneg_left (le_of_lt (hpqM m).2.2.2.2.2.2) (hw0 m))
            ⟨m0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hpqM m0).2.2.2.2.2.2 (div_pos hm0_pos hCpos)⟩
        rw [heq] at hlt_rot; exact lt_irrefl _ hlt_rot
      have hH_eq : D2.fiberH L a (Sum.inl c) = D2.baseH2 L a g := by
        simp only [fiberH]; change D2.baseH2 L a g - D2.fiberGap L a g = _
        dsimp only [fiberGap]; simp only [hIne, ↓reduceIte, sub_zero]
      exact hproj_ok X4 Y4 hX4 hY4
        (hmass_p pM fun m => (hpqM m).2.2.1) (hmass_p qM fun m => (hpqM m).2.2.2.1) hne
        (by rw [hH_eq]; exact htight_of_DR0 g X4 (hmass_p pM fun m => (hpqM m).2.2.1) hgX)
        (by rw [hH_eq]; exact htight_of_DR0 g Y4 (hmass_p qM fun m => (hpqM m).2.2.2.1) hgY)
  · -- Active cut ray `Sum.inr ⟨σ, hσ⟩`: extra ray `g` with `a_I < fiberBL L g`!
    obtain ⟨g, hg_at, hlt⟩ := (D2.fiberCut_eq_true_iff L a σ).mp hσ
    obtain ⟨X4, Y4, hX4, hY4, hmX4, hmY4, hgX, hgY, hne⟩ :=
      D2.fiber_pos_edge_of_lt_BL L a ha0 hasum hg_at.1.1 hg_at.1.2.1 hlt
    have hH_eq := D2.fiberH_inr_eq L a σ hσ hg_at
    exact hproj_ok X4 Y4 hX4 hY4 hmX4 hmY4 hne
      (by rw [hH_eq]
          change pairing (toReal (D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
            D2.commonFan0.ray (D2.commonFan0.coneRays σ 1))) _ = _
          rw [← hg_at.2.2]; exact htight_of_DR0 g X4 hmX4 hgX)
      (by rw [hH_eq]
          change pairing (toReal (D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
            D2.commonFan0.ray (D2.commonFan0.coneRays σ 1))) _ = _
          rw [← hg_at.2.2]; exact htight_of_DR0 g Y4 hmY4 hgY)

/-- Any integral fiber `L_a` realized as an `OptionalInsertPolygon D2.commonFan0`. -/
def fiberPolygon (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (ha0 : ∀ m ∈ D2.M, 0 ≤ a m) (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m) :
    OptionalInsertPolygon D2.commonFan0 where
  cut := D2.fiberCut L a
  poly := smoothPolytope2D_of_positive_edges
    (subdivideFan_noRayInCone2D D2.commonFan0_noRayInCone2D D2.commonFan0_cone_unique (D2.fiberCut L a))
    (D2.fiberH L a)
    (D2.fiberH_positive_edges L a ha0 hasum)

lemma mem_fiberPolygon_iff (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (ha0 : ∀ m ∈ D2.M, 0 ≤ a m) (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m)
    (u : Fin 2 → ℝ) :
    u ∈ (D2.fiberPolygon L a ha0 hasum).toSet ↔
      D2.lift2R L (fun m => (a m : ℝ)) u ∈ L.toSet :=
  (D2.mem_fiberPoly_iff L a ha0 hasum u).symm

/-- Unified formula for `liftH` of `fiberPolygon` on ANY finer subdivision `cut' ≥ fiberCut L a`,
    holding identically whether `fiberCut L a σ` is `true` or `false`! -/
lemma fiberPolygon_liftH_inr (L : SmoothPolytopeD F) (a : F.RayIdx → ℤ)
    (ha0 : ∀ m ∈ D2.M, 0 ≤ a m) (hasum : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, L.h m)
    (cut' : D2.commonFan0.ConeIdx → Bool)
    (hle : ∀ σ, (D2.fiberPolygon L a ha0 hasum).cut σ = true → cut' σ = true)
    (σ : D2.commonFan0.ConeIdx) (hσ' : cut' σ = true)
    {g : F.RayIdx} (hg_at : D2.HasExtraAt σ g) :
    (D2.fiberPolygon L a ha0 hasum).liftH cut' hle (Sum.inr ⟨σ, hσ'⟩) =
      D2.baseH2 L a g - D2.fiberGap L a g := by
  simp only [OptionalInsertPolygon.liftH]
  split_ifs with hcut
  · change D2.fiberH L a (Sum.inr ⟨σ, hcut⟩) = _
    rw [D2.fiberH_inr_eq L a σ hcut hg_at]
    have hlt : ∑ i ∈ missedPure D2.M D2.P g, a i < D2.fiberBL L g := by
      obtain ⟨g0, hg0, hlt0⟩ := (D2.fiberCut_eq_true_iff L a σ).mp hcut
      rwa [D2.hasExtraAt_unique_ray hg0 hg_at] at hlt0
    dsimp only [fiberGap]
    simp only [hg_at.1.2.1, ↓reduceIte]
    omega
  · have hge : D2.fiberBL L g ≤ ∑ i ∈ missedPure D2.M D2.P g, a i := by
      by_contra hlt; push Not at hlt
      exact hcut ((D2.fiberCut_eq_true_iff L a σ).mpr ⟨g, hg_at, hlt⟩)
    let c0 := D2.commonFan0.coneRays σ 0
    let c1 := D2.commonFan0.coneRays σ 1
    have hne01 : c0.1.1 ≠ c1.1.1 := fun heq =>
      (pairOfCardTwo_spec σ.2.1).1 (Subtype.ext (Subtype.ext heq))
    have hI0_empty : missedPure D2.M D2.P c0.1.1 = ∅ := by
      have hc0R : c0.1.1 ∈ D2.identR g := by rw [← hg_at.2.1]; simp [c0]
      exact (D2.identR_spec hg_at.1.1 hg_at.1.2.1).2.2.2.2.2.2.2.2.2.2 (by rw [hg_at.1.2.2]) c0.1.1 hc0R
    have hI1_empty : missedPure D2.M D2.P c1.1.1 = ∅ := by
      have hc1R : c1.1.1 ∈ D2.identR g := by rw [← hg_at.2.1]; simp [c1]
      exact (D2.identR_spec hg_at.1.1 hg_at.1.2.1).2.2.2.2.2.2.2.2.2.2 (by rw [hg_at.1.2.2]) c1.1.1 hc1R
    have h0 : (D2.fiberPolygon L a ha0 hasum).hOrig c0 = D2.baseH2 L a c0.1.1 := by
      change D2.baseH2 L a c0.1.1 - D2.fiberGap L a c0.1.1 = _
      dsimp only [fiberGap]; rw [hI0_empty]; simp
    have h1 : (D2.fiberPolygon L a ha0 hasum).hOrig c1 = D2.baseH2 L a c1.1.1 := by
      change D2.baseH2 L a c1.1.1 - D2.fiberGap L a c1.1.1 = _
      dsimp only [fiberGap]; rw [hI1_empty]; simp
    have hbid := D2.baseH2_facet_id L a hasum hg_at.1.1 hg_at.1.2.1
    rw [← hg_at.2.1, Finset.sum_pair hne01] at hbid
    change (D2.fiberPolygon L a ha0 hasum).hOrig c0 + (D2.fiberPolygon L a ha0 hasum).hOrig c1 = _
    rw [h0, h1]
    dsimp only [fiberGap]
    simp only [hg_at.1.2.1, ↓reduceIte]
    omega

/-! #### Section 5E: `narrow_fiber_dim_two` — Reduction to `Oda4D.planar` -/

/-- **Appendix A.3 (`f = 2`, `|M| = 3`, `s = 2`):**
    Split `Z = a + b`, represent the integral fibers `P_a, Q_b` as `OptionalInsertPolygon D2.commonFan0`,
    verify `uZ ∈ P_a + Q_b`, apply `Oda4D.planar`, and lift the lattice split back to `ℤ⁴`. -/
theorem narrow_fiber_dim_two {z : Fin 4 → ℤ} (hz : InP (D2.P.add D2.Q) z)
    (hz_int : ∀ r : F.RayIdx, 1 ≤ D (D2.P.add D2.Q) r z) :
    Split D2.P D2.Q z := by
  obtain ⟨a, b, ha0, hb0, hab, hasum, hbsum⟩ :=
    split_mass_vec D2.hsum D2.M_nonempty D2.hpure hz
  have hasumP : ∑ m ∈ D2.M, a m = ∑ m ∈ D2.M, D2.P.h m := by
    rw [hasum, sum_h_eq_two D2.hsum]
  let U : OptionalInsertPolygon D2.commonFan0 := D2.fiberPolygon D2.P a ha0 hasumP
  let V : OptionalInsertPolygon D2.commonFan0 := D2.fiberPolygon D2.Q b hb0 hbsum
  let uZ : Fin 2 → ℤ := D2.proj2 (D2.P.add D2.Q) z
  have hz_lift : D2.lift2 (D2.P.add D2.Q) (fun m => a m + b m) uZ = z := by
    conv_rhs => rw [← D2.lift2_proj2 (D2.P.add D2.Q) z]
    dsimp only [lift2, uZ]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hab _ (D2.jM_mem i)]
  have hpair_uZ : ∀ g : F.RayIdx,
      intPairing (D2.kerRay g) uZ =
        D2.baseH2 D2.P a g + D2.baseH2 D2.Q b g - D (D2.P.add D2.Q) g z := fun g => by
    have hD := D2.D_lift2 (D2.P.add D2.Q) (fun m => a m + b m) uZ g
    rw [hz_lift, D2.baseH2_add] at hD
    omega
  have hgap_le : ∀ g : F.RayIdx, g ∉ D2.M →
      D2.fiberGap D2.P a g + D2.fiberGap D2.Q b g ≤ D (D2.P.add D2.Q) g z := by
    intro g hgM
    by_cases hIne : (missedPure D2.M D2.P g).Nonempty
    · have hsp := D2.identR_spec hgM hIne
      have hgle := gap_sum_le_D_interior hz_int a b ha0 hasum hab hsp.2.2.1
        hsp.2.2.2.2.2.2.1 (hsp.2.2.2.2.2.1 (D2.P.add D2.Q) z)
      dsimp only [fiberGap, fiberBL]
      simp only [hIne, ↓reduceIte, hsp.2.2.2.2.2.2.1]
      exact hgle
    · dsimp only [fiberGap]; simp only [hIne, ↓reduceIte]; have := hz_int g; omega
  have huZ_sum : toReal uZ ∈ (OptionalInsertPolygon.sumPolytope U V).toSet := by
    intro r
    rw [pairing_toReal]
    suffices hint : intPairing ((OptionalInsertPolygon.commonFan U V).ray r) uZ ≤
        (OptionalInsertPolygon.sumPolytope U V).h r by exact_mod_cast hint
    rcases r with c | ⟨σ, hσ⟩
    · change intPairing (D2.kerRay c.1.1) uZ ≤
        (D2.baseH2 D2.P a c.1.1 - D2.fiberGap D2.P a c.1.1) +
        (D2.baseH2 D2.Q b c.1.1 - D2.fiberGap D2.Q b c.1.1)
      rw [hpair_uZ c.1.1]
      have := hgap_le c.1.1 c.1.2.1
      omega
    · have hUV : U.cut σ = true ∨ V.cut σ = true := by
        simpa [OptionalInsertPolygon.commonCut, Bool.or_eq_true] using hσ
      have hex_g : ∃ g : F.RayIdx, D2.HasExtraAt σ g := by
        rcases hUV with hU | hV
        · obtain ⟨g, hg, _⟩ := (D2.fiberCut_eq_true_iff D2.P a σ).mp hU; exact ⟨g, hg⟩
        · obtain ⟨g, hg, _⟩ := (D2.fiberCut_eq_true_iff D2.Q b σ).mp hV; exact ⟨g, hg⟩
      obtain ⟨g, hg_at⟩ := hex_g
      change intPairing (D2.commonFan0.ray (D2.commonFan0.coneRays σ 0) +
          D2.commonFan0.ray (D2.commonFan0.coneRays σ 1)) uZ ≤
        U.liftH (OptionalInsertPolygon.commonCut U V) (OptionalInsertPolygon.cut_le_commonCut_left U V) (Sum.inr ⟨σ, hσ⟩) +
        V.liftH (OptionalInsertPolygon.commonCut U V) (OptionalInsertPolygon.cut_le_commonCut_right U V) (Sum.inr ⟨σ, hσ⟩)
      rw [← hg_at.2.2, hpair_uZ g,
          D2.fiberPolygon_liftH_inr D2.P a ha0 hasumP _ _ σ hσ hg_at,
          D2.fiberPolygon_liftH_inr D2.Q b hb0 hbsum _ _ σ hσ hg_at]
      have := hgap_le g hg_at.1.1
      omega
  rw [OptionalInsertPolygon.sumPolytope_toSet U V] at huZ_sum
  obtain ⟨uP, uQ, huP, huQ, huPQ⟩ := (Oda4D.planar U V uZ).mp huZ_sum
  let p : Fin 4 → ℤ := D2.lift2 D2.P a uP
  let q : Fin 4 → ℤ := D2.lift2 D2.Q b uQ
  refine ⟨p, q, ?_, ?_, ?_⟩
  · apply inP_iff.mpr
    rw [D2.toReal_lift2]
    exact (D2.mem_fiberPolygon_iff D2.P a ha0 hasumP (toReal uP)).mp huP
  · apply inP_iff.mpr
    rw [D2.toReal_lift2]
    exact (D2.mem_fiberPolygon_iff D2.Q b hb0 hbsum (toReal uQ)).mp huQ
  · dsimp only [p, q]
    rw [D2.lift2_add, huPQ, hz_lift]

end Narrow2DData

end FiberDimTwo

/-! ### 6. Master Theorems — Proposition 4.1(1) (`narrow_sum_two_split_4d`) -/

/-- **Proposition 4.1(1) (`narrow_sum_two_split_4d`):**
    If at least `3` distinct primitive facet slacks on `P` sum identically to `2`
    (`NarrowSumTwo P`), then every lattice point `z ∈ (P + Q) ∩ ℤ⁴` splits as `p + q`
    with `p ∈ P ∩ ℤ⁴` and `q ∈ Q ∩ ℤ⁴`. -/
theorem narrow_sum_two_split_4d {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hz : InP (P.add Q) z)
    (hM : ∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D P r x = 2) :
    Split P Q z := by
  by_cases hbd : ∃ r : F.RayIdx, D (P.add Q) r z = 0
  · obtain ⟨r, hr⟩ := hbd
    exact depth_zero_split_4d P Q r z hz hr
  push Not at hbd
  have hz_int : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z := fun r => by
    have := hz r; have := hbd r; omega
  obtain ⟨M, hcard3, hsum⟩ := hM
  by_cases hthin : ∃ m ∈ M, ¬ Reaches4D P m
  · obtain ⟨m, _, hnot⟩ := hthin
    exact two_planes_split_4d P Q P m (twoPlanes4D_of_thin m hnot) z hz
  push Not at hthin
  have hpure : ∀ m ∈ M, ∃ σ : F.ConeIdx, D P m (P.vertex σ) = 2 := fun m hm =>
    exists_pure_of_reaches hsum hm (hthin m hm)
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hcard5 : M.card ≤ 5 := mass_card_le_five hsum hMne hpure
  obtain ⟨m0, hm0⟩ := hMne
  rcases (show M.card = 3 ∨ M.card = 4 ∨ M.card = 5 by omega) with h3 | h4 | h5
  · obtain ⟨σ0, hσ0⟩ := hpure m0 hm0
    let D2 : Narrow2DData F := ⟨P, Q, M, hsum, h3, hpure, m0, hm0, σ0, hσ0⟩
    exact D2.narrow_fiber_dim_two hz hz_int
  · exact narrow_fiber_dim_one hsum h4 hpure hz hz_int
  · exact two_planes_split_4d P Q P m0 (twoPlanes4D_of_card_five hsum h5 hpure hm0) z hz

/-- Symmetric version of Proposition 4.1(1) when `Q` carries the sum-`2` mass set. -/
theorem narrow_sum_two_split_4d_right {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hz : InP (P.add Q) z)
    (hM : ∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D Q r x = 2) :
    Split P Q z := by
  have hz' : InP (Q.add P) z := fun r => by
    have h := hz r
    simp only [D, SmoothPolytopeD.add] at h ⊢
    omega
  exact (narrow_sum_two_split_4d Q P z hz' hM).flip

/-- **Appendix A.1 trigger combined with Proposition 4.1(1):**
    If `P` has a width-`2` facet whose opposite face has codimension `≥ 2`, then every
    `z ∈ (P + Q) ∩ ℤ⁴` splits. -/
theorem width_two_codim_ge_two_split_4d {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hz : InP (P.add Q) z)
    (r0 : F.RayIdx)
    (hmax : ∀ σ : F.ConeIdx, D P r0 (P.vertex σ) ≤ 2)
    (hreach : ∃ σ : F.ConeIdx, D P r0 (P.vertex σ) = 2)
    (hcodim : ∃ r1 r2 : F.RayIdx, r1 ≠ r2 ∧
      ∀ σ : F.ConeIdx, D P r0 (P.vertex σ) = 2 →
        D P r1 (P.vertex σ) = 0 ∧ D P r2 (P.vertex σ) = 0) :
    Split P Q z :=
  narrow_sum_two_split_4d P Q z hz
    (narrow_sum_two_of_width_two_codim_ge_two P r0 hmax hreach hcodim)

end Oda4D
