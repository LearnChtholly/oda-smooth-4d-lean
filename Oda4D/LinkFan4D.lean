/-
  Oda4D/LinkFan4D.lean
  3D link fan construction at any ray of a complete smooth 4D fan `F : SmoothFanD 4`,
  lifting/projecting height-`k` 3-polytope sections, boundary (`depth_zero_split_4d`),
  smooth-slab (`smooth_slab_split_4d`), parallel-ends (`parallel_ends_split_4d`), and
  two-level facet (`TwoPlanes4D`, `two_planes_split_4d`, `Reaches4D`, `twoPlanes4D_of_thin`)
  reductions — directly calling the 3D theorem `CommonFan.oda_equal_smooth_normal_fan`.
-/
import Oda4D.Defs
import CommonFan.Main

noncomputable section

open scoped BigOperators Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  mem_convexHull_range_iff_exists_weights)

/-! ### 1. `Fin 4 → Fin 3` indexing and basic linear-algebra helpers -/

/-- The three indices of `Fin 4` distinct from `j`, in increasing order. -/
def otherThree (j : Fin 4) (k : Fin 3) : Fin 4 :=
  j.succAbove k

lemma otherThree_ne (j : Fin 4) (k : Fin 3) : otherThree j k ≠ j :=
  Fin.succAbove_ne j k

lemma otherThree_injective (j : Fin 4) : Function.Injective (otherThree j) :=
  Fin.succAbove_right_injective

lemma otherThree_exhaust (j x : Fin 4) : x = j ∨ ∃ k : Fin 3, otherThree j k = x := by
  by_cases h : x = j
  · exact Or.inl h
  · exact Or.inr (Fin.exists_succAbove_eq h)

lemma sum_univ_otherThree {M : Type*} [AddCommMonoid M] (j : Fin 4) (f : Fin 4 → M) :
    ∑ x : Fin 4, f x = f j + ∑ k : Fin 3, f (otherThree j k) :=
  Fin.sum_univ_succAbove f j

/-- Permutation of `Fin 4` sending `0 ↦ j` and `k.succ ↦ otherThree j k`. -/
private def insertZeroPerm (j : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (Fin.cases j (otherThree j)) <| by
    refine Finite.injective_iff_bijective.mp ?_
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab.symm (otherThree_ne j b')
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero, Fin.cases_succ] at hab
        exact absurd hab (otherThree_ne j a')
      | succ b' =>
        simp only [Fin.cases_succ] at hab
        exact congrArg Fin.succ (otherThree_injective j hab)

@[simp] private lemma insertZeroPerm_zero (j : Fin 4) : insertZeroPerm j 0 = j := rfl

@[simp] private lemma insertZeroPerm_succ (j : Fin 4) (k : Fin 3) :
    insertZeroPerm j k.succ = otherThree j k := rfl

private lemma abs_det_submatrix_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℤ) :
    |(M.submatrix σ id).det| = |M.det| := by
  rw [Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma intPairing_neg_left {d : ℕ} (u x : Fin d → ℤ) :
    intPairing (-u) x = -intPairing u x := by
  simp [intPairing, Finset.sum_neg_distrib]

private lemma isPrimitive3_of_unimod_row (M : Matrix (Fin 3) (Fin 3) ℤ) (hM : |M.det| = 1)
    (j : Fin 3) : CommonFan.IsPrimitive3 (fun k => M j k) := by
  unfold CommonFan.IsPrimitive3
  set d : ℕ := Int.gcd (M j 0) (Int.gcd (M j 1) (M j 2))
  have hd0 : (d : ℤ) ∣ M j 0 := Int.gcd_dvd_left _ _
  have hd12 : (d : ℤ) ∣ (Int.gcd (M j 1) (M j 2) : ℤ) := Int.gcd_dvd_right _ _
  have hd1 : (d : ℤ) ∣ M j 1 := hd12.trans (Int.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ M j 2 := hd12.trans (Int.gcd_dvd_right _ _)
  have hdk : ∀ k : Fin 3, (d : ℤ) ∣ M j k := fun k => by
    fin_cases k
    · exact hd0
    · exact hd1
    · exact hd2
  have hmul := CommonFan.mul_unimodInv3 hM
  have hjj := congrFun (congrFun hmul j) j
  simp only [Matrix.mul_apply, Matrix.one_apply, ite_true] at hjj
  have hd_one : (d : ℤ) ∣ (1 : ℕ) := by
    rw [Nat.cast_one, ← hjj]
    exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hdk k) _
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_one)

private lemma vec_eq_neg_unimodInv3_col (M : Matrix (Fin 3) (Fin 3) ℤ) (hM : |M.det| = 1)
    (j : Fin 3) (v : Fin 3 → ℤ)
    (hrow : ∀ a : Fin 3, ∑ b : Fin 3, M a b * v b = if a = j then -1 else 0) :
    v = fun k => -(CommonFan.unimodInv3 M k j) := by
  have hmul := CommonFan.unimodInv3_mul hM
  ext k
  calc v k = ∑ b : Fin 3, (if k = b then (1 : ℤ) else 0) * v b := by simp
    _ = ∑ b : Fin 3, (∑ a : Fin 3, CommonFan.unimodInv3 M k a * M a b) * v b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hkb := congrFun (congrFun hmul k) b
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * v b) hkb.symm
    _ = ∑ a : Fin 3, CommonFan.unimodInv3 M k a * (∑ b : Fin 3, M a b * v b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, CommonFan.unimodInv3 M k a * (if a = j then -1 else 0) :=
          Finset.sum_congr rfl fun a _ => by rw [hrow a]
    _ = -(CommonFan.unimodInv3 M k j) := by simp

/-! ### 2. The 3D Link Fan `linkFan3` at a ray `i0` of `F : SmoothFanD 4` -/

/-- Given a ray `i0` of a complete smooth 4D fan `F` and a witness cone `σ0` containing `i0`
    (together with a smooth polytope `P` on `F`), construct the induced complete smooth 3D
    link fan `linkFan3 P i0 σ0 j0 hσ0 : CommonFan.SmoothFan`. -/
def linkFan3 {F : SmoothFanD 4} (P : SmoothPolytopeD F) (i0 : F.RayIdx)
    (σ0 : F.ConeIdx) (j0 : Fin 4) (hσ0 : F.coneRays σ0 j0 = i0) : CommonFan.SmoothFan :=
  let ConeIdx3 := { σ : F.ConeIdx // ∃ j : Fin 4, F.coneRays σ j = i0 }
  let RayIdx3 := { r : F.RayIdx // r ≠ i0 ∧ ∃ σ : ConeIdx3, ∃ l : Fin 4, F.coneRays σ.1 l = r }
  let idxOf (σ : ConeIdx3) : Fin 4 := Classical.choose σ.2
  have hidxOf : ∀ σ : ConeIdx3, F.coneRays σ.1 (idxOf σ) = i0 :=
    fun σ => Classical.choose_spec σ.2
  let idx3 (σ : ConeIdx3) (k : Fin 3) : Fin 4 := otherThree (idxOf σ) k
  have hidx3_ne : ∀ (σ : ConeIdx3) (k : Fin 3), idx3 σ k ≠ idxOf σ :=
    fun σ k => otherThree_ne (idxOf σ) k
  have hidx3_inj : ∀ (σ : ConeIdx3), Function.Injective (idx3 σ) :=
    fun σ => otherThree_injective (idxOf σ)
  let rayFn : RayIdx3 → (Fin 3 → ℤ) :=
    fun r k => intPairing (F.ray r.1) (F.edgeStep σ0 (otherThree j0 k))
  let coneRaysFn : ConeIdx3 → Fin 3 → RayIdx3 := fun σ k =>
    ⟨F.coneRays σ.1 (idx3 σ k),
      ⟨fun heq => hidx3_ne σ k (F.coneRays_injective σ.1 (heq.trans (hidxOf σ).symm)),
       σ, idx3 σ k, rfl⟩⟩
  have hcone_unimod : ∀ σ : ConeIdx3,
      |(Matrix.of (fun a b => rayFn (coneRaysFn σ a) b)).det| = 1 := fun σ => by
    let ji := idxOf σ
    let R : Matrix (Fin 4) (Fin 4) ℤ := (F.coneMatrix σ.1).submatrix (insertZeroPerm ji) id
    let Emat : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun r c => F.edgeStep σ0 r c)
    let E : Matrix (Fin 4) (Fin 4) ℤ := (Emat.submatrix (insertZeroPerm j0) id)ᵀ
    have hR_det : |R.det| = 1 := by
      rw [abs_det_submatrix_perm]; exact F.cone_unimod σ.1
    have hE_det : |E.det| = 1 := by
      rw [Matrix.det_transpose, abs_det_submatrix_perm, F.edgeBasis_unimod σ0]
    have hRE_det : |(R * E).det| = 1 := by
      rw [Matrix.det_mul, abs_mul, hR_det, hE_det, one_mul]
    have hRE00 : (R * E) 0 0 = -1 := by
      change ∑ m : Fin 4, F.ray (F.coneRays σ.1 ji) m * F.edgeStep σ0 j0 m = -1
      change intPairing (F.ray (F.coneRays σ.1 ji)) (F.edgeStep σ0 j0) = -1
      rw [hidxOf σ, ← hσ0]
      simpa using F.intPairing_coneRay_edgeStep σ0 j0 j0
    have hRE0s : ∀ k : Fin 3, (R * E) 0 k.succ = 0 := fun k => by
      change intPairing (F.ray (F.coneRays σ.1 ji)) (F.edgeStep σ0 (otherThree j0 k)) = 0
      rw [hidxOf σ, ← hσ0]
      simpa [(otherThree_ne j0 k).symm] using F.intPairing_coneRay_edgeStep σ0 j0 (otherThree j0 k)
    have hsub : (R * E).submatrix Fin.succ (0 : Fin 4).succAbove
        = Matrix.of (fun a b : Fin 3 => rayFn (coneRaysFn σ a) b) := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, R, E, Emat, SmoothFanD.coneMatrix, insertZeroPerm_succ, id_eq,
        rayFn, coneRaysFn, idx3, ji, intPairing]
    have hdet_eq : (R * E).det = -((Matrix.of (fun a b : Fin 3 => rayFn (coneRaysFn σ a) b)).det) := by
      rw [Matrix.det_succ_row_zero (R * E), Fin.sum_univ_succ]
      have htail : ∑ k : Fin 3, (-1 : ℤ) ^ (k.succ : ℕ) * (R * E) 0 k.succ *
          ((R * E).submatrix Fin.succ k.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hRE0s k, mul_zero, zero_mul]
      rw [htail, add_zero, hsub, hRE00]
      simp
    rw [hdet_eq, abs_neg] at hRE_det
    exact hRE_det
  have hray_in_cone : ∀ r : RayIdx3, ∃ σ : ConeIdx3, ∃ k : Fin 3, coneRaysFn σ k = r := fun r => by
    obtain ⟨σ, l, hl⟩ := r.2.2
    rcases otherThree_exhaust (idxOf σ) l with rfl | ⟨k, hk⟩
    · exact (r.2.1 (hl.symm.trans (hidxOf σ))).elim
    · exact ⟨σ, k, Subtype.ext (by simp [coneRaysFn, idx3, hk, hl])⟩
  have hray_primitive : ∀ r : RayIdx3, CommonFan.IsPrimitive3 (rayFn r) := fun r => by
    obtain ⟨σ, j, hj⟩ := hray_in_cone r
    have hprim := isPrimitive3_of_unimod_row
      (Matrix.of (fun a b => rayFn (coneRaysFn σ a) b)) (hcone_unimod σ) j
    simpa [hj] using hprim
  let adjFn : ConeIdx3 → Fin 3 → ConeIdx3 := fun σ j =>
    ⟨F.adj σ.1 (idx3 σ j), by
      obtain ⟨m, hm⟩ := F.adj_shares σ.1 (idx3 σ j) (idxOf σ) (hidx3_ne σ j).symm
      exact ⟨m, hm.trans (hidxOf σ)⟩⟩
  { RayIdx := RayIdx3
    ConeIdx := ConeIdx3
    rayFintype := Subtype.fintype _
    coneFintype := Subtype.fintype _
    rayDecEq := inferInstance
    coneDecEq := inferInstance
    coneNonempty := ⟨⟨σ0, j0, hσ0⟩⟩
    ray := rayFn
    ray_primitive := hray_primitive
    coneRays := coneRaysFn
    cone_unimod := hcone_unimod
    complete := fun w3 => by
      let w_lift : Fin 4 → ℝ :=
        ∑ k : Fin 3, (-w3 k) • toReal (F.ray (F.coneRays σ0 (otherThree j0 k)))
      let M : ℝ := 1 + ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))|
      have hM_pos : 0 < M := by
        have hsum : 0 ≤ ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp [M]; linarith
      let W : Fin 4 → ℝ := M • toReal (F.ray i0) + w_lift
      obtain ⟨σ, c, hc_nonneg, hW_eq⟩ := F.complete W
      have hσ_has_i0 : ∃ j : Fin 4, F.coneRays σ j = i0 := by
        by_contra hnot
        push Not at hnot
        have hd_pos : 1 ≤ P.h i0 - intPairing (F.ray i0) (P.vertex σ) := by
          have := P.vertex_strict σ i0 hnot; omega
        have hle0 : pairing W (toReal (P.vertex σ0) - toReal (P.vertex σ)) ≤ 0 := by
          rw [hW_eq, pairing_sum_left]
          refine Finset.sum_nonpos fun j _ => ?_
          rw [pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ j]
          have hle : (intPairing (F.ray (F.coneRays σ j)) (P.vertex σ0) : ℝ)
              ≤ (P.h (F.coneRays σ j) : ℝ) := by
            exact_mod_cast P.vertex_le σ0 (F.coneRays σ j)
          exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg j) (by linarith)
        have hgt0 : 0 < pairing W (toReal (P.vertex σ0) - toReal (P.vertex σ)) := by
          dsimp [W]
          rw [pairing_add_left, pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal,
              ← hσ0, P.vertex_tight σ0 j0, hσ0]
          have hd_r : (1 : ℝ) ≤ (P.h i0 : ℝ) - (intPairing (F.ray i0) (P.vertex σ) : ℝ) := by
            exact_mod_cast hd_pos
          have habs_le : |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex σ))| ≤ M - 1 := by
            have hle_sum := Finset.single_le_sum
              (f := fun ρ : F.ConeIdx => |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
            dsimp [M]; linarith
          have hneg_le := neg_abs_le (pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex σ)))
          nlinarith
        linarith
      let σ3 : ConeIdx3 := ⟨σ, hσ_has_i0⟩
      let ji := idxOf σ3
      refine ⟨σ3, fun k => c (idx3 σ3 k), fun k => hc_nonneg (idx3 σ3 k), ?_⟩
      have hpair_W : ∀ m : Fin 3, pairing W (toReal (F.edgeStep σ0 (otherThree j0 m))) = w3 m := by
        intro m
        dsimp [W, w_lift]
        rw [pairing_add_left, pairing_smul_left, pairing_sum_left, pairing_toReal]
        have hi0_pair : intPairing (F.ray i0) (F.edgeStep σ0 (otherThree j0 m)) = 0 := by
          rw [← hσ0]
          simpa [(otherThree_ne j0 m).symm] using F.intPairing_coneRay_edgeStep σ0 j0 (otherThree j0 m)
        rw [hi0_pair, Int.cast_zero, mul_zero, zero_add]
        have hterm : ∀ k : Fin 3,
            pairing ((-w3 k) • toReal (F.ray (F.coneRays σ0 (otherThree j0 k))))
              (toReal (F.edgeStep σ0 (otherThree j0 m))) = if k = m then w3 m else 0 := by
          intro k
          rw [pairing_smul_left, pairing_toReal, F.intPairing_coneRay_edgeStep]
          by_cases hkm : k = m
          · subst hkm; simp
          · have hne : otherThree j0 k ≠ otherThree j0 m :=
              fun heq => hkm (otherThree_injective j0 heq)
            simp [hkm, hne]
        rw [Finset.sum_congr rfl fun k _ => hterm k]
        simp
      ext m
      rw [← hpair_W m, hW_eq, pairing_sum_left, sum_univ_otherThree ji]
      have hji0 : pairing (c ji • toReal (F.ray (F.coneRays σ ji)))
          (toReal (F.edgeStep σ0 (otherThree j0 m))) = 0 := by
        rw [pairing_smul_left, pairing_toReal, hidxOf σ3, ← hσ0]
        have h0 := F.intPairing_coneRay_edgeStep σ0 j0 (otherThree j0 m)
        simp [(otherThree_ne j0 m).symm] at h0
        simp [h0]
      rw [hji0, zero_add]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal, pairing_smul_left,
        pairing_toReal, rayFn, coneRaysFn, idx3, σ3, ji]
    ray_in_cone := hray_in_cone
    adj := adjFn
    adj_shares := fun σ j l hlj => by
      have hij : idx3 σ l ≠ idx3 σ j := fun heq => hlj (hidx3_inj σ heq)
      obtain ⟨m4, hm4⟩ := F.adj_shares σ.1 (idx3 σ j) (idx3 σ l) hij
      rcases otherThree_exhaust (idxOf (adjFn σ j)) m4 with rfl | ⟨m3, hm3⟩
      · exfalso
        have heq : F.coneRays σ.1 (idx3 σ l) = F.coneRays σ.1 (idxOf σ) := by
          rw [← hm4, hidxOf (adjFn σ j), hidxOf σ]
        exact hidx3_ne σ l (F.coneRays_injective σ.1 heq)
      · exact ⟨m3, Subtype.ext (by simp only [coneRaysFn, idx3, hm3]; exact hm4)⟩
    adj_not_mem := fun σ j m hm =>
      F.adj_not_mem σ.1 (idx3 σ j) (idx3 (adjFn σ j) m) (congrArg Subtype.val hm)
    adj_opp_pairing := fun σ j => by
      obtain ⟨opp4, hopp_ne, hopp_pair⟩ := F.adj_opp_pairing σ.1 (idx3 σ j)
      have hopp3_ex : ∃ opp3 : Fin 3, idx3 (adjFn σ j) opp3 = opp4 := by
        rcases otherThree_exhaust (idxOf (adjFn σ j)) opp4 with h | ⟨opp3, hopp3⟩
        · exfalso
          exact hopp_ne (idxOf σ)
            ((hidxOf σ).trans ((hidxOf (adjFn σ j)).symm.trans (congrArg _ h.symm)))
        · exact ⟨opp3, hopp3⟩
      obtain ⟨opp3, hopp3⟩ := hopp3_ex
      refine ⟨opp3, fun l hl =>
        hopp_ne (idx3 σ l) ((congrArg Subtype.val hl).trans (congrArg _ hopp3)), ?_⟩
      let v4 : Fin 4 → ℤ := F.edgeStep σ.1 (idx3 σ j)
      let v3 : Fin 3 → ℤ := fun m => -intPairing (F.ray (F.coneRays σ0 (otherThree j0 m))) v4
      have hv4_eq : v4 = ∑ m : Fin 3, v3 m • F.edgeStep σ0 (otherThree j0 m) := by
        have hexp := F.expand_in_edgeBasis σ0 v4
        rw [sum_univ_otherThree j0] at hexp
        have hv4_0 : intPairing (F.ray (F.coneRays σ0 j0)) v4 = 0 := by
          rw [hσ0, ← hidxOf σ]
          simpa [v4, (hidx3_ne σ j).symm] using
            F.intPairing_coneRay_edgeStep σ.1 (idxOf σ) (idx3 σ j)
        rw [hv4_0, neg_zero, zero_smul, zero_add] at hexp
        exact hexp
      have hpair_proj (r4 : Fin 4 → ℤ) :
          intPairing (fun m => intPairing r4 (F.edgeStep σ0 (otherThree j0 m))) v3
            = intPairing r4 v4 := by
        conv_rhs => rw [hv4_eq, intPairing_sum_right]
        change ∑ m : Fin 3, intPairing r4 (F.edgeStep σ0 (otherThree j0 m)) * v3 m
          = ∑ m : Fin 3, intPairing r4 (v3 m • F.edgeStep σ0 (otherThree j0 m))
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [intPairing_smul_right, mul_comm]
      let M3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun a b => rayFn (coneRaysFn σ a) b)
      have hv3_eq : v3 = fun k => -(CommonFan.unimodInv3 M3 k j) :=
        vec_eq_neg_unimodInv3_col M3 (hcone_unimod σ) j v3 fun a => by
          change intPairing (rayFn (coneRaysFn σ a)) v3 = _
          dsimp only [rayFn, coneRaysFn]
          rw [hpair_proj]
          have hstep := F.intPairing_coneRay_edgeStep σ.1 (idx3 σ a) (idx3 σ j)
          by_cases haj : a = j
          · subst haj; simpa [v4] using hstep
          · have hne : idx3 σ a ≠ idx3 σ j := fun heq => haj (hidx3_inj σ heq)
            simpa [v4, haj, hne] using hstep
      change intPairing (rayFn (coneRaysFn (adjFn σ j) opp3))
        (fun k => -(CommonFan.unimodInv3 M3 k j)) = 1
      rw [← hv3_eq]
      dsimp only [rayFn, coneRaysFn]
      rw [hpair_proj, hopp3]
      exact hopp_pair }

/-! ### 3. Lifting and projecting height-`k` 3-polytope sections -/

/-- Lift a real 3D coordinate vector to `ℝ^4` at height `k` along `i0` in the chart at `σ0`. -/
def liftReal4D {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ0 : F.ConeIdx) (j0 : Fin 4) (k : ℤ) (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  toReal (L.vertex σ0) + (k : ℝ) • toReal (F.edgeStep σ0 j0) +
    ∑ m : Fin 3, y m • toReal (F.edgeStep σ0 (otherThree j0 m))

/-- Lift an integer 3D coordinate vector to `ℤ^4` at height `k` along `i0` in the chart at `σ0`. -/
def liftInt4D {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ0 : F.ConeIdx) (j0 : Fin 4) (k : ℤ) (y : Fin 3 → ℤ) : Fin 4 → ℤ :=
  L.vertex σ0 + k • F.edgeStep σ0 j0 +
    ∑ m : Fin 3, y m • F.edgeStep σ0 (otherThree j0 m)

lemma toReal_liftInt4D {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ0 : F.ConeIdx) (j0 : Fin 4) (k : ℤ) (y : Fin 3 → ℤ) :
    toReal (liftInt4D L σ0 j0 k y) = liftReal4D L σ0 j0 k (toReal y) := by
  ext idx
  simp [liftInt4D, liftReal4D, toReal]

/-- Project an integer point `v ∈ ℤ^4` to the 3D chart coordinates complementary to `j0` at `σ0`. -/
def projInt4D {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ0 : F.ConeIdx) (j0 : Fin 4) (v : Fin 4 → ℤ) : Fin 3 → ℤ :=
  fun m => -intPairing (F.ray (F.coneRays σ0 (otherThree j0 m))) (v - L.vertex σ0)

lemma liftInt4D_projInt4D {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (i0 : F.RayIdx) (σ0 : F.ConeIdx) (j0 : Fin 4) (hσ0 : F.coneRays σ0 j0 = i0)
    (k : ℤ) (v : Fin 4 → ℤ) (hht : L.h i0 - intPairing (F.ray i0) v = k) :
    liftInt4D L σ0 j0 k (projInt4D L σ0 j0 v) = v := by
  have hexp := F.expand_in_edgeBasis σ0 (v - L.vertex σ0)
  rw [sum_univ_otherThree j0] at hexp
  have hk : -intPairing (F.ray (F.coneRays σ0 j0)) (v - L.vertex σ0) = k := by
    rw [intPairing_sub_right, L.vertex_tight σ0 j0, hσ0]; omega
  rw [hk] at hexp
  have hlift : liftInt4D L σ0 j0 k (projInt4D L σ0 j0 v) = L.vertex σ0 + (v - L.vertex σ0) := by
    unfold liftInt4D projInt4D
    rw [add_assoc, ← hexp]
  rw [hlift]
  abel

/-- Every integer point on an interval `[p, p + a • v]` between two points of `L` lies in `L`. -/
lemma interval4D {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    {p v : Fin d → ℤ} {a x : ℤ} (h0 : InP L p) (ha : InP L (p + a • v))
    (hx : 0 ≤ x) (hxa : x ≤ a) : InP L (p + x • v) := by
  intro i
  have h := ha i
  simp only [D_add, E_smul] at h ⊢
  rcases le_total 0 (E F i v) with he | he
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hxa he).trans (sub_nonneg.mp h))
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hx he).trans (h0 i))

lemma edge_point_mem_4d {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (σ : F.ConeIdx) (j : Fin d) (k : ℤ) (hk0 : 0 ≤ k) (hkl : k ≤ L.edgeLength σ j) :
    toReal (L.vertex σ + k • F.edgeStep σ j) ∈ L.toSet := by
  rw [← inP_iff]
  exact interval4D (InP.vert L σ) (by rw [← L.vertex_adj_eq σ j]; exact InP.vert L _) hk0 hkl

private lemma intPairing_linkFan3_projInt4D {F : SmoothFanD 4} (P L : SmoothPolytopeD F)
    (i0 : F.RayIdx) (σ0 : F.ConeIdx) (j0 : Fin 4) (hσ0 : F.coneRays σ0 j0 = i0)
    (k : ℤ) (v : Fin 4 → ℤ) (hht : L.h i0 - intPairing (F.ray i0) v = k)
    (r : (linkFan3 P i0 σ0 j0 hσ0).RayIdx) :
    intPairing ((linkFan3 P i0 σ0 j0 hσ0).ray r) (projInt4D L σ0 j0 v)
      = intPairing (F.ray r.1) v - intPairing (F.ray r.1) (L.vertex σ0)
        - k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
  have hlift := liftInt4D_projInt4D L i0 σ0 j0 hσ0 k v hht
  have hv : v - L.vertex σ0 - k • F.edgeStep σ0 j0
      = ∑ m : Fin 3, (projInt4D L σ0 j0 v m) • F.edgeStep σ0 (otherThree j0 m) := by
    conv_lhs => rw [← hlift]
    unfold liftInt4D
    abel
  have hsub : intPairing (F.ray r.1) (v - L.vertex σ0 - k • F.edgeStep σ0 j0)
      = intPairing (F.ray r.1) v - intPairing (F.ray r.1) (L.vertex σ0)
        - k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
    rw [intPairing_sub_right, intPairing_sub_right, intPairing_smul_right]
  rw [← hsub, hv, intPairing_sum_right]
  change ∑ m : Fin 3, (linkFan3 P i0 σ0 j0 hσ0).ray r m * projInt4D L σ0 j0 v m
    = ∑ m : Fin 3, intPairing (F.ray r.1) (projInt4D L σ0 j0 v m • F.edgeStep σ0 (otherThree j0 m))
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intPairing_smul_right, mul_comm]
  rfl

/-- Smooth 3-polytope section of `L` at height `k` along ray `i0`, living on `linkFan3`. -/
def sliceKSmooth4D {F : SmoothFanD 4} (P L : SmoothPolytopeD F)
    (i0 : F.RayIdx) (σ0 : F.ConeIdx) (j0 : Fin 4) (hσ0 : F.coneRays σ0 j0 = i0)
    (k : ℤ) (hk0 : 0 ≤ k) (hk : ∀ σ j, F.coneRays σ j = i0 → k ≤ L.edgeLength σ j)
    (hstrict : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (L.vertex σ + k • F.edgeStep σ j) < L.h r) :
    CommonFan.SmoothPolytope (linkFan3 P i0 σ0 j0 hσ0) where
  h r := L.h r.1 - intPairing (F.ray r.1) (L.vertex σ0)
    - k * intPairing (F.ray r.1) (F.edgeStep σ0 j0)
  vertex σ := projInt4D L σ0 j0 (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2))
  vertex_le σ r := by
    let ji := Classical.choose σ.2
    have hji : F.coneRays σ.1 ji = i0 := Classical.choose_spec σ.2
    let vk := L.vertex σ.1 + k • F.edgeStep σ.1 ji
    have hht : L.h i0 - intPairing (F.ray i0) vk = k := by
      have ht := L.vertex_tight σ.1 ji; rw [hji] at ht
      have hs := F.intPairing_coneRay_edgeStep σ.1 ji ji; rw [hji] at hs; simp at hs
      dsimp [vk]; rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
    rw [intPairing_linkFan3_projInt4D P L i0 σ0 j0 hσ0 k vk hht r]
    have hvk_le : intPairing (F.ray r.1) vk ≤ L.h r.1 := by
      have := edge_point_mem_4d L σ.1 ji k hk0 (hk σ.1 ji hji) r.1
      rw [pairing_toReal] at this; exact_mod_cast this
    linarith
  vertex_tight σ k_idx := by
    let ji := Classical.choose σ.2
    have hji : F.coneRays σ.1 ji = i0 := Classical.choose_spec σ.2
    let vk := L.vertex σ.1 + k • F.edgeStep σ.1 ji
    have hht : L.h i0 - intPairing (F.ray i0) vk = k := by
      have ht := L.vertex_tight σ.1 ji; rw [hji] at ht
      have hs := F.intPairing_coneRay_edgeStep σ.1 ji ji; rw [hji] at hs; simp at hs
      dsimp [vk]; rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
    let r := (linkFan3 P i0 σ0 j0 hσ0).coneRays σ k_idx
    rw [intPairing_linkFan3_projInt4D P L i0 σ0 j0 hσ0 k vk hht r]
    change intPairing (F.ray (F.coneRays σ.1 (otherThree ji k_idx)))
        (L.vertex σ.1 + k • F.edgeStep σ.1 ji) - _ - _ = _
    rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ.1,
        F.intPairing_coneRay_edgeStep σ.1 (otherThree ji k_idx) ji]
    simp [otherThree_ne ji k_idx, r, linkFan3, ji]
  vertex_strict σ r hr := by
    let ji := Classical.choose σ.2
    have hji : F.coneRays σ.1 ji = i0 := Classical.choose_spec σ.2
    let vk := L.vertex σ.1 + k • F.edgeStep σ.1 ji
    have hht : L.h i0 - intPairing (F.ray i0) vk = k := by
      have ht := L.vertex_tight σ.1 ji; rw [hji] at ht
      have hs := F.intPairing_coneRay_edgeStep σ.1 ji ji; rw [hji] at hs; simp at hs
      dsimp [vk]; rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
    rw [intPairing_linkFan3_projInt4D P L i0 σ0 j0 hσ0 k vk hht r]
    have hnot_in : ∀ l : Fin 4, F.coneRays σ.1 l ≠ r.1 := by
      intro l hl
      rcases otherThree_exhaust ji l with rfl | ⟨k_idx, hk_idx⟩
      · exact r.2.1 (hl.symm.trans hji)
      · exact hr k_idx (Subtype.ext (by simp [linkFan3, ji, hk_idx, hl]))
    have hlink : ∃ τ l l', F.coneRays τ l = r.1 ∧ F.coneRays τ l' = i0 := by
      obtain ⟨τ, l, hl⟩ := r.2.2; obtain ⟨l', hl'⟩ := τ.2; exact ⟨τ.1, l, l', hl, hl'⟩
    linarith [hstrict σ.1 ji hji r.1 hnot_in hlink]

lemma lift_sliceKSmooth4D_mem {F : SmoothFanD 4} (P L : SmoothPolytopeD F)
    (i0 : F.RayIdx) (σ0 : F.ConeIdx) (j0 : Fin 4) (hσ0 : F.coneRays σ0 j0 = i0)
    (k : ℤ) (hk0 : 0 ≤ k) (hk : ∀ σ j, F.coneRays σ j = i0 → k ≤ L.edgeLength σ j)
    (hstrict : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (L.vertex σ + k • F.edgeStep σ j) < L.h r)
    {y : Fin 3 → ℝ} (hy : y ∈ (sliceKSmooth4D P L i0 σ0 j0 hσ0 k hk0 hk hstrict).toSet) :
    liftReal4D L σ0 j0 k y ∈ L.toSet := by
  let S := sliceKSmooth4D P L i0 σ0 j0 hσ0 k hk0 hk hstrict
  have hy_hull : y ∈ convexHull ℝ (Set.range (fun σ => toReal (S.vertex σ))) := by
    rw [← S.toSet_eq_convexHull_vertices]; exact hy
  obtain ⟨lam, hlam0, hlam1, hy_eq⟩ := mem_convexHull_range_iff_exists_weights _ hy_hull
  have hvert : ∀ σ : (linkFan3 P i0 σ0 j0 hσ0).ConeIdx,
      liftReal4D L σ0 j0 k (toReal (S.vertex σ))
        = toReal (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) := by
    intro σ
    have hji := Classical.choose_spec σ.2
    have hht : L.h i0 - intPairing (F.ray i0)
        (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) = k := by
      have ht := L.vertex_tight σ.1 (Classical.choose σ.2); rw [hji] at ht
      have hs := F.intPairing_coneRay_edgeStep σ.1 (Classical.choose σ.2) (Classical.choose σ.2)
      rw [hji] at hs; simp at hs
      rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
    dsimp only [S, sliceKSmooth4D]
    rw [← toReal_liftInt4D, liftInt4D_projInt4D L i0 σ0 j0 hσ0 k _ hht]
  have hlift_eq : liftReal4D L σ0 j0 k y
      = ∑ σ : (linkFan3 P i0 σ0 j0 hσ0).ConeIdx,
          lam σ • toReal (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) := by
    rw [← hy_eq]
    calc liftReal4D L σ0 j0 k (∑ σ, lam σ • toReal (S.vertex σ))
        = ∑ σ, lam σ • liftReal4D L σ0 j0 k (toReal (S.vertex σ)) := by
            ext idx
            simp only [liftReal4D, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              mul_add, Finset.sum_add_distrib]
            have h1 : (∑ σ, lam σ * toReal (L.vertex σ0) idx) = toReal (L.vertex σ0) idx := by
              rw [← Finset.sum_mul, hlam1, one_mul]
            have h2 : (∑ σ, lam σ * ((k : ℝ) * toReal (F.edgeStep σ0 j0) idx))
                = (k : ℝ) * toReal (F.edgeStep σ0 j0) idx := by
              rw [← Finset.sum_mul, hlam1, one_mul]
            have h3 : (∑ m : Fin 3, (∑ σ, lam σ * toReal (S.vertex σ) m) *
                  toReal (F.edgeStep σ0 (otherThree j0 m)) idx)
                = ∑ σ, lam σ * ∑ m : Fin 3, toReal (S.vertex σ) m *
                  toReal (F.edgeStep σ0 (otherThree j0 m)) idx := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
            rw [h1, h2, h3]
      _ = ∑ σ, lam σ • toReal (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) :=
            Finset.sum_congr rfl fun σ _ => by rw [hvert σ]
  rw [hlift_eq]
  exact L.convex_toSet.sum_mem (fun σ _ => hlam0 σ) hlam1
    (fun σ _ => edge_point_mem_4d L σ.1 (Classical.choose σ.2) k hk0
      (hk σ.1 _ (Classical.choose_spec σ.2)))

/-! ### 4. Smooth slab, boundary (`depth_zero_split_4d`), and parallel-ends reductions -/

/-- **Smooth-slab reduction in 4D**: split `z ∈ (P + Q) ∩ ℤ^4` along two smooth 3D height
    sections `kP` (of `P`) and `kQ` (of `Q`) on the link fan of `i0` by calling
    `CommonFan.oda_equal_smooth_normal_fan`. -/
theorem smooth_slab_split_4d {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (i0 : F.RayIdx) (z : Fin 4 → ℤ) (hz : InP (P.add Q) z)
    (kP kQ : ℤ) (hkP0 : 0 ≤ kP) (hkQ0 : 0 ≤ kQ)
    (hkP : ∀ σ j, F.coneRays σ j = i0 → kP ≤ P.edgeLength σ j)
    (hkQ : ∀ σ j, F.coneRays σ j = i0 → kQ ≤ Q.edgeLength σ j)
    (hstrictP : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (P.vertex σ + kP • F.edgeStep σ j) < P.h r)
    (hstrictQ : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (Q.vertex σ + kQ • F.edgeStep σ j) < Q.h r)
    (hd : D (P.add Q) i0 z = kP + kQ) :
    Split P Q z := by
  obtain ⟨σ0, j0, hσ0⟩ := F.ray_in_cone i0
  let A := sliceKSmooth4D P P i0 σ0 j0 hσ0 kP hkP0 hkP hstrictP
  let B := sliceKSmooth4D P Q i0 σ0 j0 hσ0 kQ hkQ0 hkQ hstrictQ
  let z3 : Fin 3 → ℤ := projInt4D (P.add Q) σ0 j0 z
  have hlift_z : liftInt4D (P.add Q) σ0 j0 (kP + kQ) z3 = z :=
    liftInt4D_projInt4D (P.add Q) i0 σ0 j0 hσ0 (kP + kQ) z hd
  have hz3 : toReal z3 ∈ (A.add B).toSet := by
    intro r
    rw [pairing_toReal]
    have hpair := intPairing_linkFan3_projInt4D P (P.add Q) i0 σ0 j0 hσ0 (kP + kQ) z hd r
    have hzr : 0 ≤ P.h r.1 + Q.h r.1 - intPairing (F.ray r.1) z := hz r.1
    have hle : intPairing ((linkFan3 P i0 σ0 j0 hσ0).ray r) z3 ≤ (A.add B).h r := by
      dsimp only [CommonFan.SmoothPolytope.add, A, B, sliceKSmooth4D]
      rw [hpair]
      dsimp only [SmoothPolytopeD.add]
      rw [intPairing_add_right]
      linarith
    exact_mod_cast hle
  obtain ⟨a3, b3, ha3, hb3, hab3⟩ := CommonFan.oda_equal_smooth_normal_fan A B z3 hz3
  let p := liftInt4D P σ0 j0 kP a3
  let q := liftInt4D Q σ0 j0 kQ b3
  refine ⟨p, q, ?_, ?_, ?_⟩
  · rw [inP_iff, toReal_liftInt4D]
    exact lift_sliceKSmooth4D_mem P P i0 σ0 j0 hσ0 kP hkP0 hkP hstrictP ha3
  · rw [inP_iff, toReal_liftInt4D]
    exact lift_sliceKSmooth4D_mem P Q i0 σ0 j0 hσ0 kQ hkQ0 hkQ hstrictQ hb3
  · rw [← hlift_z]
    ext idx
    have hsum : ∑ m : Fin 3, (a3 m * F.edgeStep σ0 (otherThree j0 m) idx
          + b3 m * F.edgeStep σ0 (otherThree j0 m) idx)
        = ∑ m : Fin 3, z3 m * F.edgeStep σ0 (otherThree j0 m) idx := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm := congrFun hab3 m
      simp only [Pi.add_apply] at hm
      rw [← hm]; ring
    simp only [p, q, liftInt4D, SmoothPolytopeD.add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    rw [← hsum, Finset.sum_add_distrib]
    ring

/-- **Depth-0 boundary reduction in 4D**: if `z` lies on a facet `i0` of `P + Q`,
    reduce to the 3D common-fan Oda theorem on `linkFan3`. -/
theorem depth_zero_split_4d {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (i0 : F.RayIdx) (z : Fin 4 → ℤ) (hz : InP (P.add Q) z) (hd : D (P.add Q) i0 z = 0) :
    Split P Q z :=
  smooth_slab_split_4d P Q i0 z hz 0 0 le_rfl le_rfl
    (fun σ j _ => by linarith [P.edgeLength_pos σ j])
    (fun σ j _ => by linarith [Q.edgeLength_pos σ j])
    (fun σ _ _ r hr _ => by simpa using P.vertex_strict σ r hr)
    (fun σ _ _ r hr _ => by simpa using Q.vertex_strict σ r hr)
    (by simpa using hd)

/-- **Parallel-ends reduction in 4D**: if `F` has opposite rays `i0, i1` (`F.ray i1 = -F.ray i0`)
    and every maximal cone contains `i0` or `i1`, then every `z ∈ (P + Q) ∩ ℤ^4` splits. -/
theorem parallel_ends_split_4d {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (i0 i1 : F.RayIdx) (hopp : F.ray i1 = -F.ray i0)
    (hcov : ∀ σ : F.ConeIdx, (∃ j : Fin 4, F.coneRays σ j = i0) ∨ (∃ j : Fin 4, F.coneRays σ j = i1))
    (z : Fin 4 → ℤ) (hz : InP (P.add Q) z) : Split P Q z := by
  have hi0_ne_i1 : i0 ≠ i1 := by
    intro h; subst h
    obtain ⟨σ, j, hj⟩ := F.ray_in_cone i0
    have hp := F.intPairing_coneRay_edgeStep σ j j
    simp only [ite_true, hj] at hp
    have hneg : intPairing (F.ray i0) (F.edgeStep σ j) = -intPairing (F.ray i0) (F.edgeStep σ j) := by
      conv_lhs => rw [hopp]
      exact intPairing_neg_left (F.ray i0) (F.edgeStep σ j)
    omega
  have h_no_both : ∀ σ : F.ConeIdx, ∀ j l : Fin 4,
      F.coneRays σ j = i0 → F.coneRays σ l = i1 → False := by
    intro σ j l hj hl
    have hjl : l ≠ j := fun e => hi0_ne_i1 (hj.symm.trans (e ▸ hl))
    have h1 := F.intPairing_coneRay_edgeStep σ j j
    have h2 := F.intPairing_coneRay_edgeStep σ l j
    simp only [ite_true, hj] at h1
    simp only [ite_eq_right hjl, hl, hopp, intPairing_neg_left] at h2
    omega
  have h_edge_eq : ∀ (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin 4),
      F.coneRays σ j = i0 → L.edgeLength σ j = L.h i0 + L.h i1 := by
    intro L σ j hj
    have hadj_no0 : ∀ m : Fin 4, F.coneRays (F.adj σ j) m ≠ i0 := fun m => by
      rw [← hj]; exact F.adj_not_mem σ j m
    obtain ⟨m, hm⟩ : ∃ m : Fin 4, F.coneRays (F.adj σ j) m = i1 := by
      rcases hcov (F.adj σ j) with ⟨m, hm⟩ | h1
      · exact absurd hm (hadj_no0 m)
      · exact h1
    have ht1 : intPairing (F.ray i1) (L.vertex (F.adj σ j)) = L.h i1 := by
      rw [← hm]; exact L.vertex_tight (F.adj σ j) m
    have ht0 : intPairing (F.ray i0) (L.vertex (F.adj σ j)) = -L.h i1 := by
      rw [hopp, intPairing_neg_left] at ht1
      linarith
    dsimp [SmoothPolytopeD.edgeLength]; rw [hj, ht0]; ring
  let H_P : ℤ := P.h i0 + P.h i1
  let H_Q : ℤ := Q.h i0 + Q.h i1
  have hHP_pos : 1 ≤ H_P := by
    obtain ⟨σ, j, hj⟩ := F.ray_in_cone i0
    have := P.edgeLength_pos σ j; rwa [h_edge_eq P σ j hj] at this
  have hHQ_pos : 1 ≤ H_Q := by
    obtain ⟨σ, j, hj⟩ := F.ray_in_cone i0
    have := Q.edgeLength_pos σ j; rwa [h_edge_eq Q σ j hj] at this
  let X : ℤ := D (P.add Q) i0 z
  have hX0 : 0 ≤ X := hz i0
  have hXle : X ≤ H_P + H_Q := by
    have h1 := hz i1
    dsimp [D, SmoothPolytopeD.add] at h1
    rw [hopp, intPairing_neg_left] at h1
    dsimp [X, D, SmoothPolytopeD.add, H_P, H_Q]; omega
  let kP : ℤ := min X H_P
  let kQ : ℤ := X - kP
  have hkP0 : 0 ≤ kP := le_min hX0 (by omega)
  have hkP_le : kP ≤ H_P := min_le_right _ _
  have hkQ0 : 0 ≤ kQ := by dsimp [kQ, kP]; omega
  have hkQ_le : kQ ≤ H_Q := by dsimp [kQ, kP]; omega
  have hstrict_L : ∀ (L : SmoothPolytopeD F) (k : ℤ), 0 ≤ k → k ≤ L.h i0 + L.h i1 →
      ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
      (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
      intPairing (F.ray r) (L.vertex σ + k • F.edgeStep σ j) < L.h r := by
    intro L k hk0 hkle σ j hj r hr_not ⟨τ, l, l', hl, hl'⟩
    have hr_ne_i1 : r ≠ i1 := fun h => by subst h; exact h_no_both τ l' l hl' hl
    have hr_not_adj : ∀ m : Fin 4, F.coneRays (F.adj σ j) m ≠ r := by
      intro m hm
      have hsh : ∀ k : Fin 3, ∃ mk : Fin 4,
          F.coneRays (F.adj σ j) mk = F.coneRays σ (otherThree j k) :=
        fun k => F.adj_shares σ j (otherThree j k) (otherThree_ne j k)
      choose msh hmsh using hsh
      have hadj_no0 : ∀ m' : Fin 4, F.coneRays (F.adj σ j) m' ≠ i0 := fun m' => by
        rw [← hj]; exact F.adj_not_mem σ j m'
      obtain ⟨m_end, hm_end⟩ : ∃ m_end : Fin 4, F.coneRays (F.adj σ j) m_end = i1 := by
        rcases hcov (F.adj σ j) with ⟨m', hm'⟩ | h1
        · exact absurd hm' (hadj_no0 m')
        · exact h1
      let f : Fin 4 → Fin 4 := Fin.cases m_end msh
      have hf_inj : Function.Injective f := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ b' =>
            simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
            exact (h_no_both σ j (otherThree j b') hj ((hmsh b').symm.trans (hab ▸ hm_end))).elim
        | succ a' =>
          cases b using Fin.cases with
          | zero =>
            simp only [f, Fin.cases_zero, Fin.cases_succ] at hab
            exact (h_no_both σ j (otherThree j a') hj ((hmsh a').symm.trans (hab.symm ▸ hm_end))).elim
          | succ b' =>
            simp only [f, Fin.cases_succ] at hab
            have heq : F.coneRays σ (otherThree j a') = F.coneRays σ (otherThree j b') :=
              (hmsh a').symm.trans ((congrArg (F.coneRays (F.adj σ j)) hab).trans (hmsh b'))
            exact congrArg Fin.succ (otherThree_injective j (F.coneRays_injective σ heq))
      obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.mp hf_inj m
      cases a using Fin.cases with
      | zero =>
        have hmeq : m_end = m := by simpa [f] using ha
        exact hr_ne_i1 (hm.symm.trans (hmeq ▸ hm_end))
      | succ k =>
        have hmeq : msh k = m := by simpa [f] using ha
        exact hr_not (otherThree j k) ((hmsh k).symm.trans (hmeq ▸ hm))
    have hlt1 : intPairing (F.ray r) (L.vertex σ) < L.h r := L.vertex_strict σ r hr_not
    have hlt2 : intPairing (F.ray r) (L.vertex (F.adj σ j)) < L.h r :=
      L.vertex_strict (F.adj σ j) r hr_not_adj
    have hlen : L.edgeLength σ j = L.h i0 + L.h i1 := h_edge_eq L σ j hj
    have hpos : 1 ≤ L.h i0 + L.h i1 := by have := L.edgeLength_pos σ j; omega
    have hadj_eq : intPairing (F.ray r) (L.vertex (F.adj σ j))
        = intPairing (F.ray r) (L.vertex σ)
          + (L.h i0 + L.h i1) * intPairing (F.ray r) (F.edgeStep σ j) := by
      rw [L.vertex_adj_eq σ j, hlen, intPairing_add_right, intPairing_smul_right]
    rw [intPairing_add_right, intPairing_smul_right]
    nlinarith
  exact smooth_slab_split_4d P Q i0 z hz kP kQ hkP0 hkQ0
    (fun σ j hj => by rw [h_edge_eq P σ j hj]; exact hkP_le)
    (fun σ j hj => by rw [h_edge_eq Q σ j hj]; exact hkQ_le)
    (hstrict_L P kP hkP0 hkP_le)
    (hstrict_L Q kQ hkQ0 hkQ_le)
    (by dsimp [kQ, X]; ring)

/-! ### 5. Two-level facet split (`TwoPlanes4D`, `Reaches4D`, `two_planes_split_4d`) -/

/-- Every vertex of `L` lies on facet `r` (slack `0`) or on a single strictly higher level `H`. -/
def TwoPlanes4D {F : SmoothFanD 4} (L : SmoothPolytopeD F) (r : F.RayIdx) : Prop :=
  ∃ H : ℤ, 0 < H ∧ ∀ s : F.ConeIdx, D L r (L.vertex s) = 0 ∨ D L r (L.vertex s) = H

/-- Facet slack `r` reaches height at least `2` on `L`. -/
def Reaches4D {F : SmoothFanD 4} (L : SmoothPolytopeD F) (r : F.RayIdx) : Prop :=
  ∃ s : F.ConeIdx, 2 ≤ D L r (L.vertex s)

private lemma top_gap_4d {F : SmoothFanD 4} (M : SmoothPolytopeD F) (r : F.RayIdx)
    (s : F.ConeIdx) (p : Fin 4 → ℤ) :
    D M r (M.vertex s) - D M r p =
      ∑ j : Fin 4, D M (F.coneRays s j) p * E F r (F.edgeStep s j) := by
  have h := F.expand_in_edgeBasis s (p - M.vertex s)
  have he := congrArg (intPairing (F.ray r)) h
  rw [intPairing_sub_right, intPairing_sum_right] at he
  have hsum : ∑ j : Fin 4, intPairing (F.ray r)
        ((-intPairing (F.ray (F.coneRays s j)) (p - M.vertex s)) • F.edgeStep s j)
      = ∑ j : Fin 4, D M (F.coneRays s j) p * E F r (F.edgeStep s j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intPairing_smul_right, intPairing_sub_right, M.vertex_tight s j]
    unfold D E; ring
  rw [hsum] at he
  rw [← he]
  unfold D
  ring

private lemma below_end_4d {F : SmoothFanD 4} (M : SmoothPolytopeD F) (s : F.ConeIdx) (j : Fin 4)
    (x : ℤ) (hx : 0 ≤ x) (hl : x < M.edgeLength s j)
    (u : F.RayIdx) (hu : ∀ k, F.coneRays s k ≠ u) :
    intPairing (F.ray u) (M.vertex s + x • F.edgeStep s j) < M.h u := by
  have ha := M.vertex_strict s u hu
  have hb := M.vertex_le (F.adj s j) u
  rw [M.vertex_adj_eq, intPairing_add_right, intPairing_smul_right] at hb
  rw [intPairing_add_right, intPairing_smul_right]
  nlinarith

/-- **Two-level facet split in 4D**: if any smooth polytope `L` on `F` (in particular `P` or `Q`)
    has all vertices on only two levels (`0` and `H > 0`) of some facet slack `r`, then every
    `z ∈ (P + Q) ∩ ℤ^4` splits. -/
theorem two_planes_split_4d {F : SmoothFanD 4} (P Q L : SmoothPolytopeD F) (r : F.RayIdx)
    (htwo : TwoPlanes4D L r) (z : Fin 4 → ℤ) (hz : InP (P.add Q) z) : Split P Q z := by
  by_cases hb : ∃ i, D (P.add Q) i z = 0
  · obtain ⟨i, h⟩ := hb
    exact depth_zero_split_4d P Q i z hz h
  push Not at hb
  have hpos (i : F.RayIdx) : 1 ≤ D (P.add Q) i z := by
    have := hz i; have := hb i; omega
  obtain ⟨H, hH, hplanes⟩ := htwo
  obtain ⟨s₀, j₀, h₀⟩ := F.ray_in_cone r
  let s := F.adj s₀ j₀
  have endH (t : F.ConeIdx) (j : Fin 4) (hj : F.coneRays t j = r) :
      D L r (L.vertex (F.adj t j)) = H := by
    have he : 1 ≤ D L r (L.vertex (F.adj t j)) := by
      rw [← hj]; exact L.edgeLength_pos t j
    exact (hplanes _).resolve_left (by omega)
  have hs : D L r (L.vertex s) = H := endH s₀ j₀ h₀
  let c (j : Fin 4) : ℤ := E F r (F.edgeStep s j)
  have hc (j : Fin 4) : 0 ≤ c j := by
    have ha : D L r (L.vertex (F.adj s j)) ≤ H := by
      rcases hplanes (F.adj s j) with h | h <;> omega
    rw [L.vertex_adj_eq, D_add, E_smul, hs] at ha
    unfold c; nlinarith [L.edgeLength_pos s j]
  let height (M : SmoothPolytopeD F) : ℤ := D M r (M.vertex s)
  have lengths (M : SmoothPolytopeD F) (t : F.ConeIdx) (j : Fin 4) (hj : F.coneRays t j = r) :
      M.edgeLength t j = height M := by
    let a := F.adj t j
    have hsum := top_gap_4d L r s (L.vertex a)
    rw [hs, show D L r (L.vertex a) = H from endH t j hj, sub_self] at hsum
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun k : Fin 4 => D L (F.coneRays s k) (L.vertex a) * c k)
      (fun k _ => mul_nonneg (InP.vert L a _) (hc k))).mp hsum.symm
    have hg := top_gap_4d M r s (M.vertex a)
    have hz' : D M r (M.vertex s) - D M r (M.vertex a) = 0 := by
      rw [hg]
      refine Finset.sum_eq_zero fun k hk => ?_
      rcases mul_eq_zero.mp (hall k hk) with h | h
      · rw [tight_transfer h M, zero_mul]
      · exact mul_eq_zero_of_right _ h
    unfold SmoothPolytopeD.edgeLength
    rw [hj]; exact (sub_eq_zero.mp hz').symm
  have ht (M : SmoothPolytopeD F) : 1 ≤ height M :=
    (M.edgeLength_pos s₀ j₀).trans_eq (lengths M s₀ j₀ h₀)
  have gap := top_gap_4d (P.add Q) r s z
  have hadd : D (P.add Q) r ((P.add Q).vertex s) = height P + height Q := by
    simp only [height, D, SmoothPolytopeD.add, intPairing_add_right]; ring
  rw [hadd] at gap
  by_cases hdeep : 2 ≤ ∑ j : Fin 4, c j
  · have hg : 2 ≤ height P + height Q - D (P.add Q) r z := by
      rw [gap]
      exact hdeep.trans (Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (hc k) (hpos _))
    let X := D (P.add Q) r z
    let x := min X (height P - 1)
    have hp := ht P
    have hq := ht Q
    have hX : 0 ≤ X := hz r
    change 2 ≤ height P + height Q - X at hg
    have ha : 0 ≤ x := by unfold x; omega
    have hd : 0 ≤ X - x := by unfold x; omega
    have ha' (t : F.ConeIdx) (j : Fin 4) (h : F.coneRays t j = r) : x < P.edgeLength t j := by
      rw [lengths P t j h]; unfold x; omega
    have hd' (t : F.ConeIdx) (j : Fin 4) (h : F.coneRays t j = r) : X - x < Q.edgeLength t j := by
      rw [lengths Q t j h]; unfold x; omega
    exact smooth_slab_split_4d P Q r z hz x (X - x) ha hd
      (fun t j h => (ha' t j h).le) (fun t j h => (hd' t j h).le)
      (fun t j h u hu _ => below_end_4d P t j x ha (ha' t j h) u hu)
      (fun t j h u hu _ => below_end_4d Q t j (X - x) hd (hd' t j h) u hu)
      (by change X = _; omega)
  -- A single positive coefficient forces the top face to be an opposite facet.
  have hex : ∃ j : Fin 4, 1 ≤ c j := by
    by_contra! hn
    have hzero (j : Fin 4) : E F r (F.edgeStep s j) = 0 := by
      change c j = 0; have := hc j; have := hn j; omega
    have h := top_gap_4d L r s (L.vertex s₀)
    rw [hs, ← h₀, D_tight, h₀] at h
    simp [hzero] at h
    omega
  obtain ⟨j, hj⟩ := hex
  let u := F.coneRays s j
  have hc' (k : Fin 4) : c k = if k = j then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hdeep
    have he : 0 ≤ ∑ i ∈ Finset.univ.erase j, c i := Finset.sum_nonneg fun i _ => hc i
    split_ifs with hk
    · subst k; omega
    have hle := Finset.single_le_sum (s := Finset.univ.erase j) (f := c) (fun i _ => hc i)
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have := hc k; omega
  have heq (p : Fin 4 → ℤ) : D L r p + D L u p = H := by
    have h := top_gap_4d L r s p
    change D L r (L.vertex s) - D L r p = ∑ k : Fin 4, D L (F.coneRays s k) p * c k at h
    rw [hs] at h
    simp [hc'] at h
    unfold u; linarith
  have hopp : F.ray u = -F.ray r := by
    ext k
    have he := heq (Pi.single k 1)
    have he0 := heq 0
    simp [D, intPairing, Pi.single_apply] at he he0
    simp only [Pi.neg_apply]; linarith
  apply parallel_ends_split_4d P Q r u hopp _ z hz
  intro t
  rcases hplanes t with h | h
  · left
    by_contra! hh
    exact (sub_pos.mpr (L.vertex_strict t r hh)).ne' h
  · right
    by_contra! hh
    exact (sub_pos.mpr (L.vertex_strict t u hh)).ne'
      (by change D L u (L.vertex t) = 0; linarith only [h, heq (L.vertex t)])

/-- A facet of width `1` (not reaching height `2`) automatically satisfies `TwoPlanes4D`. -/
lemma twoPlanes4D_of_thin {F : SmoothFanD 4} {L : SmoothPolytopeD F}
    (r : F.RayIdx) (hn : ¬ Reaches4D L r) : TwoPlanes4D L r := by
  refine ⟨1, by decide, fun s => ?_⟩
  have h : ¬ 2 ≤ D L r (L.vertex s) := fun h => hn ⟨s, h⟩
  have := InP.vert L s r
  omega

end Oda4D
