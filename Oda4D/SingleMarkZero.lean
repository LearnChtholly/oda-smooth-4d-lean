/-
  Oda4D/SingleMarkZero.lean
  Formalization of Section 11 (`zero`: One marked triangle, one zero slope `b = 0, c ≥ 1`)
  of `Oda_4D_Simplified.tex`, built directly on top of `Oda4D.SingleMarkPos`'s `TriConfig`
  (reusing `HasBoxAt`, `SumTwoNarrow`, `TriConfig.swap`, Section 9 receiver/collapse/matching
  lemmas, and `double_contraction_box_symm` with zero duplicated proofs):
  - Section 0: Private fan-permutation bridge, one-sided smooth 2-face turning lemma
    (`smooth_twoface_turn_at_two`), and Lemma `incline` (`zero_incline_far_facet`,
    `zero_first_strip`, `zero_first_strip_Ht_ge_three`) via `first_strip_from_base_cones`
    and `first_strip_split_of_Ht_le_2`.
  - Section 1 (Sec. 11.1): One shared label (`zero_one_shared_box` via `plainTri` on `T.swap`
    and `several_height_criteria`).
  - Section 2 (Sec. 11.2): Two shared labels (`zero_two_shared_box_or_split` via `strip`,
    four-polygon rectangles, `singleZero`, `twoSharedBoth`, `simplex_lift_fee`, and
    `singleZeroShiftP`).
  - Section 3 (Sec. 11.3): No shared label, `max_{x=0} t = 1` on some side
    (`zero_all_ord_smallmax_box_or_split` via `T.swap.smallmax_prism`, `zeroMax1Other`,
    and `zeroMax1Self`).
  - Section 4 (Sec. 11.4): No shared label, `max_{x=0} t ≥ 2` on both sides
    (`zero_all_ord_grow_box_or_split` via `double_contraction_box_symm`, `W = secRay`,
    small-`H_i` combinatorial-cube split, and Cases 1–3 with `plainTri`, `zeroGrow2`,
    `zeroGrow3a`, `zeroGrow3b`).
  - Section 5: Master theorem `single_mark_zero_box_or_split`.
-/
import Oda4D.SingleMarkPos

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right)

namespace TriConfig

variable {F : SmoothFanD 4}

/-! ### 0. Private Fan-Permutation Bridge, One-Sided 2-Face Turning, and Lemma `incline` -/

section ZeroSetup

private lemma unimodInv_submatrix_permZ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : |M.det| = 1) (π : Equiv.Perm (Fin d)) :
    let M' : Matrix (Fin d) (Fin d) ℤ := M.submatrix π id
    |M'.det| = 1 ∧ ∀ k j : Fin d, unimodInv M' k j = unimodInv M k (π j) := by
  intro M'
  have hdet' : |M'.det| = 1 := by
    dsimp only [M']
    rw [Matrix.det_permute, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs, hM]
  refine ⟨hdet', fun k j => ?_⟩
  let B : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun r c => unimodInv M r (π c)
  have hBM : B * M' = 1 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq, B, M']
    rw [Equiv.sum_comp π (fun i => unimodInv M r i * M i c)]
    have hmul := unimodInv_mul hM
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul r) c
  have hM'inv : M' * unimodInv M' = 1 := mul_unimodInv hdet'
  have hEq : B = unimodInv M' := by
    calc B = B * 1 := (Matrix.mul_one B).symm
      _ = B * (M' * unimodInv M') := by rw [hM'inv]
      _ = (B * M') * unimodInv M' := (Matrix.mul_assoc B M' (unimodInv M')).symm
      _ = 1 * unimodInv M' := by rw [hBM]
      _ = unimodInv M' := Matrix.one_mul _
  simpa [B] using (congrFun (congrFun hEq k) j).symm

private def permuteFanZ {d : ℕ} (F : SmoothFanD d) (perm : F.ConeIdx → Equiv.Perm (Fin d)) :
    SmoothFanD d where
  RayIdx := F.RayIdx
  ConeIdx := F.ConeIdx
  rayFintype := F.rayFintype
  coneFintype := F.coneFintype
  rayDecEq := F.rayDecEq
  coneDecEq := F.coneDecEq
  coneNonempty := F.coneNonempty
  ray := F.ray
  coneRays σ j := F.coneRays σ (perm σ j)
  cone_unimod σ := by
    have hsub : Matrix.of (fun j k => F.ray (F.coneRays σ (perm σ j)) k)
        = (F.coneMatrix σ).submatrix (perm σ) id := rfl
    rw [hsub]
    exact (unimodInv_submatrix_permZ (F.coneMatrix σ) (F.cone_unimod σ) (perm σ)).1
  complete w := by
    obtain ⟨σ, c, hc, hw⟩ := F.complete w
    refine ⟨σ, fun j => c (perm σ j), fun j => hc (perm σ j), ?_⟩
    rw [hw]
    exact (Equiv.sum_comp (perm σ) (fun j => c j • toReal (F.ray (F.coneRays σ j)))).symm
  ray_in_cone i := by
    obtain ⟨σ, j, hj⟩ := F.ray_in_cone i
    exact ⟨σ, (perm σ).symm j, by simpa using hj⟩
  adj σ j := F.adj σ (perm σ j)
  adj_shares σ j l hlj := by
    have hne : perm σ l ≠ perm σ j := fun h => hlj ((perm σ).injective h)
    obtain ⟨m, hm⟩ := F.adj_shares σ (perm σ j) (perm σ l) hne
    exact ⟨(perm (F.adj σ (perm σ j))).symm m, by simpa using hm⟩
  adj_not_mem σ j m := F.adj_not_mem σ (perm σ j) (perm (F.adj σ (perm σ j)) m)
  adj_opp_pairing σ j := by
    obtain ⟨opp, hopp_ne, hopp_pair⟩ := F.adj_opp_pairing σ (perm σ j)
    refine ⟨(perm (F.adj σ (perm σ j))).symm opp, fun l => ?_, ?_⟩
    · simpa using hopp_ne (perm σ l)
    · have hsub : Matrix.of (fun a b => F.ray (F.coneRays σ (perm σ a)) b)
          = (F.coneMatrix σ).submatrix (perm σ) id := rfl
      rw [hsub]
      have hinv := (unimodInv_submatrix_permZ (F.coneMatrix σ) (F.cone_unimod σ) (perm σ)).2
      simp only [Equiv.apply_symm_apply]
      have hfun : (fun k => -unimodInv ((F.coneMatrix σ).submatrix (perm σ) id) k j)
          = (fun k => -unimodInv (F.coneMatrix σ) k (perm σ j)) := by
        ext k; rw [hinv k j]
      rw [hfun]; exact hopp_pair

private def permutePolytopeZ {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) : SmoothPolytopeD (permuteFanZ F perm) where
  h := L.h
  vertex := L.vertex
  vertex_le := L.vertex_le
  vertex_tight σ j := L.vertex_tight σ (perm σ j)
  vertex_strict σ i hi := L.vertex_strict σ i fun j => by
    have := hi ((perm σ).symm j); simpa [permuteFanZ] using this

private lemma toReal_chartPtZ {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (coords : Fin d → ℤ) :
    toReal (chartPt L σ coords) = chartPtR L σ (fun j => (coords j : ℝ)) := by
  unfold chartPt chartPtR
  rw [toReal_add, toReal_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ => toReal_smul _ _

private lemma D_permutePolytopeZ {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (r : F.RayIdx) (p : Fin d → ℤ) :
    D (permutePolytopeZ L perm) r p = D L r p := rfl

private lemma DR_permutePolytopeZ {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (r : F.RayIdx) (x : Fin d → ℝ) :
    DR (permutePolytopeZ L perm) r x = DR L r x := rfl

private lemma toSet_permutePolytopeZ {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) :
    (permutePolytopeZ L perm).toSet = L.toSet := rfl

private lemma inP_permutePolytopeZ {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) {p : Fin d → ℤ} :
    InP (permutePolytopeZ L perm) p ↔ InP L p := Iff.rfl

private lemma permutePolytopeZ_add {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) :
    (permutePolytopeZ P perm).add (permutePolytopeZ Q perm) = permutePolytopeZ (P.add Q) perm := rfl

private lemma split_permutePolytopeZ {d : ℕ} {F : SmoothFanD d} {P Q : SmoothPolytopeD F}
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) {z : Fin d → ℤ} :
    Split (permutePolytopeZ P perm) (permutePolytopeZ Q perm) z ↔ Split P Q z := Iff.rfl

private lemma edgeStep_permuteFanZ {d : ℕ} (F : SmoothFanD d)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (σ : F.ConeIdx) (j : Fin d) :
    (permuteFanZ F perm).edgeStep σ j = F.edgeStep σ (perm σ j) := by
  ext k
  unfold SmoothFanD.edgeStep
  have hsub : (permuteFanZ F perm).coneMatrix σ = (F.coneMatrix σ).submatrix (perm σ) id := rfl
  rw [hsub, (unimodInv_submatrix_permZ (F.coneMatrix σ) (F.cone_unimod σ) (perm σ)).2 k j]

private lemma chartPt_permutePolytopeZ {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (σ : F.ConeIdx) (c : Fin d → ℤ) :
    chartPt (permutePolytopeZ L perm) σ c = chartPt L σ (fun j => c ((perm σ).symm j)) := by
  unfold chartPt
  change L.vertex σ + ∑ j : Fin d, c j • (permuteFanZ F perm).edgeStep σ j = _
  congr 1
  simp_rw [edgeStep_permuteFanZ]
  rw [← Equiv.sum_comp (perm σ) (fun j => c ((perm σ).symm j) • F.edgeStep σ j)]
  refine Finset.sum_congr rfl fun j _ => by simp

private lemma chartPtR_permutePolytopeZ {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (σ : F.ConeIdx) (c : Fin d → ℝ) :
    chartPtR (permutePolytopeZ L perm) σ c = chartPtR L σ (fun j => c ((perm σ).symm j)) := by
  unfold chartPtR
  change toReal (L.vertex σ) + ∑ j : Fin d, c j • toReal ((permuteFanZ F perm).edgeStep σ j) = _
  congr 1
  simp_rw [edgeStep_permuteFanZ]
  rw [← Equiv.sum_comp (perm σ) (fun j => c ((perm σ).symm j) • toReal (F.edgeStep σ j))]
  refine Finset.sum_congr rfl fun j _ => by simp

/-- **One-sided smooth 2-face turning bound at height `2`:**
    On the 2-face of `L` at cone `σ` spanned by `j_s ≠ j_r` (with `B = L.edgeLength σ j_s` and
    next facet slope `d_sl = -E F (oppRay F σ j_s) (F.edgeStep σ j_r)`), if `(1, 2)` lies in
    the 2-face (no lower bound on the other slope `c_sl` required!), then there exists a point
    `(s, 2)` in the 2-face with `s ≥ B + 2 * d_sl - 1`. -/
lemma smooth_twoface_turn_at_two {d : ℕ} {F : SmoothFanD d}
    (L : SmoothPolytopeD F) (σ : F.ConeIdx) {j_s j_r : Fin d} (hne : j_s ≠ j_r)
    (h12 : twoFacePtR L σ j_s j_r 1 2 ∈ L.toSet) :
    let B := L.edgeLength σ j_s
    let d_sl := -E F (oppRay F σ j_s) (F.edgeStep σ j_r)
    ∃ s : ℝ, ((B + 2 * d_sl - 1 : ℤ) : ℝ) ≤ s ∧ twoFacePtR L σ j_s j_r s 2 ∈ L.toSet := by
  intro B d_sl
  set τ := F.adj σ j_s
  set r_opp := oppRay F σ j_s
  obtain ⟨m_r, hm_r⟩ := F.adj_shares σ j_s j_r hne.symm
  have hE_r : E F (F.coneRays σ j_r) (F.edgeStep τ m_r) = -1 := by
    rw [← hm_r]; simpa [E] using F.intPairing_coneRay_edgeStep τ m_r m_r
  have hE_other : ∀ l : Fin d, l ≠ j_s → l ≠ j_r →
      E F (F.coneRays σ l) (F.edgeStep τ m_r) = 0 := by
    intro l hls hlr
    obtain ⟨m_l, hm_l⟩ := F.adj_shares σ j_s l hls
    have hm_ne : m_l ≠ m_r := fun e => hlr (F.coneRays_injective σ (hm_l.symm.trans (e ▸ hm_r)))
    rw [← hm_l]; simpa [E, hm_ne] using F.intPairing_coneRay_edgeStep τ m_l m_r
  have hm_opp_ne : oppIdx F σ j_s ≠ m_r := fun e =>
    oppRay_ne_coneRays F σ j_s j_r (by rw [← hm_r, ← e]; rfl)
  have hE_opp : E F r_opp (F.edgeStep τ m_r) = 0 := by
    change intPairing (F.ray (F.coneRays τ (oppIdx F σ j_s))) (F.edgeStep τ m_r) = 0
    simpa [hm_opp_ne] using F.intPairing_coneRay_edgeStep τ (oppIdx F σ j_s) m_r
  have hτ_s : D L (F.coneRays σ j_s) (L.vertex τ) = B := by
    rw [L.vertex_adj_eq σ j_s, D_add, D_tight, E_smul]
    change 0 - B * intPairing (F.ray (F.coneRays σ j_s)) (F.edgeStep σ j_s) = B
    rw [F.intPairing_coneRay_edgeStep]; simp
  have hτ_other : ∀ l : Fin d, l ≠ j_s → D L (F.coneRays σ l) (L.vertex τ) = 0 := by
    intro l hls
    obtain ⟨m_l, hm_l⟩ := F.adj_shares σ j_s l hls
    rw [← hm_l, D_tight]
  have hE_s : E F (F.coneRays σ j_s) (F.edgeStep τ m_r) = -d_sl := by
    have h0 : D L r_opp (L.vertex τ + F.edgeStep τ m_r) = 0 := by
      rw [D_add, hE_opp, sub_zero]; exact D_tight L τ (oppIdx F σ j_s)
    rw [D_oppRay_eq L σ j_s] at h0
    have hs1 : D L (F.coneRays σ j_s) (L.vertex τ + F.edgeStep τ m_r)
        = B - E F (F.coneRays σ j_s) (F.edgeStep τ m_r) := by rw [D_add, hτ_s]
    have hsum : ∑ l ∈ Finset.univ.erase j_s,
        (-E F r_opp (F.edgeStep σ l)) * D L (F.coneRays σ l) (L.vertex τ + F.edgeStep τ m_r) = d_sl := by
      have hterm : ∀ l ∈ Finset.univ.erase j_s,
          (-E F r_opp (F.edgeStep σ l)) * D L (F.coneRays σ l) (L.vertex τ + F.edgeStep τ m_r)
            = if l = j_r then d_sl else 0 := by
        intro l hl
        have hls : l ≠ j_s := (Finset.mem_erase.mp hl).1
        rw [D_add, hτ_other l hls]
        by_cases hlr : l = j_r
        · subst l; simp only [ite_true, hE_r]; dsimp only [d_sl, r_opp]; ring
        · simp only [hlr, ite_false, hE_other l hls hlr]; ring
      rw [Finset.sum_congr rfl hterm]
      have hmem : j_r ∈ Finset.univ.erase j_s := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      simp [hmem]
    rw [hs1, hsum] at h0; change B - (B - E F (F.coneRays σ j_s) (F.edgeStep τ m_r)) + d_sl = 0 at h0
    linarith
  have hedge_pt : ∀ t : ℝ, 0 ≤ t → t ≤ (L.edgeLength τ m_r : ℝ) →
      twoFacePtR L σ j_s j_r ((B : ℝ) + t * (d_sl : ℝ)) t ∈ L.toSet := by
    intro t ht0 htle
    have hmem := edge_point_mem L τ m_r ht0 htle
    have heq : toReal (L.vertex τ) + t • toReal (F.edgeStep τ m_r)
        = twoFacePtR L σ j_s j_r ((B : ℝ) + t * (d_sl : ℝ)) t := by
      rw [← chartPtR_coords L σ (toReal (L.vertex τ) + t • toReal (F.edgeStep τ m_r))]
      unfold twoFacePtR; congr 1; ext l
      rw [DR_add_smul_int, DR_toReal]
      by_cases hls : l = j_s
      · subst l; simp only [ite_true, hτ_s, hE_s]; push_cast; ring
      · by_cases hlr : l = j_r
        · subst l; simp only [hls, ite_false, ite_true, hτ_other j_r hne.symm, hE_r]; push_cast; ring
        · simp only [hls, hlr, ite_false, hτ_other l hls, hE_other l hls hlr]; push_cast; ring
    rwa [← heq]
  set ℓ := L.edgeLength τ m_r
  have hℓ_pos : 1 ≤ ℓ := L.edgeLength_pos τ m_r
  by_cases hℓ2 : 2 ≤ ℓ
  · refine ⟨((B + 2 * d_sl : ℤ) : ℝ), by exact_mod_cast (by omega : B + 2 * d_sl - 1 ≤ B + 2 * d_sl), ?_⟩
    have h := hedge_pt 2 (by norm_num) (by exact_mod_cast hℓ2)
    push_cast at h ⊢; simpa [mul_comm] using h
  · have hℓ1 : ℓ = 1 := by omega
    set ρ := F.adj τ m_r
    obtain ⟨m_opp, hm_opp⟩ := F.adj_shares τ m_r (oppIdx F σ j_s) hm_opp_ne
    change F.coneRays ρ m_opp = r_opp at hm_opp
    set e_next := F.edgeStep ρ m_opp
    have hρ_eq : L.vertex ρ = L.vertex τ + F.edgeStep τ m_r := by
      simpa [ρ, ℓ, hℓ1] using L.vertex_adj_eq τ m_r
    have hρ_s : D L (F.coneRays σ j_s) (L.vertex ρ) = B + d_sl := by
      rw [hρ_eq, D_add, hτ_s, hE_s]; ring
    have hρ_r : D L (F.coneRays σ j_r) (L.vertex ρ) = 1 := by
      rw [hρ_eq, D_add, hτ_other j_r hne.symm, hE_r]; ring
    have hρ_other : ∀ l : Fin d, l ≠ j_s → l ≠ j_r → D L (F.coneRays σ l) (L.vertex ρ) = 0 := by
      intro l hls hlr; rw [hρ_eq, D_add, hτ_other l hls, hE_other l hls hlr]; ring
    have hEn_other : ∀ l : Fin d, l ≠ j_s → l ≠ j_r → E F (F.coneRays σ l) e_next = 0 := by
      intro l hls hlr
      obtain ⟨m_l, hm_l⟩ := F.adj_shares σ j_s l hls
      have hm_ne : m_l ≠ m_r := fun e => hlr (F.coneRays_injective σ (hm_l.symm.trans (e ▸ hm_r)))
      obtain ⟨n_l, hn_l⟩ := F.adj_shares τ m_r m_l hm_ne
      have hn_eq : F.coneRays ρ n_l = F.coneRays σ l := hn_l.trans hm_l
      have hn_ne : n_l ≠ m_opp := fun e =>
        oppRay_ne_coneRays F σ j_s l (by rw [← hn_eq, e, hm_opp])
      rw [← hn_eq]; simpa [E, e_next, hn_ne] using F.intPairing_coneRay_edgeStep ρ n_l m_opp
    set a' : ℤ := -E F (F.coneRays σ j_s) e_next
    set b' : ℤ := -E F (F.coneRays σ j_r) e_next
    have hdet : d_sl * b' - a' = 1 := by
      have h1 : D L r_opp (L.vertex ρ + e_next) = 1 := by
        rw [← hm_opp, D_add, D_tight]
        change 0 - intPairing (F.ray (F.coneRays ρ m_opp)) (F.edgeStep ρ m_opp) = 1
        rw [F.intPairing_coneRay_edgeStep]; simp
      rw [D_oppRay_eq L σ j_s] at h1
      have hs' : D L (F.coneRays σ j_s) (L.vertex ρ + e_next) = B + d_sl + a' := by
        rw [D_add, hρ_s]; dsimp only [a']; ring
      have hsum : ∑ l ∈ Finset.univ.erase j_s,
          (-E F r_opp (F.edgeStep σ l)) * D L (F.coneRays σ l) (L.vertex ρ + e_next) = d_sl * (1 + b') := by
        have hterm : ∀ l ∈ Finset.univ.erase j_s,
            (-E F r_opp (F.edgeStep σ l)) * D L (F.coneRays σ l) (L.vertex ρ + e_next)
              = if l = j_r then d_sl * (1 + b') else 0 := by
          intro l hl
          have hls : l ≠ j_s := (Finset.mem_erase.mp hl).1
          rw [D_add]
          by_cases hlr : l = j_r
          · subst l; simp only [ite_true, hρ_r]; dsimp only [d_sl, b', r_opp]; ring
          · simp only [hlr, ite_false, hρ_other l hls hlr, hEn_other l hls hlr]; ring
        rw [Finset.sum_congr rfl hterm]
        have hmem : j_r ∈ Finset.univ.erase j_s := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        simp [hmem]
      rw [hs', hsum] at h1
      change B - (B + d_sl + a') + d_sl * (1 + b') = 1 at h1; linarith
    have hb'_pos : 1 ≤ b' := by
      set pt12 := twoFacePtR L σ j_s j_r 1 2
      have hexp := DR_expand_at_cone L ρ (F.coneRays σ j_r) pt12
      have hlhs : DR L (F.coneRays σ j_r) pt12 = 2 := by
        dsimp only [pt12, twoFacePtR]; rw [DR_chartPtR_coneRay]; simp [hne.symm]
      rw [hlhs, hρ_r] at hexp
      have hterm_le : ∀ k : Fin d,
          (-(E F (F.coneRays σ j_r) (F.edgeStep ρ k)) : ℝ) * DR L (F.coneRays ρ k) pt12
            ≤ if k = m_opp then (b' : ℝ) * DR L r_opp pt12 else 0 := by
        intro k
        by_cases hk_opp : k = m_opp
        · subst k; simp only [ite_true, hm_opp]; dsimp only [b', e_next]; push_cast; exact le_rfl
        · simp only [hk_opp, ite_false]
          rcases adj_coneRays_eq_opp_or_shared F τ m_r k with rfl | ⟨m, hm_ne, hkm⟩
          · have hret := edgeStep_adj_oppIdx L τ m_r
            have hE_ret : E F (F.coneRays σ j_r) (F.edgeStep ρ (oppIdx F τ m_r)) = 1 := by
              rw [hret]; change intPairing (F.ray (F.coneRays σ j_r)) (-F.edgeStep τ m_r) = 1
              rw [intPairing_neg_right]; unfold E at hE_r; omega
            rw [hE_ret]
            have hnn : 0 ≤ DR L (F.coneRays ρ (oppIdx F τ m_r)) pt12 := mem_toSet_iff_DR.mp h12 _
            push_cast; linarith
          · rcases adj_coneRays_eq_opp_or_shared F σ j_s m with rfl | ⟨l, hls, hml⟩
            · exfalso; exact hk_opp (F.coneRays_injective ρ (by rw [hkm, hm_opp]; rfl))
            · have hlr : l ≠ j_r := fun e =>
                hm_ne (F.coneRays_injective τ ((e ▸ hml).trans hm_r.symm))
              have hzero : DR L (F.coneRays ρ k) pt12 = 0 := by
                rw [hkm, hml]; dsimp only [pt12, twoFacePtR]; rw [DR_chartPtR_coneRay]; simp [hls, hlr]
              rw [hzero, mul_zero]
      have hsum_le : ∑ k : Fin d,
            (-(E F (F.coneRays σ j_r) (F.edgeStep ρ k)) : ℝ) * DR L (F.coneRays ρ k) pt12
          ≤ (b' : ℝ) * DR L r_opp pt12 := by
        calc _ ≤ ∑ k : Fin d, (if k = m_opp then (b' : ℝ) * DR L r_opp pt12 else 0) :=
              Finset.sum_le_sum fun k _ => hterm_le k
          _ = (b' : ℝ) * DR L r_opp pt12 := by simp
      have hropp_nn : 0 ≤ DR L r_opp pt12 := mem_toSet_iff_DR.mp h12 r_opp
      have hb'r_pos : (0 : ℝ) < (b' : ℝ) * DR L r_opp pt12 := by push_cast at hexp; linarith
      have hb'r_gt : (0 : ℝ) < (b' : ℝ) := by
        by_contra hle; push Not at hle; nlinarith
      have : (0 : ℤ) < b' := by exact_mod_cast hb'r_gt
      omega
    have hb'_rpos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b')
    have hb'_rne : (b' : ℝ) ≠ 0 := ne_of_gt hb'_rpos
    let lam : ℝ := 1 / (b' : ℝ)
    have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hb'_rpos)
    have hlam1 : lam ≤ 1 := (div_le_one hb'_rpos).mpr (by exact_mod_cast hb'_pos)
    have hlen1 : (1 : ℝ) ≤ (L.edgeLength ρ m_opp : ℝ) := by exact_mod_cast L.edgeLength_pos ρ m_opp
    have hpt_mem : toReal (L.vertex ρ) + lam • toReal e_next ∈ L.toSet :=
      edge_point_mem L ρ m_opp hlam0 (hlam1.trans hlen1)
    have hpt_eq : toReal (L.vertex ρ) + lam • toReal e_next
        = twoFacePtR L σ j_s j_r ((B : ℝ) + (d_sl : ℝ) + (a' : ℝ) / (b' : ℝ)) 2 := by
      rw [← chartPtR_coords L σ (toReal (L.vertex ρ) + lam • toReal e_next)]
      unfold twoFacePtR; congr 1; ext l
      rw [DR_add_smul_int, DR_toReal]
      by_cases hls : l = j_s
      · subst l; simp only [ite_true, hρ_s]
        have he : E F (F.coneRays σ j_s) e_next = -a' := by dsimp only [a']; ring
        rw [he]; dsimp only [lam]; push_cast; field_simp [hb'_rne]; ring
      · by_cases hlr : l = j_r
        · subst l; simp only [hls, ite_false, ite_true, hρ_r]
          have he : E F (F.coneRays σ j_r) e_next = -b' := by dsimp only [b']; ring
          rw [he]; dsimp only [lam]; push_cast; field_simp [hb'_rne]; ring
        · simp only [hls, hlr, ite_false, hρ_other l hls hlr, hEn_other l hls hlr]; push_cast; ring
    refine ⟨(B : ℝ) + (d_sl : ℝ) + (a' : ℝ) / (b' : ℝ), ?_, hpt_eq ▸ hpt_mem⟩
    have hdet_r : (d_sl : ℝ) * (b' : ℝ) - (a' : ℝ) = 1 := by exact_mod_cast hdet
    have hquot : (a' : ℝ) / (b' : ℝ) = (d_sl : ℝ) - 1 / (b' : ℝ) := by
      field_simp [hb'_rne]; linarith
    have hinv_le : 1 / (b' : ℝ) ≤ 1 := (div_le_one hb'_rpos).mpr (by exact_mod_cast hb'_pos)
    push_cast; linarith

/-- **Lemma `incline` (Common far facet of `{t = 0}` when `b = 0`):**
    For `T : TriConfig F` with `T.b = 0`, `0 ≤ T.c`, and `T.a P = 1 ∨ T.a Q = 1`:
    all three pure `x`-axes end on the exact same global far facet `W = T.primRay j₀`,
    and shifting the normalization label `j₀ → j` shifts `(xLen, p, β)` exactly by `β j₀ j`. -/
theorem zero_incline_far_facet (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (ha1 : T.a P = 1 ∨ T.a Q = 1) (j₀ : Fin 3) :
    (∀ j : Fin 3, T.primRay j = T.primRay j₀) ∧
    (∀ M : SmoothPolytopeD F, ∀ j : Fin 3, T.xLen M j = T.xLen M j₀ + T.β j₀ j * T.a M) ∧
    (∀ j : Fin 3, T.p j = T.p j₀ + T.β j₀ j * T.c) ∧
    (∀ j r : Fin 3, T.β j r = T.β j₀ r - T.β j₀ j) := by
  obtain ⟨L₀, ha₀⟩ : ∃ L₀ : SmoothPolytopeD F, T.a L₀ = 1 := by
    rcases ha1 with hP | hQ; exact ⟨P, hP⟩; exact ⟨Q, hQ⟩
  set W := T.primRay j₀
  have hpure_t : ∀ σ : F.ConeIdx, (∃ l : Fin 4, F.coneRays σ l = T.tRay) →
      ∃ lab : Fin 3, ∀ i : Fin 3, i ≠ lab → D L₀ (T.yRay i) (L₀.vertex σ) = 0 := by
    rintro σ ⟨l, hl⟩
    have ht0 : D L₀ T.tRay (L₀.vertex σ) = 0 := by rw [← hl, D_tight]
    have hsum := T.mass_sum L₀ (L₀.vertex σ)
    rw [ha₀, hb0, ht0, zero_mul, mul_zero, add_zero, add_zero, Fin.sum_univ_three] at hsum
    have h0 := InP.vert L₀ σ (T.yRay 0)
    have h1 := InP.vert L₀ σ (T.yRay 1)
    have h2 := InP.vert L₀ σ (T.yRay 2)
    by_cases h0p : D L₀ (T.yRay 0) (L₀.vertex σ) = 1
    · exact ⟨0, fun i hi => by fin_cases i <;> simp_all <;> omega⟩
    · by_cases h1p : D L₀ (T.yRay 1) (L₀.vertex σ) = 1
      · exact ⟨1, fun i hi => by fin_cases i <;> simp_all <;> omega⟩
      · exact ⟨2, fun i hi => by fin_cases i <;> simp_all <;> omega⟩
  have hprim_all : ∀ j : Fin 3, T.primRay j = W := by
    intro j
    by_cases hj : j = j₀
    · subst hj; rfl
    · set hi0 := T.wCone j₀
      set mj := T.wYIdx j₀ j hj
      set τ := F.adj hi0 mj
      have hτ_t : ∃ m, F.coneRays τ m = T.tRay := by
        obtain ⟨m, hm⟩ := F.adj_shares hi0 mj (T.wTIdx j₀) (T.wTIdx_ne_wYIdx hj)
        exact ⟨m, hm.trans (T.coneRays_wTIdx j₀)⟩
      have hτ_W : ∃ m, F.coneRays τ m = W := by
        obtain ⟨m, hm⟩ := F.adj_shares hi0 mj (T.wXIdx j₀) (T.wXIdx_ne_wYIdx hj)
        exact ⟨m, hm.trans (T.coneRays_wXIdx j₀)⟩
      have hτ_not_yj : ∀ l : Fin 4, F.coneRays τ l ≠ T.yRay j := fun l => by
        rw [← T.coneRays_wYIdx j₀ j hj]; exact F.adj_not_mem hi0 mj l
      obtain ⟨lab, hlab⟩ := hpure_t τ hτ_t
      have hlab_eq : lab = j := by
        by_contra hne
        obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero (hlab j (Ne.symm hne))
        exact hτ_not_yj l hl
      subst lab
      have hW_ne_y0 : W ≠ T.yRay j₀ := by
        intro e
        have hhi0_t : D L₀ T.tRay (L₀.vertex hi0) = 0 := by rw [← T.coneRays_wTIdx j₀, D_tight]
        have hhi0_y : ∀ r : Fin 3, r ≠ j₀ → D L₀ (T.yRay r) (L₀.vertex hi0) = 0 := fun r hr => by
          rw [← T.coneRays_wYIdx j₀ r hr, D_tight]
        have hsum := T.mass_sum L₀ (L₀.vertex hi0)
        rw [ha₀, hb0, hhi0_t, zero_mul, mul_zero, add_zero, add_zero,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hsum
        have hrest : ∑ r ∈ Finset.univ.erase j₀, D L₀ (T.yRay r) (L₀.vertex hi0) = 0 :=
          Finset.sum_eq_zero fun r hr => hhi0_y r (Finset.mem_erase.mp hr).1
        have hW0 : D L₀ W (L₀.vertex hi0) = 0 := by
          dsimp only [W]; rw [← T.coneRays_wXIdx j₀, D_tight]
        rw [e] at hW0; linarith
      obtain ⟨k, hkj₀, hkj, _⟩ := fin3_third hj
      have hW_not_base : ∀ l : Fin 4, F.coneRays (T.baseCone j) l ≠ W := by
        intro l hl
        let π := T.chartPerm j j₀ k (Ne.symm hj) hkj hkj₀.symm
        obtain ⟨m, rfl⟩ := π.surjective l
        have hπ := T.coneRays_chartPerm j j₀ k (Ne.symm hj) hkj hkj₀.symm
        dsimp only at hπ
        fin_cases m
        · change F.coneRays (T.baseCone j) (π 0) = W at hl
          rw [hπ.1] at hl
          exact oppRay_ne_coneRays F (T.baseCone j₀) (T.xIdx j₀) (T.xIdx j₀) (by rw [T.coneRays_xIdx j₀, hl]; rfl)
        · change F.coneRays (T.baseCone j) (π 1) = W at hl
          rw [hπ.2.1] at hl
          exact oppRay_ne_coneRays F (T.baseCone j₀) (T.xIdx j₀) (T.tIdx j₀) (by rw [T.coneRays_tIdx j₀, hl]; rfl)
        · change F.coneRays (T.baseCone j) (π 2) = W at hl
          rw [hπ.2.2.1] at hl
          exact hW_ne_y0 hl.symm
        · change F.coneRays (T.baseCone j) (π 3) = W at hl
          rw [hπ.2.2.2] at hl
          exact oppRay_ne_coneRays F (T.baseCone j₀) (T.xIdx j₀) (T.yIdx j₀ k hkj₀)
            (by rw [T.coneRays_yIdx j₀ k hkj₀, hl]; rfl)
      have hW_pos_base : 0 < D L₀ W (L₀.vertex (T.baseCone j)) := by
        have := L₀.vertex_strict (T.baseCone j) W hW_not_base; unfold D; omega
      obtain ⟨mtτ, hmtτ⟩ := hτ_t
      obtain ⟨mWτ, hmWτ⟩ := hτ_W
      have hτ_eq : L₀.vertex τ = L₀.vertex (T.baseCone j) +
          D L₀ T.xRay (L₀.vertex τ) • F.edgeStep (T.baseCone j) (T.xIdx j) := by
        have hc := chartPt_coords L₀ (T.baseCone j) (L₀.vertex τ)
        have hfun : (fun l : Fin 4 => D L₀ (F.coneRays (T.baseCone j) l) (L₀.vertex τ))
            = (fun l : Fin 4 => if l = T.xIdx j then D L₀ T.xRay (L₀.vertex τ) else 0) := by
          ext l
          let π := T.chartPerm j j₀ k (Ne.symm hj) hkj hkj₀.symm
          obtain ⟨m, rfl⟩ := π.surjective l
          have hπ := T.coneRays_chartPerm j j₀ k (Ne.symm hj) hkj hkj₀.symm
          dsimp only at hπ
          fin_cases m
          · change D L₀ (F.coneRays (T.baseCone j) (T.xIdx j)) _ =
              if T.xIdx j = T.xIdx j then D L₀ T.xRay (L₀.vertex τ) else 0
            simp [T.coneRays_xIdx j]
          · change D L₀ (F.coneRays (T.baseCone j) (T.tIdx j)) _ =
              if T.tIdx j = T.xIdx j then D L₀ T.xRay (L₀.vertex τ) else 0
            simp [(T.xIdx_ne_tIdx j).symm, T.coneRays_tIdx j, ← hmtτ, D_tight]
          · change D L₀ (F.coneRays (T.baseCone j) (T.yIdx j j₀ (Ne.symm hj))) _ =
              if T.yIdx j j₀ (Ne.symm hj) = T.xIdx j then D L₀ T.xRay (L₀.vertex τ) else 0
            simp [(T.xIdx_ne_yIdx (Ne.symm hj)).symm, T.coneRays_yIdx j j₀ (Ne.symm hj),
              hlab j₀ (Ne.symm hj)]
          · change D L₀ (F.coneRays (T.baseCone j) (T.yIdx j k hkj)) _ =
              if T.yIdx j k hkj = T.xIdx j then D L₀ T.xRay (L₀.vertex τ) else 0
            simp [(T.xIdx_ne_yIdx hkj).symm, T.coneRays_yIdx j k hkj, hlab k hkj]
        rw [hfun] at hc; simpa [chartPt] using hc.symm
      set kx := D L₀ T.xRay (L₀.vertex τ)
      have hτ_W0 : D L₀ W (L₀.vertex τ) = 0 := by rw [← hmWτ, D_tight]
      have hkx_pos : 1 ≤ kx := by
        by_contra h0
        have hkx0 : kx = 0 := by have := InP.vert L₀ τ T.xRay; omega
        rw [hkx0, zero_smul, add_zero] at hτ_eq; rw [hτ_eq] at hτ_W0; omega
      have hkx_le : kx ≤ L₀.edgeLength (T.baseCone j) (T.xIdx j) := by
        have hnn := InP.vert L₀ τ (oppRay F (T.baseCone j) (T.xIdx j))
        rw [hτ_eq, D_add, E_smul, D_oppRay_eq_edgeLength, E_oppRay_edgeStep, mul_one] at hnn; omega
      have hEW_eq : D L₀ W (L₀.vertex (T.baseCone j)) = kx * E F W (F.edgeStep (T.baseCone j) (T.xIdx j)) := by
        rw [hτ_eq, D_add, E_smul] at hτ_W0; omega
      have hEW_pos : 1 ≤ E F W (F.edgeStep (T.baseCone j) (T.xIdx j)) := by nlinarith
      have hhi_W : D L₀ W (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j)))
          = D L₀ W (L₀.vertex (T.baseCone j)) -
            L₀.edgeLength (T.baseCone j) (T.xIdx j) * E F W (F.edgeStep (T.baseCone j) (T.xIdx j)) := by
        rw [L₀.vertex_adj_eq, D_add, E_smul]
      have hhi_W_nn := InP.vert L₀ (F.adj (T.baseCone j) (T.xIdx j)) W
      have hhi_W0 : D L₀ W (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j))) = 0 := by nlinarith
      exact (eq_oppRay_of_tight_adj hW_pos_base hhi_W0).symm
  have hxLen_shift : ∀ M : SmoothPolytopeD F, ∀ j : Fin 3, T.xLen M j = T.xLen M j₀ + T.β j₀ j * T.a M := by
    intro M j
    have h1 := T.D_primRay_eq M j (T.purePt M j 0 0)
    have h2 := T.D_primRay_eq M j₀ (T.purePt M j 0 0)
    rw [hprim_all j] at h1
    rw [T.D_xRay_purePt, T.D_tRay_purePt] at h1 h2
    have hs1 : ∑ r : Fin 3, T.β j r * D M (T.yRay r) (T.purePt M j 0 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [T.D_yRay_purePt_ne M hrj, mul_zero]
    have hs2 : ∑ r : Fin 3, T.β j₀ r * D M (T.yRay r) (T.purePt M j 0 0) = T.β j₀ j * T.a M := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), T.D_yRay_purePt_self, hb0]
      have hrest : ∑ r ∈ Finset.univ.erase j, T.β j₀ r * D M (T.yRay r) (T.purePt M j 0 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by rw [T.D_yRay_purePt_ne M (Finset.mem_erase.mp hr).1, mul_zero]
      rw [hrest]; ring
    rw [hs1] at h1; rw [hs2] at h2; dsimp only [W] at h1; linarith
  have hp_shift : ∀ j : Fin 3, T.p j = T.p j₀ + T.β j₀ j * T.c := by
    intro j
    have h1 := T.D_primRay_eq L₀ j (T.purePt L₀ j 0 1)
    have h2 := T.D_primRay_eq L₀ j₀ (T.purePt L₀ j 0 1)
    rw [hprim_all j] at h1
    rw [T.D_xRay_purePt, T.D_tRay_purePt] at h1 h2
    have hs1 : ∑ r : Fin 3, T.β j r * D L₀ (T.yRay r) (T.purePt L₀ j 0 1) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [T.D_yRay_purePt_ne L₀ hrj, mul_zero]
    have hs2 : ∑ r : Fin 3, T.β j₀ r * D L₀ (T.yRay r) (T.purePt L₀ j 0 1) = T.β j₀ j * (T.a L₀ + T.c) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), T.D_yRay_purePt_self, hb0]
      have hrest : ∑ r ∈ Finset.univ.erase j, T.β j₀ r * D L₀ (T.yRay r) (T.purePt L₀ j 0 1) = 0 :=
        Finset.sum_eq_zero fun r hr => by rw [T.D_yRay_purePt_ne L₀ (Finset.mem_erase.mp hr).1, mul_zero]
      rw [hrest]; ring
    rw [hs1, hxLen_shift L₀ j] at h1; rw [hs2] at h2; nlinarith
  have hβ_shift : ∀ j r : Fin 3, T.β j r = T.β j₀ r - T.β j₀ j := by
    intro j r
    by_cases hrj : r = j
    · subst hrj; simp
    · let q := L₀.vertex (T.baseCone j) + F.edgeStep (T.baseCone j) (T.yIdx j r hrj)
      have hsl : ∀ m : Fin 4, D L₀ (F.coneRays (T.baseCone j) m) q = if m = T.yIdx j r hrj then 1 else 0 := by
        intro m; dsimp only [q]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hqx : D L₀ T.xRay q = 0 := by rw [← T.coneRays_xIdx j, hsl]; simp [T.xIdx_ne_yIdx hrj]
      have hqt : D L₀ T.tRay q = 0 := by rw [← T.coneRays_tIdx j, hsl]; simp [T.tIdx_ne_yIdx hrj]
      have hqr : D L₀ (T.yRay r) q = 1 := by rw [← T.coneRays_yIdx j r hrj, hsl]; simp
      have hqo : ∀ u : Fin 3, u ≠ j → u ≠ r → D L₀ (T.yRay u) q = 0 := fun u huj hur => by
        rw [← T.coneRays_yIdx j u huj, hsl]; simp [T.yIdx_ne_yIdx huj hrj hur]
      have hqj : D L₀ (T.yRay j) q = T.a L₀ - 1 := by
        have hm := T.mass_sum L₀ q
        rw [hb0, hqt, zero_mul, mul_zero, add_zero, add_zero] at hm
        obtain ⟨u, huj, hur, _⟩ := fin3_third hrj
        rw [fin3_sum_three hrj huj hur.symm, hqr, hqo u huj hur] at hm; omega
      have h1 := T.D_primRay_eq L₀ j q
      have h2 := T.D_primRay_eq L₀ j₀ q
      rw [hprim_all j] at h1
      obtain ⟨u, huj, hur, _⟩ := fin3_third hrj
      rw [hqx, hqt, fin3_sum_three hrj huj hur.symm, T.β_self, hqr, hqo u huj hur,
        hxLen_shift L₀ j] at h1
      rw [hqx, hqt, fin3_sum_three hrj huj hur.symm, hqj, hqr, hqo u huj hur] at h2
      nlinarith
  exact ⟨hprim_all, hxLen_shift, hp_shift, hβ_shift⟩

/-- **Lemma `incline` (Full First Strip & `H_t ≥ 3`, Section 4.1 / Eq. `\eqref{stripineq}`):**
    When `T.b = 0`, `0 ≤ T.c`, and `T.a P = 1 ∨ T.a Q = 1`:
    1. For every `L : SmoothPolytopeD F` and normalization label `j₀`, every real `(x, t, y)`
       with `0 ≤ t ≤ 1`, `y ≥ 0`, `∑ y_r = a_L + c*t`, and `0 ≤ x ≤ B_L + p*t + ∑ d_r y_r`
       lies in `L.toSet` (and similarly for integers),
    2. Either `Split P Q z` (via `first_strip_split_of_Ht_le_2`) OR `3 ≤ D (P.add Q) T.tRay z`! -/
theorem zero_first_strip (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 0 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1) (hz : InP (P.add Q) z)
    (j₀ : Fin 3) :
    (∀ L : SmoothPolytopeD F, ∀ (t x : ℝ) (y : Fin 3 → ℝ),
      0 ≤ t → t ≤ 1 → (∀ r : Fin 3, 0 ≤ y r) →
      (∑ r : Fin 3, y r = (T.a L : ℝ) + (T.c : ℝ) * t) →
      0 ≤ x → x ≤ (T.xLen L j₀ : ℝ) + (T.p j₀ : ℝ) * t + ∑ r : Fin 3, (T.β j₀ r : ℝ) * y r →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
        ∀ r : Fin 3, DR L (T.yRay r) pt = y r) ∧
    (Split P Q z ∨ 3 ≤ D (P.add Q) T.tRay z) := by
  obtain ⟨hprim_all, _, _, _⟩ := T.zero_incline_far_facet hb0 ha1 0
  set W := T.primRay 0
  -- Build a fan permutation putting `(tRay, yRay 1, yRay 2, xRay)` at slots `(0, 1, 2, 3)` of `baseCone 0`.
  let π0 : Fin 4 ≃ Fin 4 := equivOfFour (T.tIdx 0) (T.yIdx 0 1 (by decide)) (T.yIdx 0 2 (by decide)) (T.xIdx 0)
    (T.tIdx_ne_yIdx (by decide)) (T.tIdx_ne_yIdx (by decide)) (T.xIdx_ne_tIdx 0).symm
    (T.yIdx_ne_yIdx (by decide) (by decide) (by decide))
    (T.xIdx_ne_yIdx (by decide)).symm (T.xIdx_ne_yIdx (by decide)).symm
  let perm : F.ConeIdx → Equiv.Perm (Fin 4) := fun σ => if σ = T.baseCone 0 then π0 else Equiv.refl (Fin 4)
  let F' := permuteFanZ F perm
  have hσ₀_0 : F'.coneRays (T.baseCone 0) 0 = T.tRay := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 0) = T.tRay
    simp [perm, π0, T.coneRays_tIdx 0]
  have hσ₀_1 : F'.coneRays (T.baseCone 0) 1 = T.yRay 1 := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 1) = T.yRay 1
    simp [perm, π0, T.coneRays_yIdx 0 1 (by decide)]
  have hσ₀_2 : F'.coneRays (T.baseCone 0) 2 = T.yRay 2 := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 2) = T.yRay 2
    simp [perm, π0, T.coneRays_yIdx 0 2 (by decide)]
  have hσ₀_3 : F'.coneRays (T.baseCone 0) 3 = T.xRay := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 3) = T.xRay
    simp [perm, π0, T.coneRays_xIdx 0]
  have hstrip_L : ∀ L : SmoothPolytopeD F,
      let L' := permutePolytopeZ L perm
      (∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ j : Fin 3,
        0 ≤ T.xLen L 0 + T.p 0 * t + T.β 0 j * (T.a L + T.c * t)) ∧
      (∀ (t x : ℝ) (y : Fin 3 → ℝ), 0 ≤ t → t ≤ 1 →
        (∀ r : Fin 3, 0 ≤ y r) → (∑ r : Fin 3, y r = (T.a L : ℝ) + (T.c : ℝ) * t) →
        0 ≤ x → x ≤ (T.xLen L 0 : ℝ) + (T.p 0 : ℝ) * t + ∑ r : Fin 3, (T.β 0 r : ℝ) * y r →
        chartPtR L' (T.baseCone 0) ![t, y 1, y 2, x] ∈ L'.toSet) := by
    intro L L'
    let hiCone : Fin 3 → F.ConeIdx := fun j => T.wCone j
    have hloT_ex : ∀ j : Fin 3, ∃ m : Fin 4, F'.coneRays (T.baseCone j) m = T.tRay := fun j =>
      ⟨(perm (T.baseCone j)).symm (T.tIdx j), by
        change F.coneRays (T.baseCone j) (perm (T.baseCone j) ((perm (T.baseCone j)).symm (T.tIdx j))) = T.tRay
        simp [T.coneRays_tIdx j]⟩
    have hhiT_ex : ∀ j : Fin 3, ∃ m : Fin 4, F'.coneRays (hiCone j) m = T.tRay := fun j =>
      ⟨(perm (hiCone j)).symm (T.wTIdx j), by
        change F.coneRays (hiCone j) (perm (hiCone j) ((perm (hiCone j)).symm (T.wTIdx j))) = T.tRay
        simp [hiCone, T.coneRays_wTIdx j]⟩
    refine first_strip_from_base_cones (F := F') L' (T.baseCone 0) T.yRay W
      (a_L := T.a L) (c := T.c) (B_L := T.xLen L 0) (p := T.p 0) (d := T.β 0)
      (T.a_pos L) hc hσ₀_1 hσ₀_2
      (fun q => by
        rw [hσ₀_0]; simp only [L', D_permutePolytopeZ]
        simpa [hb0] using T.mass_sum L q)
      (fun q => by
        rw [hσ₀_0, hσ₀_3]; simp only [L', D_permutePolytopeZ]
        have := T.D_primRay_eq L 0 q; dsimp only [W]; linarith)
      T.baseCone hiCone
      (fun j => Classical.choose (hloT_ex j)) (fun j => Classical.choose (hhiT_ex j))
      (fun j => (Classical.choose_spec (hloT_ex j)).trans hσ₀_0.symm)
      (fun j => (Classical.choose_spec (hhiT_ex j)).trans hσ₀_0.symm)
      (fun j => ⟨(perm (T.baseCone j)).symm (T.xIdx j), by
        rw [hσ₀_3]
        change F.coneRays (T.baseCone j) (perm (T.baseCone j) ((perm (T.baseCone j)).symm (T.xIdx j))) = T.xRay
        simp [T.coneRays_xIdx j]⟩)
      (fun j => ⟨(perm (hiCone j)).symm (T.wXIdx j), by
        change F.coneRays (hiCone j) (perm (hiCone j) ((perm (hiCone j)).symm (T.wXIdx j))) = W
        simp only [Equiv.apply_symm_apply, hiCone, T.coneRays_wXIdx j]
        exact hprim_all j⟩)
      (fun j i hij => ⟨(perm (T.baseCone j)).symm (T.yIdx j i hij), by
        change F.coneRays (T.baseCone j) (perm (T.baseCone j) ((perm (T.baseCone j)).symm _)) = T.yRay i
        simp [T.coneRays_yIdx j i hij]⟩)
      (fun j i hij => ⟨(perm (hiCone j)).symm (T.wYIdx j i hij), by
        change F.coneRays (hiCone j) (perm (hiCone j) ((perm (hiCone j)).symm _)) = T.yRay i
        simp [hiCone, T.coneRays_wYIdx j i hij]⟩)
  -- Convert normalization from `0` to arbitrary `j₀`.
  obtain ⟨_, hxShift, hpShift, hβShift⟩ := T.zero_incline_far_facet hb0 ha1 0
  constructor
  · intro L t x y ht0 ht1 hy0 hysum hx0 hxle
    have hcap_eq : (T.xLen L 0 : ℝ) + (T.p 0 : ℝ) * t + ∑ r : Fin 3, (T.β 0 r : ℝ) * y r =
        (T.xLen L j₀ : ℝ) + (T.p j₀ : ℝ) * t + ∑ r : Fin 3, (T.β j₀ r : ℝ) * y r := by
      have hx0' : (T.xLen L j₀ : ℝ) = (T.xLen L 0 : ℝ) + (T.β 0 j₀ : ℝ) * (T.a L : ℝ) := by
        exact_mod_cast hxShift L j₀
      have hp0' : (T.p j₀ : ℝ) = (T.p 0 : ℝ) + (T.β 0 j₀ : ℝ) * (T.c : ℝ) := by
        exact_mod_cast hpShift j₀
      have hsumβ : ∑ r : Fin 3, (T.β j₀ r : ℝ) * y r =
          (∑ r : Fin 3, (T.β 0 r : ℝ) * y r) - (T.β 0 j₀ : ℝ) * ∑ r : Fin 3, y r := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hr' : (T.β j₀ r : ℝ) = (T.β 0 r : ℝ) - (T.β 0 j₀ : ℝ) := by exact_mod_cast hβShift j₀ r
        rw [hr']; ring
      rw [hx0', hp0', hsumβ, hysum]; ring
    let L' := permutePolytopeZ L perm
    let pt := chartPtR L' (T.baseCone 0) ![t, y 1, y 2, x]
    have hpt_L : pt ∈ L.toSet := (hstrip_L L).2 t x y ht0 ht1 hy0 hysum hx0 (by linarith)
    have hpt_t : DR L T.tRay pt = t := by
      rw [← DR_permutePolytopeZ L perm, ← hσ₀_0]
      exact DR_chartPtR_coneRay L' (T.baseCone 0) ![t, y 1, y 2, x] 0
    have hpt_x : DR L T.xRay pt = x := by
      rw [← DR_permutePolytopeZ L perm, ← hσ₀_3]
      exact DR_chartPtR_coneRay L' (T.baseCone 0) ![t, y 1, y 2, x] 3
    have hpt_y1 : DR L (T.yRay 1) pt = y 1 := by
      rw [← DR_permutePolytopeZ L perm, ← hσ₀_1]
      exact DR_chartPtR_coneRay L' (T.baseCone 0) ![t, y 1, y 2, x] 1
    have hpt_y2 : DR L (T.yRay 2) pt = y 2 := by
      rw [← DR_permutePolytopeZ L perm, ← hσ₀_2]
      exact DR_chartPtR_coneRay L' (T.baseCone 0) ![t, y 1, y 2, x] 2
    have hpt_y0 : DR L (T.yRay 0) pt = y 0 := by
      have hm := T.mass_sum_real L pt
      rw [Fin.sum_univ_three, hb0, hpt_t, hpt_y1, hpt_y2] at hm
      rw [Fin.sum_univ_three] at hysum; push_cast at hm; linarith
    exact ⟨pt, hpt_L, hpt_x, hpt_t, fun r => by fin_cases r; exact hpt_y0; exact hpt_y1; exact hpt_y2⟩
  · by_cases hHt : D (P.add Q) T.tRay z ≤ 2
    · left
      rw [← split_permutePolytopeZ perm]
      have hint : ∀ L : SmoothPolytopeD F,
          ∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ y : Fin 3 → ℤ,
            (∀ r, 0 ≤ y r) → (∑ r : Fin 3, y r = T.a L + T.c * t) →
            ∀ x : ℤ, 0 ≤ x → x ≤ T.xLen L 0 + T.p 0 * t + ∑ r : Fin 3, T.β 0 r * y r →
            InP (permutePolytopeZ L perm) (chartPt (permutePolytopeZ L perm) (T.baseCone 0) ![t, y 1, y 2, x]) := by
        intro L t ht y hy0 hysum x hx0 hxle
        let σ₀' : F'.ConeIdx := T.baseCone 0
        change InP (permutePolytopeZ L perm) (chartPt (permutePolytopeZ L perm) σ₀' ![t, y 1, y 2, x])
        rw [inP_iff (F := F'), toReal_chartPtZ (F := F')]
        have hmem := (hstrip_L L).2 (t : ℝ) (x : ℝ) (fun r => (y r : ℝ))
          (by rcases ht with rfl | rfl <;> norm_num) (by rcases ht with rfl | rfl <;> norm_num)
          (fun r => by exact_mod_cast hy0 r)
          (by have h : ((∑ r : Fin 3, y r : ℤ) : ℝ) = ((T.a L + T.c * t : ℤ) : ℝ) := by exact_mod_cast hysum
              simpa [Int.cast_sum] using h)
          (by exact_mod_cast hx0)
          (by have h : (x : ℝ) ≤ ((T.xLen L 0 + T.p 0 * t + ∑ r : Fin 3, T.β 0 r * y r : ℤ) : ℝ) := by
                exact_mod_cast hxle
              simpa [Int.cast_sum] using h)
        convert hmem using 1; congr 1; ext k; fin_cases k <;> simp
      refine first_strip_split_of_Ht_le_2 (F := F') (permutePolytopeZ P perm) (permutePolytopeZ Q perm)
        (T.baseCone 0) (T.yRay 0) z ((inP_permutePolytopeZ perm).mpr hz)
        (T.a_pos P) (T.a_pos Q) hc (hstrip_L P).1 (hstrip_L Q).1 (hint P) (hint Q) ?_ ?_ ?_
      · rw [hσ₀_0, hσ₀_1, hσ₀_2, permutePolytopeZ_add]
        simp only [D_permutePolytopeZ]
        have hm := T.mass_sum (P.add Q) z
        rw [Fin.sum_univ_three, T.a_add, hb0, zero_mul, add_zero] at hm; exact hm
      · rw [hσ₀_0, hσ₀_1, hσ₀_2, hσ₀_3, permutePolytopeZ_add]
        simp only [D_permutePolytopeZ]
        have hWz := hz W
        have hWeq := T.D_primRay_eq (P.add Q) 0 z
        have hlen_add : T.xLen (P.add Q) 0 = T.xLen P 0 + T.xLen Q 0 := by
          simp only [xLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
        rw [hlen_add, Fin.sum_univ_three] at hWeq; dsimp only [W] at hWz; linarith
      · rw [hσ₀_0, permutePolytopeZ_add]; exact hHt
    · exact Or.inr (by omega)

end ZeroSetup

/-! ### 1. Section 11.1 — One Shared Label (`zero_one_shared_box`) -/

section OneShared

/-- **Section 11.1 (`zero_one_shared_box`):**
    When `b = 0`, `c ≥ 1`, `a_P = 1 ∨ a_Q = 1`, `l` is ordinary, `j` is shared, and `1 ≤ d_k = β j k`
    (so `k` is ordinary and `j` is the unique shared label), `plainTri` on `T.swap` shearing `s = j`
    places a valid unimodular 4D box at `T.baseCone l`! -/
theorem zero_one_shared_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hdk : 1 ≤ T.β j k) :
    HasBoxAt P Q z (T.baseCone l) := by
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j).1
  obtain ⟨hprim_all, hxShift, hpShift, _⟩ := T.zero_incline_far_facet hb0 ha1 j
  obtain ⟨_, hpr_t, hp_j, htLen_j, hβj_nn⟩ := T.shared_props (by omega) (by omega) hsh_j
  have hdl : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j hord_l
  -- `k` is ordinary since `xLen M k = xLen M j + β j k * a M ≥ 2` on both `P` and `Q`.
  have hord_k : T.IsOrdinary P Q k := by
    by_contra hsh_k
    have h1 := (T.shared_props (by omega) (by omega) hsh_k).1
    rcases h1 with hP1 | hQ1
    · have := hxShift P k; have := T.xLen_pos P j; have := T.a_pos P; nlinarith
    · have := hxShift Q k; have := T.xLen_pos Q j; have := T.a_pos Q; nlinarith
  have hord_u : ∀ u : Fin 3, u ≠ j → T.IsOrdinary P Q u := fun u huj => by
    rcases (show u = l ∨ u = k by omega) with rfl | rfl; exact hord_l; exact hord_k
  have hdu_pos : ∀ u : Fin 3, u ≠ j → 1 ≤ T.β j u := fun u huj => by
    rcases (show u = l ∨ u = k by omega) with rfl | rfl; exact hdl; exact hdk
  -- In both ordinary pure polygons (`l, k`), `(x = 2, t = 1) ∈ D_u(L)` on every `L`.
  have hpure_21 : ∀ (L : SmoothPolytopeD F) (u : Fin 3), u ≠ j → InP L (T.purePt L u 2 1) := by
    intro L u huj
    let y : Fin 3 → ℝ := fun r => if r = u then ((T.a L + T.c : ℤ) : ℝ) else 0
    have hy0 : ∀ r, 0 ≤ y r := fun r => by
      dsimp only [y]; split_ifs
      · exact_mod_cast (by have := T.a_pos L; omega : (0 : ℤ) ≤ T.a L + T.c)
      · exact le_rfl
    have hysum : ∑ r : Fin 3, y r = (T.a L : ℝ) + (T.c : ℝ) * 1 := by
      dsimp only [y]; rw [Finset.sum_ite_eq' Finset.univ u]; simp
    have hxle : (2 : ℝ) ≤ (T.xLen L j : ℝ) + (T.p j : ℝ) * 1 + ∑ r : Fin 3, (T.β j r : ℝ) * y r := by
      have hsy : ∑ r : Fin 3, (T.β j r : ℝ) * y r = (T.β j u : ℝ) * ((T.a L + T.c : ℤ) : ℝ) := by
        dsimp only [y]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]; simp
      rw [hsy, hp_j]
      have h1 : (2 : ℤ) ≤ T.xLen L j + (-1) * 1 + T.β j u * (T.a L + T.c) := by
        have := T.xLen_pos L j; have := T.a_pos L; have := hdu_pos u huj; nlinarith
      have h1r : ((2 : ℤ) : ℝ) ≤ ((T.xLen L j + (-1) * 1 + T.β j u * (T.a L + T.c) : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1r ⊢; linarith
    obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := hstrip L 1 2 y zero_le_one le_rfl hy0 hysum (by norm_num) hxle
    have heq : pt = T.purePtR L u 2 1 := T.eq_of_DR_tri_eq L u
      (by rw [hpx, T.DR_xRay_purePtR]) (by rw [hpt, T.DR_tRay_purePtR])
      (fun r hru => by rw [hpy r, T.DR_yRay_purePtR_ne L hru]; simp [y, hru])
    rw [inP_iff, T.toReal_purePt]; simpa [← heq] using hptL
  -- Properties of stops of any ordinary label `u ≠ j` in `T.swap` (`t` growing, `x` auxiliary):
  -- 1. Any level-1 stop forces `D = 1, p' = 0` AND no collapse (`¬ T.swap.CollapsesAt L u r`).
  -- 2. At ANY stop (level 0 or level 1), `D = 1`, `0 ≤ p'`, `∀ r, 0 ≤ β' u r`, and `1 ≤ β' u j`!
  have hstop_props : ∀ (L : SmoothPolytopeD F), (L = P ∨ L = Q) →
      ∀ (u : Fin 3) (huj : u ≠ j), T.swap.IsStop L u →
      T.swap.xLen L u = 1 ∧ 0 ≤ T.swap.p u ∧ 1 ≤ T.swap.β u j ∧
      (T.swap.IsStop1 L u → ¬ T.swap.CollapsesAt L u j huj.symm) := by
    intro L hL u huj hstop
    have hu11 : InP L (T.swap.purePt L u 1 1) := by
      rw [T.purePt_swap]; rcases hL with rfl | rfl; exact (hord_u u huj).1; exact (hord_u u huj).2
    have hu12 : InP L (T.swap.purePt L u 1 2) := by rw [T.purePt_swap]; exact hpure_21 L u huj
    have hD1_and_p0 : T.swap.xLen L u = 1 ∧ 0 ≤ T.swap.p u := by
      rcases hstop with h0 | h1
      · exact ⟨h0, by have := T.swap.pure_end1_ge_one L hu11; unfold IsStop0 at h0; omega⟩
      · have h2 : 0 ≤ T.swap.xLen L u - 1 + T.swap.p u * 2 := by
          have hnn := hu12 (T.swap.primRay u)
          rw [T.swap.D_primRay_eq, T.swap.D_xRay_purePt, T.swap.D_tRay_purePt] at hnn
          have hs : ∑ r : Fin 3, T.swap.β u r * D L (T.swap.yRay r) (T.swap.purePt L u 1 2) = 0 :=
            Finset.sum_eq_zero fun r _ => by
              by_cases hru : r = u
              · subst hru; simp
              · rw [T.swap.D_yRay_purePt_ne L hru, mul_zero]
          rw [hs] at hnn; omega
        have hDpos := T.swap.xLen_pos L u
        unfold IsStop1 at h1; omega
    obtain ⟨hD1, hp'0⟩ := hD1_and_p0
    -- Every `T.swap.β u r ≥ 0` by testing pure `r` at `(t = 1, x = 0)`!
    have hβ'nn : ∀ r : Fin 3, 0 ≤ T.swap.β u r := fun r => by
      by_cases hru : r = u
      · subst hru; simp
      · have hmem : T.swap.purePtR L r 1 0 ∈ L.toSet :=
          T.swap.purePtR_mem_xAxis L r zero_le_one (by exact_mod_cast T.swap.xLen_pos L r)
        have hnn := mem_toSet_iff_DR.mp hmem (T.swap.primRay u)
        rw [T.swap.DR_primRay_eq, hD1, T.swap.DR_xRay_purePtR, T.swap.DR_tRay_purePtR,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ r), T.swap.DR_yRay_purePtR_self] at hnn
        have hrest : ∑ w ∈ Finset.univ.erase r, (T.swap.β u w : ℝ) *
            DR L (T.swap.yRay w) (T.swap.purePtR L r 1 0) = 0 :=
          Finset.sum_eq_zero fun w hw => by
            rw [T.swap.DR_yRay_purePtR_ne L (Finset.mem_erase.mp hw).1, mul_zero]
        rw [hrest] at hnn
        have hac : (0 : ℝ) < (T.swap.a L : ℝ) + (T.swap.b : ℝ) * 1 + (T.swap.c : ℝ) * 0 := by
          rw [T.a_swap]; change 0 < (T.a L : ℝ) + (T.c : ℝ) * 1 + (T.b : ℝ) * 0
          have : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
          have : (1 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
          linarith
        have hβr : (0 : ℝ) ≤ (T.swap.β u r : ℝ) := by push_cast at hnn; nlinarith
        exact_mod_cast hβr
    -- Both coefficients cannot vanish (`primary_beta_not_both_zero` on `T.swap`).
    have hmax2 : T.swap.MaxXAtT0GeTwo L :=
      T.swap.maxXAtT0GeTwo_of_shared (by change 0 ≤ T.c; omega) (by change 0 ≤ T.b; omega) L
        ((T.isShared_swap P Q j).mpr hsh_j) ((T.isOrdinary_swap P Q l).mpr hord_l)
    have hno2xL : ¬ TwoPlanes4D L T.swap.tRay := by rcases hL with rfl | rfl; exact hno2xP; exact hno2xQ
    have hNL : ¬ SumTwoNarrow L := by rcases hL with rfl | rfl; exact hNP; exact hNQ
    obtain ⟨r₀, hr₀u, hβr₀⟩ := T.swap.primary_beta_not_both_zero L hmax2 hno2xL hNL hstop
    -- `1 ≤ T.swap.β u j` (otherwise singleton specifying `v ≠ j`, forcing `primRay' u = W`, contradiction!).
    have hβ'j : 1 ≤ T.swap.β u j := by
      by_contra hlt
      have hβ'j0 : T.swap.β u j = 0 := by have := hβ'nn j; omega
      obtain ⟨v, hvu, hvj, _⟩ := fin3_third huj.symm
      have hg_pure_j : ∀ t x : ℤ,
          D L (T.swap.primRay u) (T.swap.purePt L j t x) = 1 - t + T.swap.p u * x := by
        intro t x
        rw [T.swap.D_primRay_eq, hD1, T.swap.D_xRay_purePt, T.swap.D_tRay_purePt,
          fin3_sum_three huj.symm hvu hvj.symm, T.swap.β_self, hβ'j0,
          T.swap.D_yRay_purePt_ne L hvj]; ring
      have htLj1 : T.tLen L j = 1 := by
        have hnn := InP.vert L (F.adj (T.baseCone j) (T.tIdx j)) (T.swap.primRay u)
        have hv_eq : L.vertex (F.adj (T.baseCone j) (T.tIdx j)) = T.swap.purePt L j (T.tLen L j) 0 := by
          rw [T.purePt_swap]
          refine T.eq_of_D_tri_eq L j ?_ ?_ ?_
          · rw [T.D_xRay_purePt]
            obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
            rw [T.coneRays_xIdx j] at hm; rw [← hm, D_tight]
          · rw [T.D_tRay_purePt]; unfold tLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_tIdx j]
          · intro r hrj; rw [T.D_yRay_purePt_ne L hrj]
            obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j r hrj) (T.tIdx_ne_yIdx hrj).symm
            rw [T.coneRays_yIdx j r hrj] at hm; rw [← hm, D_tight]
        rw [hv_eq, hg_pure_j] at hnn; have := T.tLen_pos L j; omega
      have hg_pos : 0 < D L (T.swap.primRay u) (L.vertex (T.baseCone j)) := by
        have h0 : L.vertex (T.baseCone j) = T.swap.purePt L j 0 0 := by
          unfold purePt twoFacePt chartPt swap; simp
        rw [h0, hg_pure_j]; omega
      have hg_zero : D L (T.swap.primRay u) (L.vertex (F.adj (T.baseCone j) (T.tIdx j))) = 0 := by
        have hv_eq : L.vertex (F.adj (T.baseCone j) (T.tIdx j)) = T.swap.purePt L j 1 0 := by
          rw [← htLj1, T.purePt_swap]
          refine T.eq_of_D_tri_eq L j ?_ ?_ ?_
          · rw [T.D_xRay_purePt]
            obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
            rw [T.coneRays_xIdx j] at hm; rw [← hm, D_tight]
          · rw [T.D_tRay_purePt]; unfold tLen SmoothPolytopeD.edgeLength D; rw [T.coneRays_tIdx j]
          · intro r hrj; rw [T.D_yRay_purePt_ne L hrj]
            obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j r hrj) (T.tIdx_ne_yIdx hrj).symm
            rw [T.coneRays_yIdx j r hrj] at hm; rw [← hm, D_tight]
        rw [hv_eq, hg_pure_j]; ring
      have hg_eq_W : T.swap.primRay u = T.primRay j := by
        rw [hpr_t]; exact eq_oppRay_of_tight_adj hg_pos hg_zero
      -- Contradiction at `T.purePt L j 1 0`: `D L (primRay j) = 0`, while `D L (swap.primRay u) = 1 + p' ≥ 1`!
      have heval1 := hg_pure_j 0 1
      rw [hg_eq_W, T.purePt_swap, T.D_primRay_eq, T.D_xRay_purePt, T.D_tRay_purePt] at heval1
      have hxj1 : T.xLen L j = 1 := by rw [← htLen_j L, htLj1]
      have hs0 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L j 1 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hrj : r = j
          · subst hrj; simp
          · rw [T.D_yRay_purePt_ne L hrj, mul_zero]
      rw [hxj1, hs0] at heval1; omega
    -- No collapse at level-1 stop (`L.edgeLength (wCone' u) (wTIdx' u) ≥ 2` by testing `hu12`!).
    refine ⟨hD1, hp'0, hβ'j, fun hstop1 hcol => ?_⟩
    have hlt1 : L.edgeLength (T.swap.wCone u) (T.swap.wTIdx u) = 1 :=
      ((T.swap.collapsesAt_iff_fan L huj.symm).mp hcol).1
    have hp'eq0 : T.swap.p u = 0 := by unfold IsStop1 at hstop1; omega
    have hnn := hu12 (T.swap.secRay u)
    rw [T.swap.D_secRay_eq, hlt1, T.swap.D_tRay_purePt, T.swap.D_primRay_eq, hD1, hp'eq0,
      T.swap.D_xRay_purePt, T.swap.D_tRay_purePt] at hnn
    have hs1 : ∑ r : Fin 3, T.swap.β u r * D L (T.swap.yRay r) (T.swap.purePt L u 1 2) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hru : r = u
        · subst hru; simp
        · rw [T.swap.D_yRay_purePt_ne L hru, mul_zero]
    have hs2 : ∑ r : Fin 3, T.swap.cSec0 u r * D L (T.swap.yRay r) (T.swap.purePt L u 1 2) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hru : r = u
        · subst hru; simp
        · rw [T.swap.D_yRay_purePt_ne L hru, mul_zero]
    rw [hs1, hs2] at hnn; omega
  -- Helper: transfer for shared label `j` at `(x = 1, t = 2)` with `Y l ≥ 1, Y k ∈ {0, 1}, Y l + Y k ≥ 2`!
  have hshared_12 : ∀ (L : SmoothPolytopeD F) (Y : Fin 3 → ℤ),
      1 ≤ Y l → (Y k = 0 ∨ Y k = 1) → 2 ≤ Y l + Y k →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = 1 ∧ DR L T.tRay pt = 2 ∧
        DR L (T.yRay l) pt ≤ (Y l : ℝ) ∧ DR L (T.yRay k) pt ≤ (Y k : ℝ) := by
    intro L Y hYl1 hYk01 hYsum2
    have hB1 := T.xLen_pos L j
    by_cases hBd3 : 3 ≤ T.xLen L j + T.β j l
    · obtain ⟨pt, hptL, hpx, hpt, hptl, hptk⟩ := T.shared_transfer_of_sum_le (by omega) (by omega)
        L hsh_j hord_l (x := 1) (t := 2) zero_le_one (by norm_num) (by
          have h : ((3 : ℤ) : ℝ) ≤ ((T.xLen L j + T.β j l : ℤ) : ℝ) := by exact_mod_cast hBd3
          push_cast at h; linarith)
      have hYk0 : (0 : ℝ) ≤ (Y k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ Y k)
      exact ⟨pt, hptL, hpx, hpt, hptl.trans (by exact_mod_cast hYl1), by rw [hptk k hjk.symm hkl]; exact hYk0⟩
    · -- Critical case `B_L = 1, d_l = 1`: apply `several_height_criteria` at `T.baseCone j`!
      have hBL1 : T.xLen L j = 1 := by omega
      have hdl1 : T.β j l = 1 := by omega
      have htLj1 : T.tLen L j = 1 := by rw [htLen_j L, hBL1]
      -- Witness point: pure `l` at `t = 1, x = a_L + c` (`W = 0, y_k = 0, x + t = a_L + c + 1 ≥ 3`)!
      let y_wit : Fin 3 → ℝ := fun r => if r = l then ((T.a L + T.c : ℤ) : ℝ) else 0
      have hyw0 : ∀ r, 0 ≤ y_wit r := fun r => by
        dsimp only [y_wit]; split_ifs
        · exact_mod_cast (by have := T.a_pos L; omega : (0 : ℤ) ≤ T.a L + T.c)
        · exact le_rfl
      have hyw_sum : ∑ r : Fin 3, y_wit r = (T.a L : ℝ) + (T.c : ℝ) * 1 := by
        dsimp only [y_wit]; rw [Finset.sum_ite_eq' Finset.univ l]; simp
      have hxw_le : ((T.a L + T.c : ℤ) : ℝ) ≤
          (T.xLen L j : ℝ) + (T.p j : ℝ) * 1 + ∑ r : Fin 3, (T.β j r : ℝ) * y_wit r := by
        have hs : ∑ r : Fin 3, (T.β j r : ℝ) * y_wit r = ((T.a L + T.c : ℤ) : ℝ) := by
          dsimp only [y_wit]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp [hdl1]
        rw [hs, hBL1, hp_j]; push_cast; linarith
      obtain ⟨pt0, hpt0L, hpt0x, hpt0t, hpt0y⟩ := hstrip L 1 ((T.a L + T.c : ℤ) : ℝ) y_wit
        zero_le_one le_rfl hyw0 hyw_sum
        (by exact_mod_cast (by have := T.a_pos L; omega : (0 : ℤ) ≤ T.a L + T.c)) hxw_le
      have hpt0_W : DR L (T.primRay j) pt0 = 0 := by
        rw [T.DR_primRay_eq, hBL1, hp_j, hpt0x, hpt0t, fin3_sum_three hjl.symm hjk.symm hkl.symm,
          T.β_self, hdl1, hpt0y l, hpt0y k]
        simp [y_wit, hkl]; ring
      have hpt0_yk : DR L (T.yRay k) pt0 = 0 := by rw [hpt0y k]; simp [y_wit, hkl]
      have hpt0_sum : (3 : ℝ) ≤ DR L T.xRay pt0 + DR L T.tRay pt0 := by
        rw [hpt0x, hpt0t]
        have : (3 : ℤ) ≤ T.a L + T.c + 1 := by have := T.a_pos L; omega
        have hr : ((3 : ℤ) : ℝ) ≤ ((T.a L + T.c + 1 : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at hr ⊢; linarith
      -- Invoke `several_height_criteria` (`ι = {x, t}`, `κ = {l, k}`, `m = 1`, `z = ![1, 2]`).
      let πj := T.chartPerm j l k hjl.symm hjk.symm hkl.symm
      let e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
        { toFun := fun s => match s with
            | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
          invFun := fun i => match i with
            | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
          left_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      let split : Fin 2 ⊕ Fin 2 ≃ Fin 4 := e22.trans πj
      have hsp_x : F.coneRays (T.baseCone j) (split (Sum.inl 0)) = T.xRay := T.coneRays_xIdx j
      have hsp_t : F.coneRays (T.baseCone j) (split (Sum.inl 1)) = T.tRay := T.coneRays_tIdx j
      have hsp_l : F.coneRays (T.baseCone j) (split (Sum.inr 0)) = T.yRay l := T.coneRays_yIdx j l hjl.symm
      have hsp_k : F.coneRays (T.baseCone j) (split (Sum.inr 1)) = T.yRay k := T.coneRays_yIdx j k hjk.symm
      let β_vec : Fin 2 → ℤ := ![1, T.β j k]
      let Y_vec : Fin 2 → ℝ := ![(Y l : ℝ), (Y k : ℝ)]
      have hB_eq : ∑ r : Fin 2, (β_vec r : ℝ) * Y_vec r = ((Y l + T.β j k * Y k : ℤ) : ℝ) := by
        rw [Fin.sum_univ_two]; simp [β_vec, Y_vec]
      have hB_ge2 : (2 : ℝ) ≤ ∑ r : Fin 2, (β_vec r : ℝ) * Y_vec r := by
        rw [hB_eq]
        have h2 : (2 : ℤ) ≤ Y l + T.β j k * Y k := by
          rcases hYk01 with h0 | h1
          · rw [h0]; nlinarith
          · rw [h1]; nlinarith
        exact_mod_cast h2
      have hpt0_inF : pt0 ∈ {pt ∈ L.toSet | ∀ r : Fin 2, Y_vec r = 0 →
          DR L (F.coneRays (T.baseCone j) (split (Sum.inr r))) pt = 0} := by
        refine ⟨hpt0L, fun r hr0 => ?_⟩
        fin_cases r
        · exfalso; have h0 : (Y l : ℝ) = 0 := by simpa [Y_vec] using hr0
          have h1 : (1 : ℝ) ≤ (Y l : ℝ) := by exact_mod_cast hYl1
          linarith
        · change DR L (F.coneRays (T.baseCone j) (split (Sum.inr 1))) pt0 = 0
          rw [hsp_k]; exact hpt0_yk
      have hcrit := (several_height_criteria L (T.baseCone j) split (T.primRay j) 1 β_vec le_rfl
        (fun r => by fin_cases r; simp [β_vec]; simpa [β_vec] using hβj_nn k)
        (fun pt => by
          rw [Fin.sum_univ_two, Fin.sum_univ_two, hsp_x, hsp_t, hsp_l, hsp_k]
          simp only [β_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul]
          rw [T.DR_primRay_eq, hBL1, hp_j, fin3_sum_three hjl.symm hjk.symm hkl.symm]
          simp [hdl1]; ring)
        (fun i => by fin_cases i; exact hBL1; exact htLj1)
        ![1, 2] (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
        Y_vec (fun r => by
          fin_cases r
          · exact Or.inr (by simp [Y_vec]; exact_mod_cast hYl1)
          · rcases hYk01 with h0 | h1
            · exact Or.inl (by simp [Y_vec, h0])
            · exact Or.inr (by simp [Y_vec, h1]))
        ⟨Y l + T.β j k * Y k, hB_eq.symm⟩).mpr
      have hmaxF : ∃ pt ∈ {pt ∈ L.toSet | ∀ r : Fin 2, Y_vec r = 0 →
            DR L (F.coneRays (T.baseCone j) (split (Sum.inr r))) pt = 0},
          ((1 : ℤ) : ℝ) + 2 ≤ ∑ i : Fin 2, DR L (F.coneRays (T.baseCone j) (split (Sum.inl i))) pt :=
        ⟨pt0, hpt0_inF, by rw [Fin.sum_univ_two, hsp_x, hsp_t]; push_cast; linarith⟩
      have hmaxW : ∑ r : Fin 2, (β_vec r : ℝ) * Y_vec r = 2 →
          ∃ pt ∈ {pt ∈ L.toSet | ∀ r : Fin 2, Y_vec r = 0 →
            DR L (F.coneRays (T.baseCone j) (split (Sum.inr r))) pt = 0},
          DR L (T.primRay j) pt = 0 ∧
          ((1 : ℤ) : ℝ) + 2 ≤ ∑ i : Fin 2, DR L (F.coneRays (T.baseCone j) (split (Sum.inl i))) pt :=
        fun _ => ⟨pt0, hpt0_inF, hpt0_W, by rw [Fin.sum_univ_two, hsp_x, hsp_t]; push_cast; linarith⟩
      obtain ⟨pt, hptL, hptxt, hpty⟩ := hcrit ⟨hB_ge2, hmaxF, hmaxW⟩
      exact ⟨pt, hptL, by simpa [hsp_x] using hptxt 0, by simpa [hsp_t] using hptxt 1,
        by simpa [hsp_l, Y_vec] using hpty 0, by simpa [hsp_k, Y_vec] using hpty 1⟩
  -- Place `plainTri` on `T.swap` at `T.baseCone l` with coords `(t, x, y_j, y_k)`.
  let π := T.swap.chartPerm l j k hjl hkl hjk
  have hbox_L : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → ∀ S : Finset (Fin 4),
      InP L (chartPt L (T.baseCone l) (fun m => plainTri.pCorner S (π.symm m))) := by
    intro L hL S
    have hpc := plainTri_corners S
    dsimp only at hpc
    change InP L (chartPt L (T.swap.baseCone l) (fun m => corner plainTri.p_sh plainTri.steps S (π.symm m)))
    generalize corner plainTri.p_sh plainTri.steps S = c at hpc ⊢
    obtain ⟨ht0, ht2, hx01, hj01, hk01, hcj_lo, hcj_hi⟩ := hpc
    apply T.swap.inP_baseCone_of_slice L l j k hjl hkl hjk c
    let Y : Fin 3 → ℤ := fun r =>
      if r = j then c 2 else if r = k then c 3 else T.a L + T.c * c 0 - c 2 - c 3
    have hYj : Y j = c 2 := by simp [Y]
    have hYk : Y k = c 3 := by simp [Y, hjk.symm]
    have hYl : Y l = T.a L + T.c * c 0 - c 2 - c 3 := by simp [Y, hjl.symm, hkl.symm]
    have haL := T.a_pos L
    have hYsum : ∑ r : Fin 3, Y r = T.a L + T.c * c 0 := by
      rw [fin3_sum_three hjl hkl hjk, hYl, hYj, hYk]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = j ∨ r = k by omega) with rfl | rfl | rfl
      · rw [hYl]; have : c 2 ≤ 1 := by omega
        have : c 3 ≤ 1 := by omega
        nlinarith
      · rw [hYj]; omega
      · rw [hYk]; omega
    by_cases ht_le1 : c 0 ≤ 1
    · -- `t ∈ {0, 1}`: directly verified by `stripineq` (`hstrip`)!
      have hx_cap : (c 1 : ℝ) ≤ (T.xLen L j : ℝ) + (T.p j : ℝ) * (c 0 : ℝ) +
          ∑ r : Fin 3, (T.β j r : ℝ) * (Y r : ℝ) := by
        rw [fin3_sum_three hjl hkl hjk, T.β_self, hp_j]
        have h1 : c 1 ≤ T.xLen L j + (-1) * c 0 + (T.β j l * Y l + T.β j k * Y k) := by
          have hB1 := T.xLen_pos L j
          have hc1_le : c 1 ≤ 1 := by omega
          rcases (show c 0 = 0 ∨ c 0 = 1 by omega) with ht_eq | ht_eq
          · rw [ht_eq]; have := hY0 l; have := hY0 k; nlinarith
          · have hlk1 : 1 ≤ Y l + Y k := by rw [hYl, hYk, ht_eq]; omega
            rw [ht_eq]; have := hY0 l; have := hY0 k; nlinarith
        have h1r : (c 1 : ℝ) ≤ ((T.xLen L j + (-1) * c 0 + (T.β j l * Y l + T.β j k * Y k) : ℤ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h1r ⊢; linarith
      obtain ⟨pt, hptL, hpx, hpt, hpy⟩ := hstrip L (c 0 : ℝ) (c 1 : ℝ) (fun r => (Y r : ℝ))
        (by exact_mod_cast ht0) (by exact_mod_cast ht_le1) (fun r => by exact_mod_cast hY0 r)
        (by have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a L + T.c * c 0 : ℤ) : ℝ) := by exact_mod_cast hYsum
            simpa [Int.cast_sum] using h)
        (by exact_mod_cast (by omega : 0 ≤ c 1)) hx_cap
      exact ⟨pt, hptL, hpt, hpx,
        by change DR L (T.yRay j) pt = _; rw [hpy j, hYj],
        by change DR L (T.yRay k) pt = _; rw [hpy k, hYk]⟩
    · -- `t = 2`: `Y j = 1`, `Y k ∈ {0, 1}`, `Y l = a_L + 2c - 1 - Y k ≥ 1`, `Y l + Y k ≥ 2`!
      have ht_eq2 : c 0 = 2 := by omega
      have hYj1 : Y j = 1 := by rw [hYj]; omega
      have hYk01 : Y k = 0 ∨ Y k = 1 := by rw [hYk]; exact hk01
      have hYl1 : 1 ≤ Y l := by rw [hYl, ht_eq2]; omega
      have hYlk2 : 2 ≤ Y l + Y k := by rw [hYl, hYk, ht_eq2]; omega
      have hYsum_swap : ∑ r : Fin 3, Y r = T.swap.a L + T.swap.b * 2 + T.swap.c * c 1 := by
        rw [T.a_swap]; change ∑ r : Fin 3, Y r = T.a L + T.c * 2 + T.b * c 1
        rw [hYsum, ht_eq2, hb0]; ring
      obtain ⟨pt, hptL, hpt, hpx, hpy⟩ :=
        T.swap.exists_int_of_transfer_test L 2 (c 1) Y hY0 hYsum_swap (by
          rw [T.a_swap]; change 0 < T.a L + T.c * 2 + T.b * c 1; rw [hb0]; omega) fun u _ => by
          rcases hx01 with hx0 | hx1
          · -- `(t = 2, x = 0)`
            by_cases huj : u = j
            · subst huj
              obtain ⟨pt, hptL, hpx', hpt', hptl, hptk⟩ :=
                T.shared_transfer_le_two (by omega) (by omega) L hsh_j hord_l
                  (x := 0) (t := 2) le_rfl (by norm_num) (by norm_num)
              refine ⟨pt, hptL, hpt', by change DR L T.xRay pt = _; simp [hx0, hpx'], fun r hrj => ?_⟩
              rcases (show r = l ∨ r = k by omega) with rfl | rfl
              · exact hptl.trans (by exact_mod_cast hYl1)
              · change DR L (T.yRay r) pt ≤ _; rw [hptk r hrj hkl]; exact_mod_cast hY0 r
            · by_cases h0 : T.swap.IsStop0 L u
              · have hβ'j : 1 ≤ T.swap.β u j := (hstop_props L hL u huj (Or.inl h0)).2.2.1
                obtain ⟨pt, hptL, hpt', hpx', hptj, hpto⟩ :=
                  T.swap.transfer_20_of_beta_pos L (Ne.symm huj) h0 hβ'j
                refine ⟨pt, hptL, hpt', by simpa [hx0] using hpx', fun r hru => ?_⟩
                by_cases hrj : r = j
                · subst hrj; rw [hYj1]; simpa using hptj
                · rw [hpto r hru hrj]; exact_mod_cast hY0 r
              · have hge2 : 2 ≤ T.swap.xLen L u := by have := T.swap.xLen_pos L u; unfold IsStop0 at h0; omega
                refine ⟨T.swap.purePtR L u 2 0,
                  T.swap.purePtR_mem_xAxis L u (by norm_num) (by exact_mod_cast hge2),
                  T.swap.DR_xRay_purePtR L u 2 0, by simp [hx0],
                  fun r hru => by rw [T.swap.DR_yRay_purePtR_ne L hru]; exact_mod_cast hY0 r⟩
          · -- `(t = 2, x = 1)`
            by_cases huj : u = j
            · subst huj
              obtain ⟨pt, hptL, hpx', hpt', hptl, hptk⟩ := hshared_12 L Y hYl1 hYk01 hYlk2
              refine ⟨pt, hptL, hpt', by change DR L T.xRay pt = _; simp [hx1, hpx'], fun r hrj => ?_⟩
              rcases (show r = l ∨ r = k by omega) with rfl | rfl; exact hptl; exact hptk
            · have hu11 : InP L (T.swap.purePt L u 1 1) := by
                rw [T.purePt_swap]; rcases hL with rfl | rfl; exact (hord_u u huj).1; exact (hord_u u huj).2
              by_cases h1 : T.swap.IsStop1 L u
              · obtain ⟨_, _, hβ'j, hnc⟩ := hstop_props L hL u huj (Or.inr h1)
                obtain ⟨pt, hptL, hpt', hpx', hptj, hpto⟩ :=
                  T.swap.transfer_21_of_noncollapsed L (Ne.symm huj) h1 hβ'j (hnc h1)
                refine ⟨pt, hptL, hpt', by simpa [hx1] using hpx', fun r hru => ?_⟩
                by_cases hrj : r = j
                · subst hrj; rw [hYj1]; simpa using hptj
                · rw [hpto r hru hrj]; exact_mod_cast hY0 r
              · have hge2 : 2 ≤ T.swap.xLen L u + T.swap.p u := by
                  have := T.swap.pure_end1_ge_one L hu11; unfold IsStop1 at h1; omega
                refine ⟨T.swap.purePtR L u 2 1,
                  T.swap.pure_interval_t1 L hu11 (by norm_num) (by exact_mod_cast hge2),
                  T.swap.DR_xRay_purePtR L u 2 1, by simp [hx1],
                  fun r hru => by rw [T.swap.DR_yRay_purePtR_ne L hru]; exact_mod_cast hY0 r⟩
      exact ⟨pt, hptL, by simpa [ht_eq2] using hpt, hpx, by rw [hpy j, hYj], by rw [hpy k, hYk]⟩
  refine ⟨plainTri, π, hbox_L P (Or.inl rfl), hbox_L Q (Or.inr rfl), fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z
    rw [T.coneRays_tIdx]; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z
    rw [T.coneRays_xIdx]; exact hpos T.xRay
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l j hjl)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay j)
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l k hkl)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay k)

end OneShared

/-! ### 2. Section 11.2 — Two Shared Labels (`zero_two_shared_box_or_split`) -/

section TwoShared

/-- In Section 11.2 (`j, k` both shared, `β j k = 0`), exclude `A = B = c = d = 1` via `SumTwoNarrow`. -/
private lemma two_shared_not_all_one (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (_hc : 1 ≤ T.c) {L : SmoothPolytopeD F} (hNL : ¬ SumTwoNarrow L)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0) :
    ¬ (T.a L = 1 ∧ T.xLen L j = 1 ∧ T.c = 1 ∧ T.β j l = 1) := by
  rintro ⟨hA1, hB1, hc1, hd1⟩
  have hp_j : T.p j = -1 := (T.shared_props (by omega) (by omega) hsh_j).2.2.1
  set W := T.primRay j
  have hW_ne_x : W ≠ T.xRay := fun e =>
    oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.xIdx j) (by rw [T.coneRays_xIdx j, ← e]; rfl)
  have hW_ne_yk : W ≠ T.yRay k := fun e =>
    oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j k hjk.symm)
      (by rw [T.coneRays_yIdx j k hjk.symm, ← e]; rfl)
  have hW_ne_yj : W ≠ T.yRay j := by
    intro e
    have hW0 : D L W (L.vertex (T.wCone j)) = 0 := by dsimp only [W]; rw [← T.coneRays_wXIdx j, D_tight]
    have ht0 : D L T.tRay (L.vertex (T.wCone j)) = 0 := by rw [← T.coneRays_wTIdx j, D_tight]
    have hl0 : D L (T.yRay l) (L.vertex (T.wCone j)) = 0 := by
      rw [← T.coneRays_wYIdx j l hjl.symm, D_tight]
    have hk0 : D L (T.yRay k) (L.vertex (T.wCone j)) = 0 := by
      rw [← T.coneRays_wYIdx j k hjk.symm, D_tight]
    have hm := T.mass_sum L (L.vertex (T.wCone j))
    rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, hl0, hk0, hb0, ht0, hA1] at hm
    rw [e] at hW0; omega
  have hjyk : T.yRay j ≠ T.yRay k := fun e => hjk (T.yRay_injective e)
  apply hNL
  refine ⟨{T.yRay j, W, T.xRay, T.yRay k}, ?_, fun q => ?_⟩
  · have h1 : T.yRay j ∉ ({W, T.xRay, T.yRay k} : Finset F.RayIdx) := by
      simp [hW_ne_yj.symm, T.yRay_ne_xRay j, hjyk]
    have h2 : W ∉ ({T.xRay, T.yRay k} : Finset F.RayIdx) := by simp [hW_ne_x, hW_ne_yk]
    have h3 : T.xRay ∉ ({T.yRay k} : Finset F.RayIdx) := by simp [(T.yRay_ne_xRay k).symm]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]; omega
  · have h1 : T.yRay j ∉ ({W, T.xRay, T.yRay k} : Finset F.RayIdx) := by
      simp [hW_ne_yj.symm, T.yRay_ne_xRay j, hjyk]
    have h2 : W ∉ ({T.xRay, T.yRay k} : Finset F.RayIdx) := by simp [hW_ne_x, hW_ne_yk]
    have h3 : T.xRay ∉ ({T.yRay k} : Finset F.RayIdx) := by simp [(T.yRay_ne_xRay k).symm]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have hm := T.mass_sum L q
    rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, hA1, hb0, hc1] at hm
    have hW := T.D_primRay_eq L j q
    rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hB1, hp_j, hd1, hβjk0] at hW
    dsimp only [W]; linarith

/-- **Section 11.2 Lemma `strip` on `r = y_l ∈ [0, 1]`:**
    For EVERY `M : SmoothPolytopeD F`, every real `(s, u, r, v)` with `0 ≤ r ≤ 1`,
    `0 ≤ u`, `0 ≤ s`, `u + s ≤ B_M + d * r`, `0 ≤ v ≤ A_M - r + c * s` lies in `M.toSet`! -/
private lemma two_shared_strip_r (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0) :
    ∀ (M : SmoothPolytopeD F) (s u r v : ℝ),
      0 ≤ r → r ≤ 1 → 0 ≤ u → 0 ≤ s →
      u + s ≤ (T.xLen M j : ℝ) + (T.β j l : ℝ) * r →
      0 ≤ v → v ≤ (T.a M : ℝ) - r + (T.c : ℝ) * s →
      ∃ pt ∈ M.toSet, DR M T.tRay pt = s ∧ DR M T.xRay pt = u ∧
        DR M (T.yRay l) pt = r ∧ DR M (T.yRay k) pt = v := by
  obtain ⟨_, hpr_jt, hp_j, htLen_j, _⟩ := T.shared_props (by omega) (by omega) hsh_j
  obtain ⟨hsh_k, hprim_kj, hxLen_kj⟩ := T.shared_zero_coeff_is_shared (by omega) (by omega) hsh_j hjk.symm hβjk0
  obtain ⟨_, hpr_kt, _, htLen_k, _⟩ := T.shared_props (by omega) (by omega) hsh_k
  have hd_pos : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j hord_l
  set W := T.primRay j
  have hW_eq : ∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ),
      D M W q = T.xLen M j - D M T.xRay q - D M T.tRay q + T.β j l * D M (T.yRay l) q := fun M q => by
    have h := T.D_primRay_eq M j q
    rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hp_j, hβjk0] at h
    dsimp only [W]; linarith
  have hmass_eq : ∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ),
      D M (T.yRay j) q + D M (T.yRay k) q + D M (T.yRay l) q = T.a M + T.c * D M T.tRay q := fun M q => by
    have h := T.mass_sum M q
    rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0] at h; linarith
  -- Permute `baseCone j` so slots `(0, 1, 2, 3)` become `(xRay, tRay, yRay k, yRay l)`.
  let πj : Fin 4 ≃ Fin 4 := T.chartPerm j k l hjk.symm hjl.symm hkl
  let perm : F.ConeIdx → Equiv.Perm (Fin 4) := fun σ => if σ = T.baseCone j then πj else Equiv.refl (Fin 4)
  let F' := permuteFanZ F perm
  have hσ0 : F'.coneRays (T.baseCone j) 0 = T.xRay := by
    change F.coneRays (T.baseCone j) (perm (T.baseCone j) 0) = T.xRay
    simp [perm, πj, chartPerm, T.coneRays_xIdx j]
  have hσ1 : F'.coneRays (T.baseCone j) 1 = T.tRay := by
    change F.coneRays (T.baseCone j) (perm (T.baseCone j) 1) = T.tRay
    simp [perm, πj, chartPerm, T.coneRays_tIdx j]
  have hσ2 : F'.coneRays (T.baseCone j) 2 = T.yRay k := by
    change F.coneRays (T.baseCone j) (perm (T.baseCone j) 2) = T.yRay k
    simp [perm, πj, chartPerm, T.coneRays_yIdx j k hjk.symm]
  have hσ3 : F'.coneRays (T.baseCone j) 3 = T.yRay l := by
    change F.coneRays (T.baseCone j) (perm (T.baseCone j) 3) = T.yRay l
    simp [perm, πj, chartPerm, T.coneRays_yIdx j l hjl.symm]
  intro M s u r v hr0 hr1 hu0 hs0 hus hv0 hvle
  let M' := permutePolytopeZ M perm
  -- Helper: check `chartPtR M' (baseCone j) ![a0, a1, a2, a3] ∈ M'.toSet` from an integer point `q ∈ M`.
  have hpt_from_int : ∀ (q : Fin 4 → ℤ) (a0 a1 a2 a3 : ℤ), InP M q →
      D M T.xRay q = a0 → D M T.tRay q = a1 → D M (T.yRay k) q = a2 → D M (T.yRay l) q = a3 →
      chartPtR M' (T.baseCone j) ![(a0 : ℝ), (a1 : ℝ), (a2 : ℝ), (a3 : ℝ)] ∈ M'.toSet := by
    intro q a0 a1 a2 a3 hq h0 h1 h2 h3
    have hq' : toReal q ∈ M'.toSet := inP_iff.mp hq
    have heq : chartPtR M' (T.baseCone j) ![(a0 : ℝ), (a1 : ℝ), (a2 : ℝ), (a3 : ℝ)] = toReal q := by
      rw [← chartPtR_coords M' (T.baseCone j) (toReal q)]
      congr 1; ext m; fin_cases m
      · change (a0 : ℝ) = DR M' (F'.coneRays (T.baseCone j) 0) (toReal q)
        rw [hσ0, DR_permutePolytopeZ, DR_toReal, h0]
      · change (a1 : ℝ) = DR M' (F'.coneRays (T.baseCone j) 1) (toReal q)
        rw [hσ1, DR_permutePolytopeZ, DR_toReal, h1]
      · change (a2 : ℝ) = DR M' (F'.coneRays (T.baseCone j) 2) (toReal q)
        rw [hσ2, DR_permutePolytopeZ, DR_toReal, h2]
      · change (a3 : ℝ) = DR M' (F'.coneRays (T.baseCone j) 3) (toReal q)
        rw [hσ3, DR_permutePolytopeZ, DR_toReal, h3]
    rwa [heq]
  -- Helper: lift any cone `σ` containing `yRay l` along `yRay l` to `r = 0` or `r = 1`.
  have hlift : ∀ (σ : F.ConeIdx) (ml : Fin 4), F.coneRays σ ml = T.yRay l →
      ∀ (r_val : ℤ), (r_val = 0 ∨ r_val = 1) →
      let q := M.vertex σ + r_val • F.edgeStep σ ml
      InP M q ∧ D M (T.yRay l) q = r_val ∧
      ∀ m : Fin 4, m ≠ ml → D M (F.coneRays σ m) q = 0 := by
    intro σ ml hml r_val hr
    refine ⟨?_, ?_, fun m hne => ?_⟩
    · rcases hr with rfl | rfl
      · simpa using InP.vert M σ
      · simpa using InP.step M σ ml
    · rw [← hml, D_add, D_tight, E_smul]
      change 0 - r_val * intPairing (F.ray (F.coneRays σ ml)) (F.edgeStep σ ml) = r_val
      rw [F.intPairing_coneRay_edgeStep]; simp
    · rw [D_add, D_tight, E_smul]
      change 0 - r_val * intPairing (F.ray (F.coneRays σ m)) (F.edgeStep σ ml) = 0
      rw [F.intPairing_coneRay_edgeStep]; simp [hne]
  -- Six base cones on `r = 0`: `baseCone j`, `wCone j`, `swap.wCone j`, `baseCone k`, `wCone k`, `swap.wCone k`.
  have hv_lo0 : ∀ r_val : ℤ, (r_val = 0 ∨ r_val = 1) →
      chartPtR M' (T.baseCone j) ![0, 0, 0, (r_val : ℝ)] ∈ M'.toSet := fun r_val hr => by
    let q := M.vertex (T.baseCone j) + r_val • F.edgeStep (T.baseCone j) (T.yIdx j l hjl.symm)
    obtain ⟨hin, hrl, hoth⟩ := hlift (T.baseCone j) (T.yIdx j l hjl.symm) (T.coneRays_yIdx j l hjl.symm) r_val hr
    refine hpt_from_int q 0 0 0 r_val hin ?_ ?_ ?_ hrl
    · rw [← T.coneRays_xIdx j]; exact hoth _ (T.xIdx_ne_yIdx hjl.symm)
    · rw [← T.coneRays_tIdx j]; exact hoth _ (T.tIdx_ne_yIdx hjl.symm)
    · rw [← T.coneRays_yIdx j k hjk.symm]; exact hoth _ (T.yIdx_ne_yIdx hjk.symm hjl.symm hkl)
  have hv_lo1 : ∀ r_val : ℤ, (r_val = 0 ∨ r_val = 1) →
      chartPtR M' (T.baseCone j) ![((T.xLen M j + T.β j l * r_val : ℤ) : ℝ), 0, 0, (r_val : ℝ)] ∈ M'.toSet := fun r_val hr => by
    let q := M.vertex (T.wCone j) + r_val • F.edgeStep (T.wCone j) (T.wYIdx j l hjl.symm)
    obtain ⟨hin, hrl, hoth⟩ := hlift (T.wCone j) (T.wYIdx j l hjl.symm) (T.coneRays_wYIdx j l hjl.symm) r_val hr
    have hrl' : D M (T.yRay l) q = r_val := hrl
    have ht0 : D M T.tRay q = 0 := by rw [← T.coneRays_wTIdx j]; exact hoth _ (T.wTIdx_ne_wYIdx hjl.symm)
    have hk0 : D M (T.yRay k) q = 0 := by
      rw [← T.coneRays_wYIdx j k hjk.symm]; exact hoth _ (T.wYIdx_ne_wYIdx hjk.symm hjl.symm hkl)
    have hW0 : D M W q = 0 := by dsimp only [W]; rw [← T.coneRays_wXIdx j]; exact hoth _ (T.wXIdx_ne_wYIdx hjl.symm)
    have hx : D M T.xRay q = T.xLen M j + T.β j l * r_val := by have := hW_eq M q; rw [hW0, ht0, hrl'] at this; linarith
    exact hpt_from_int q _ 0 0 r_val hin hx ht0 hk0 hrl'
  have hv_lo2 : ∀ r_val : ℤ, (r_val = 0 ∨ r_val = 1) →
      chartPtR M' (T.baseCone j) ![0, ((T.xLen M j + T.β j l * r_val : ℤ) : ℝ), 0, (r_val : ℝ)] ∈ M'.toSet := fun r_val hr => by
    let q := M.vertex (T.swap.wCone j) + r_val • F.edgeStep (T.swap.wCone j) (T.swap.wYIdx j l hjl.symm)
    obtain ⟨hin, hrl, hoth⟩ := hlift (T.swap.wCone j) (T.swap.wYIdx j l hjl.symm) (T.swap.coneRays_wYIdx j l hjl.symm) r_val hr
    have hrl' : D M (T.yRay l) q = r_val := hrl
    have hx0 : D M T.xRay q = 0 := by
      change D M T.swap.tRay q = 0; rw [← T.swap.coneRays_wTIdx j]; exact hoth _ (T.swap.wTIdx_ne_wYIdx hjl.symm)
    have hk0 : D M (T.yRay k) q = 0 := by
      change D M (T.swap.yRay k) q = 0
      rw [← T.swap.coneRays_wYIdx j k hjk.symm]; exact hoth _ (T.swap.wYIdx_ne_wYIdx hjk.symm hjl.symm hkl)
    have hW0 : D M W q = 0 := by
      have : W = T.swap.primRay j := hpr_jt
      rw [this, ← T.swap.coneRays_wXIdx j]; exact hoth _ (T.swap.wXIdx_ne_wYIdx hjl.symm)
    have ht : D M T.tRay q = T.xLen M j + T.β j l * r_val := by have := hW_eq M q; rw [hW0, hx0, hrl'] at this; linarith
    exact hpt_from_int q 0 _ 0 r_val hin hx0 ht hk0 hrl'
  have hv_hi0 : ∀ r_val : ℤ, (r_val = 0 ∨ r_val = 1) →
      chartPtR M' (T.baseCone j) ![0, 0, ((T.a M - r_val : ℤ) : ℝ), (r_val : ℝ)] ∈ M'.toSet := fun r_val hr => by
    let q := M.vertex (T.baseCone k) + r_val • F.edgeStep (T.baseCone k) (T.yIdx k l hkl.symm)
    obtain ⟨hin, hrl, hoth⟩ := hlift (T.baseCone k) (T.yIdx k l hkl.symm) (T.coneRays_yIdx k l hkl.symm) r_val hr
    have hrl' : D M (T.yRay l) q = r_val := hrl
    have hx0 : D M T.xRay q = 0 := by rw [← T.coneRays_xIdx k]; exact hoth _ (T.xIdx_ne_yIdx hkl.symm)
    have ht0 : D M T.tRay q = 0 := by rw [← T.coneRays_tIdx k]; exact hoth _ (T.tIdx_ne_yIdx hkl.symm)
    have hj0 : D M (T.yRay j) q = 0 := by
      rw [← T.coneRays_yIdx k j hjk]; exact hoth _ (T.yIdx_ne_yIdx hjk hkl.symm hjl)
    have hk : D M (T.yRay k) q = T.a M - r_val := by have := hmass_eq M q; rw [hj0, hrl', ht0] at this; linarith
    exact hpt_from_int q 0 0 _ r_val hin hx0 ht0 hk hrl'
  have hv_hi1 : ∀ r_val : ℤ, (r_val = 0 ∨ r_val = 1) →
      chartPtR M' (T.baseCone j) ![((T.xLen M j + T.β j l * r_val : ℤ) : ℝ), 0,
        ((T.a M - r_val : ℤ) : ℝ), (r_val : ℝ)] ∈ M'.toSet := fun r_val hr => by
    let q := M.vertex (T.wCone k) + r_val • F.edgeStep (T.wCone k) (T.wYIdx k l hkl.symm)
    obtain ⟨hin, hrl, hoth⟩ := hlift (T.wCone k) (T.wYIdx k l hkl.symm) (T.coneRays_wYIdx k l hkl.symm) r_val hr
    have hrl' : D M (T.yRay l) q = r_val := hrl
    have ht0 : D M T.tRay q = 0 := by rw [← T.coneRays_wTIdx k]; exact hoth _ (T.wTIdx_ne_wYIdx hkl.symm)
    have hj0 : D M (T.yRay j) q = 0 := by
      rw [← T.coneRays_wYIdx k j hjk]; exact hoth _ (T.wYIdx_ne_wYIdx hjk hkl.symm hjl)
    have hW0 : D M W q = 0 := by
      have : W = T.primRay k := hprim_kj.symm
      rw [this, ← T.coneRays_wXIdx k]; exact hoth _ (T.wXIdx_ne_wYIdx hkl.symm)
    have hx : D M T.xRay q = T.xLen M j + T.β j l * r_val := by have := hW_eq M q; rw [hW0, ht0, hrl'] at this; linarith
    have hk : D M (T.yRay k) q = T.a M - r_val := by have := hmass_eq M q; rw [hj0, hrl', ht0] at this; linarith
    exact hpt_from_int q _ 0 _ r_val hin hx ht0 hk hrl'
  have hv_hi2 : ∀ r_val : ℤ, (r_val = 0 ∨ r_val = 1) →
      chartPtR M' (T.baseCone j) ![0, ((T.xLen M j + T.β j l * r_val : ℤ) : ℝ),
        ((T.a M - r_val + T.c * (T.xLen M j + T.β j l * r_val) : ℤ) : ℝ), (r_val : ℝ)] ∈ M'.toSet := fun r_val hr => by
    let q := M.vertex (T.swap.wCone k) + r_val • F.edgeStep (T.swap.wCone k) (T.swap.wYIdx k l hkl.symm)
    obtain ⟨hin, hrl, hoth⟩ := hlift (T.swap.wCone k) (T.swap.wYIdx k l hkl.symm) (T.swap.coneRays_wYIdx k l hkl.symm) r_val hr
    have hrl' : D M (T.yRay l) q = r_val := hrl
    have hx0 : D M T.xRay q = 0 := by
      change D M T.swap.tRay q = 0; rw [← T.swap.coneRays_wTIdx k]; exact hoth _ (T.swap.wTIdx_ne_wYIdx hkl.symm)
    have hj0 : D M (T.yRay j) q = 0 := by
      change D M (T.swap.yRay j) q = 0
      rw [← T.swap.coneRays_wYIdx k j hjk]; exact hoth _ (T.swap.wYIdx_ne_wYIdx hjk hkl.symm hjl)
    have hW0 : D M W q = 0 := by
      have : W = T.swap.primRay k := hprim_kj.symm.trans hpr_kt
      rw [this, ← T.swap.coneRays_wXIdx k]; exact hoth _ (T.swap.wXIdx_ne_wYIdx hkl.symm)
    have ht : D M T.tRay q = T.xLen M j + T.β j l * r_val := by have := hW_eq M q; rw [hW0, hx0, hrl'] at this; linarith
    have hk : D M (T.yRay k) q = T.a M - r_val + T.c * (T.xLen M j + T.β j l * r_val) := by
      have := hmass_eq M q; rw [hj0, hrl', ht] at this; linarith
    exact hpt_from_int q 0 _ _ r_val hin hx0 ht hk hrl'
  have hmem := strip_mem_of_vertices (F := F') M' (T.baseCone j)
    (A_L := T.a M) (B_L := T.xLen M j) (b₁ := 0) (b₂ := T.c) (d := T.β j l)
    (T.xLen_pos M j) (by omega)
    (by simpa using hv_lo0 0 (Or.inl rfl))
    (by simpa using hv_lo1 0 (Or.inl rfl))
    (by simpa using hv_lo2 0 (Or.inl rfl))
    (by simpa using hv_hi0 0 (Or.inl rfl))
    (by simpa using hv_hi1 0 (Or.inl rfl))
    (by have h := hv_hi2 0 (Or.inl rfl); convert h using 2; ext m; fin_cases m <;> simp)
    (by simpa using hv_lo0 1 (Or.inr rfl))
    (by have h := hv_lo1 1 (Or.inr rfl); convert h using 2; ext m; fin_cases m <;> simp)
    (by have h := hv_lo2 1 (Or.inr rfl); convert h using 2; ext m; fin_cases m <;> simp)
    (by have h := hv_hi0 1 (Or.inr rfl); convert h using 2; ext m; fin_cases m <;> simp)
    (by have h := hv_hi1 1 (Or.inr rfl); convert h using 2; ext m; fin_cases m <;> simp)
    (by have h := hv_hi2 1 (Or.inr rfl); convert h using 2; ext m; fin_cases m <;> simp)
    hr0 hr1 hu0 hs0 hus hv0 (by simpa using hvle)
  let pt := chartPtR M' (T.baseCone j) ![u, s, v, r]
  refine ⟨pt, hmem, ?_, ?_, ?_, ?_⟩
  · rw [← DR_permutePolytopeZ M perm, ← hσ1]; exact DR_chartPtR_coneRay M' (T.baseCone j) ![u, s, v, r] 1
  · rw [← DR_permutePolytopeZ M perm, ← hσ0]; exact DR_chartPtR_coneRay M' (T.baseCone j) ![u, s, v, r] 0
  · rw [← DR_permutePolytopeZ M perm, ← hσ3]; exact DR_chartPtR_coneRay M' (T.baseCone j) ![u, s, v, r] 3
  · rw [← DR_permutePolytopeZ M perm, ← hσ2]; exact DR_chartPtR_coneRay M' (T.baseCone j) ![u, s, v, r] 2

/-- **Section 11.2 Lemma `fourpoly` (All 3 Rectangle Ranges):**
    In the two-shared-labels setting (`j, k` shared, `β j k = 0`), on EVERY `M : SmoothPolytopeD F`,
    all four 2-faces (`u=0/W=0`, `v=0/w=0`) satisfy `smooth_twoface_polysq`, yielding the full
    rectangle `0 ≤ u ≤ B_M + d*r - s`, `0 ≤ v ≤ A_M + c*s - r` at EVERY `(s, r)` in:
    1. `[1, 2]^2`,
    2. `{2} × [2, A_M + 2*c - 1]` (needed for `singleZero` and `twoSharedBoth` at `s = 2`),
    3. `[2, B_M + 2*d - 1] × {2}` (needed for `s = 3, 4` when `d ≥ 2`)! -/
private lemma two_shared_fourpoly (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0)
    (M : SmoothPolytopeD F) :
    let A := T.a M; let B := T.xLen M j; let c := T.c; let d := T.β j l
    ∀ s r u v : ℝ,
      ((1 ≤ s ∧ s ≤ 2 ∧ 1 ≤ r ∧ r ≤ 2) ∨
       (s = 2 ∧ 2 ≤ r ∧ r ≤ ((A + 2 * c - 1 : ℤ) : ℝ)) ∨
       (r = 2 ∧ 2 ≤ s ∧ s ≤ ((B + 2 * d - 1 : ℤ) : ℝ))) →
      0 ≤ u → u ≤ (B : ℝ) + (d : ℝ) * r - s →
      0 ≤ v → v ≤ (A : ℝ) + (c : ℝ) * s - r →
      ∃ pt ∈ M.toSet, DR M T.tRay pt = s ∧ DR M T.xRay pt = u ∧
        DR M (T.yRay l) pt = r ∧ DR M (T.yRay k) pt = v := by
  intro A B c d
  obtain ⟨hprim_all, hxShift, _, _⟩ := T.zero_incline_far_facet hb0 ha1 j
  obtain ⟨_, hpr_jt, hp_j, htLen_j, _⟩ := T.shared_props (by omega) (by omega) hsh_j
  obtain ⟨hsh_k, hprim_kj, hxLen_kj⟩ := T.shared_zero_coeff_is_shared (by omega) (by omega) hsh_j hjk.symm hβjk0
  obtain ⟨_, hpr_kt, _, htLen_k, _⟩ := T.shared_props (by omega) (by omega) hsh_k
  have hd_pos : 1 ≤ d := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j hord_l
  have hA_pos : 1 ≤ A := T.a_pos M
  have hB_pos : 1 ≤ B := T.xLen_pos M j
  set W := T.primRay j
  have hW_eq : ∀ q : Fin 4 → ℤ, D M W q = B - D M T.xRay q - D M T.tRay q + d * D M (T.yRay l) q := fun q => by
    have h := T.D_primRay_eq M j q
    rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hp_j, hβjk0] at h
    dsimp only [W, B, d]; linarith
  have hW_R : ∀ pt : Fin 4 → ℝ, DR M W pt = (B : ℝ) - DR M T.xRay pt - DR M T.tRay pt + (d : ℝ) * DR M (T.yRay l) pt := fun pt => by
    have h := T.DR_primRay_eq M j pt
    rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hp_j, hβjk0] at h
    dsimp only [W, B, d]; push_cast at h ⊢; linarith
  have hmass_eq : ∀ q : Fin 4 → ℤ,
      D M (T.yRay j) q + D M (T.yRay k) q + D M (T.yRay l) q = A + c * D M T.tRay q := fun q => by
    have h := T.mass_sum M q
    rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0] at h; dsimp only [A, c]; linarith
  have hmass_R : ∀ pt : Fin 4 → ℝ,
      DR M (T.yRay j) pt + DR M (T.yRay k) pt + DR M (T.yRay l) pt = (A : ℝ) + (c : ℝ) * DR M T.tRay pt := fun pt => by
    have h := T.mass_sum_real M pt
    rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0] at h; dsimp only [A, c]; push_cast at h ⊢; linarith
  -- Reusable 2-face helper: given cone `σ` with `coneRays σ j_s = tRay`, `coneRays σ j_r = yRay l`,
  -- and the other two rays `rA ∈ {xRay, W}`, `rB ∈ {yRay k, yRay j}`, apply `smooth_twoface_polysq`!
  have hface : ∀ (σ : F.ConeIdx) (j_s j_r : Fin 4) (hne : j_s ≠ j_r)
      (rA rB : F.RayIdx),
      F.coneRays σ j_s = T.tRay → F.coneRays σ j_r = T.yRay l →
      (∃ m, m ≠ j_s ∧ m ≠ j_r ∧ F.coneRays σ m = rA) →
      (∃ m, m ≠ j_s ∧ m ≠ j_r ∧ F.coneRays σ m = rB) →
      (rA = T.xRay ∨ rA = W) → (rB = T.yRay k ∨ rB = T.yRay j) →
      ∀ s r : ℝ,
        ((1 ≤ s ∧ s ≤ 2 ∧ 1 ≤ r ∧ r ≤ 2) ∨
         (s = 2 ∧ 2 ≤ r ∧ r ≤ ((A + 2 * c - 1 : ℤ) : ℝ)) ∨
         (r = 2 ∧ 2 ≤ s ∧ s ≤ ((B + 2 * d - 1 : ℤ) : ℝ))) →
        ∃ pt ∈ M.toSet, DR M T.tRay pt = s ∧ DR M (T.yRay l) pt = r ∧
          DR M rA pt = 0 ∧ DR M rB pt = 0 := by
    intro σ j_s j_r hne rA rB hjs hjr ⟨mA, hmAs, hmAr, hmA⟩ ⟨mB, hmBs, hmBr, hmB⟩ hrA hrB
    have hAB : mA ≠ mB := fun e => by
      have hray : rA = rB := hmA.symm.trans (e ▸ hmB)
      rcases hrA with rfl | rfl <;> rcases hrB with rfl | rfl
      · exact T.yRay_ne_xRay k hray.symm
      · exact T.yRay_ne_xRay j hray.symm
      · exact oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j k hjk.symm)
          (by rw [T.coneRays_yIdx j k hjk.symm, ← hray]; rfl)
      · have hW0 : D M W (M.vertex (T.wCone j)) = 0 := by
          dsimp only [W]; rw [← T.coneRays_wXIdx j, D_tight]
        have ht0 : D M T.tRay (M.vertex (T.wCone j)) = 0 := by rw [← T.coneRays_wTIdx j, D_tight]
        have hl0 : D M (T.yRay l) (M.vertex (T.wCone j)) = 0 := by
          rw [← T.coneRays_wYIdx j l hjl.symm, D_tight]
        have hk0 : D M (T.yRay k) (M.vertex (T.wCone j)) = 0 := by
          rw [← T.coneRays_wYIdx j k hjk.symm, D_tight]
        have hm := hmass_eq (M.vertex (T.wCone j))
        rw [hray] at hW0; rw [ht0, hl0, hk0, hW0] at hm; linarith
    let π4 := equivOfFour j_s j_r mA mB hne hmAs.symm hmBs.symm hmAr.symm hmBr.symm hAB
    let farS : F.RayIdx := if rA = T.xRay then W else T.xRay
    let farR : F.RayIdx := if rB = T.yRay k then T.yRay j else T.yRay k
    have hfar_s : ∀ q : Fin 4 → ℤ, D M rA q = 0 →
        D M farS q = B + d * D M (T.yRay l) q - D M T.tRay q := by
      intro q hqA; dsimp only [farS]; rcases hrA with rfl | rfl
      · simp only [↓reduceIte]; linarith [hW_eq q]
      · have hne_Wx : W ≠ T.xRay := fun e =>
          oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.xIdx j) (by rw [T.coneRays_xIdx j, ← e]; rfl)
        simp only [hne_Wx, ↓reduceIte]; linarith [hW_eq q]
    have hfar_r : ∀ q : Fin 4 → ℤ, D M rB q = 0 →
        D M farR q = A + c * D M T.tRay q - D M (T.yRay l) q := by
      intro q hqB; dsimp only [farR]; rcases hrB with rfl | rfl
      · simp only [↓reduceIte]; linarith [hmass_eq q]
      · have hne_jk : T.yRay j ≠ T.yRay k := fun e => hjk (T.yRay_injective e)
        simp only [hne_jk, ↓reduceIte]; linarith [hmass_eq q]
    have hA_zero_s : D M rA (M.vertex (F.adj σ j_s)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ j_s mA hmAs; rw [← hmA, ← hm, D_tight]
    have hB_zero_r : D M rB (M.vertex (F.adj σ j_r)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ j_r mB hmBr; rw [← hmB, ← hm, D_tight]
    have hr_zero_s : D M (T.yRay l) (M.vertex (F.adj σ j_s)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ j_s j_r hne.symm; rw [← hjr, ← hm, D_tight]
    have hs_zero_r : D M T.tRay (M.vertex (F.adj σ j_r)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares σ j_r j_s hne; rw [← hjs, ← hm, D_tight]
    have hlen_s_le : M.edgeLength σ j_s ≤ B := by
      have hnn := InP.vert M (F.adj σ j_s) farS
      rw [hfar_s _ hA_zero_s, hr_zero_s] at hnn
      have hs_eq : D M T.tRay (M.vertex (F.adj σ j_s)) = M.edgeLength σ j_s := by
        unfold SmoothPolytopeD.edgeLength D; rw [hjs]
      omega
    have hlen_r_le : M.edgeLength σ j_r ≤ A := by
      have hnn := InP.vert M (F.adj σ j_r) farR
      rw [hfar_r _ hB_zero_r, hs_zero_r] at hnn
      have hr_eq : D M (T.yRay l) (M.vertex (F.adj σ j_r)) = M.edgeLength σ j_r := by
        unfold SmoothPolytopeD.edgeLength D; rw [hjr]
      omega
    have hstrip_r := T.two_shared_strip_r hb0 hc hjl hkl hjk hord_l hsh_j hβjk0 M
    have hlen_s_eq : M.edgeLength σ j_s = B := by
      obtain ⟨ptB, hptBM, hptBs, hptBu, hptBr, hptBv⟩ := hstrip_r (B : ℝ) 0 0
        (if rB = T.yRay k then 0 else (A : ℝ) + (c : ℝ) * (B : ℝ))
        le_rfl zero_le_one le_rfl (by exact_mod_cast (by omega : (0 : ℤ) ≤ B))
        (by dsimp only [B]; linarith)
        (by
          split_ifs
          · exact le_rfl
          · have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
            have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
            have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
            nlinarith)
        (by
          split_ifs
          · have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
            have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
            have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
            nlinarith
          · linarith)
      have hptB_A : DR M rA ptB = 0 := by
        rcases hrA with rfl | rfl; exact hptBu; rw [hW_R, hptBu, hptBs, hptBr]; ring
      have hptB_B : DR M rB ptB = 0 := by
        rcases hrB with rfl | rfl
        · simpa using hptBv
        · have hne_jk : T.yRay j ≠ T.yRay k := fun e => hjk (T.yRay_injective e)
          have hm := hmass_R ptB; simp [hne_jk] at hptBv; rw [hptBs, hptBr, hptBv] at hm; linarith
      have hnn := mem_toSet_iff_DR.mp hptBM (oppRay F σ j_s)
      rw [DR_oppRay_eq M σ j_s ptB, hjs, hptBs] at hnn
      have hrest : ∑ m ∈ Finset.univ.erase j_s,
          (-(E F (oppRay F σ j_s) (F.edgeStep σ m)) : ℝ) * DR M (F.coneRays σ m) ptB = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hmne : m ≠ j_s := (Finset.mem_erase.mp hm).1
          obtain ⟨idx, rfl⟩ := π4.surjective m
          fin_cases idx
          · exact absurd rfl hmne
          · change -(E F _ _ : ℝ) * DR M (F.coneRays σ j_r) ptB = 0; rw [hjr, hptBr, mul_zero]
          · change -(E F _ _ : ℝ) * DR M (F.coneRays σ mA) ptB = 0; rw [hmA, hptB_A, mul_zero]
          · change -(E F _ _ : ℝ) * DR M (F.coneRays σ mB) ptB = 0; rw [hmB, hptB_B, mul_zero]
      rw [hrest, add_zero] at hnn
      have hle' : (B : ℝ) ≤ (M.edgeLength σ j_s : ℝ) := by linarith
      have : B ≤ M.edgeLength σ j_s := by exact_mod_cast hle'
      omega
    have hlen_r_eq : M.edgeLength σ j_r = A := by
      have hptA_ex : ∃ ptA ∈ M.toSet, DR M T.tRay ptA = 0 ∧ DR M (T.yRay l) ptA = (A : ℝ) ∧
          DR M rA ptA = 0 ∧ DR M rB ptA = 0 := by
        rcases hrA with rfl | rfl
        · refine ⟨T.purePtR M l 0 0, T.purePtR_mem_xAxis M l le_rfl (by exact_mod_cast (by have := T.xLen_pos M l; omega : (0 : ℤ) ≤ _)),
            T.DR_tRay_purePtR M l 0 0, by rw [T.DR_yRay_purePtR_self]; simp [A], T.DR_xRay_purePtR M l 0 0, ?_⟩
          rcases hrB with rfl | rfl
          · exact T.DR_yRay_purePtR_ne M hkl 0 0
          · exact T.DR_yRay_purePtR_ne M hjl 0 0
        · have hxL : T.xLen M l = B + d * A := hxShift M l
          refine ⟨T.purePtR M l (T.xLen M l : ℝ) 0,
            T.purePtR_mem_xAxis M l (by exact_mod_cast (by have := T.xLen_pos M l; omega : (0 : ℤ) ≤ _)) le_rfl,
            T.DR_tRay_purePtR M l _ 0, by rw [T.DR_yRay_purePtR_self, hb0]; simp [A], ?_, ?_⟩
          · rw [hW_R, T.DR_xRay_purePtR, T.DR_tRay_purePtR, T.DR_yRay_purePtR_self, hb0, hxL]
            push_cast; ring
          · rcases hrB with rfl | rfl
            · exact T.DR_yRay_purePtR_ne M hkl _ 0
            · exact T.DR_yRay_purePtR_ne M hjl _ 0
      obtain ⟨ptA, hptAM, hptAs, hptAr, hptA_A, hptA_B⟩ := hptA_ex
      have hnn := mem_toSet_iff_DR.mp hptAM (oppRay F σ j_r)
      rw [DR_oppRay_eq M σ j_r ptA, hjr, hptAr] at hnn
      have hrest : ∑ m ∈ Finset.univ.erase j_r,
          (-(E F (oppRay F σ j_r) (F.edgeStep σ m)) : ℝ) * DR M (F.coneRays σ m) ptA = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hmne : m ≠ j_r := (Finset.mem_erase.mp hm).1
          obtain ⟨idx, rfl⟩ := π4.surjective m
          fin_cases idx
          · change -(E F _ _ : ℝ) * DR M (F.coneRays σ j_s) ptA = 0; rw [hjs, hptAs, mul_zero]
          · exact absurd rfl hmne
          · change -(E F _ _ : ℝ) * DR M (F.coneRays σ mA) ptA = 0; rw [hmA, hptA_A, mul_zero]
          · change -(E F _ _ : ℝ) * DR M (F.coneRays σ mB) ptA = 0; rw [hmB, hptA_B, mul_zero]
      rw [hrest, add_zero] at hnn
      have hle' : (A : ℝ) ≤ (M.edgeLength σ j_r : ℝ) := by linarith
      have : A ≤ M.edgeLength σ j_r := by exact_mod_cast hle'
      omega
    -- Identify `oppRay F σ j_s = farS` and `oppRay F σ j_r = farR`, then compute slopes `d` and `c`!
    have hopp_s : oppRay F σ j_s = farS := by
      have hpos0 : 0 < D M farS (M.vertex σ) := by
        rw [hfar_s _ (by rw [← hmA, D_tight]), ← hjs, D_tight, ← hjr, D_tight]; omega
      have hzero1 : D M farS (M.vertex (F.adj σ j_s)) = 0 := by
        rw [hfar_s _ hA_zero_s, hr_zero_s]
        have hs_eq : D M T.tRay (M.vertex (F.adj σ j_s)) = B := by
          rw [← hlen_s_eq]; unfold SmoothPolytopeD.edgeLength D; rw [hjs]
        omega
      exact (eq_oppRay_of_tight_adj hpos0 hzero1).symm
    have hopp_r : oppRay F σ j_r = farR := by
      have hpos0 : 0 < D M farR (M.vertex σ) := by
        rw [hfar_r _ (by rw [← hmB, D_tight]), ← hjs, D_tight, ← hjr, D_tight]; omega
      have hzero1 : D M farR (M.vertex (F.adj σ j_r)) = 0 := by
        rw [hfar_r _ hB_zero_r, hs_zero_r]
        have hr_eq : D M (T.yRay l) (M.vertex (F.adj σ j_r)) = A := by
          rw [← hlen_r_eq]; unfold SmoothPolytopeD.edgeLength D; rw [hjr]
        omega
      exact (eq_oppRay_of_tight_adj hpos0 hzero1).symm
    have hslope_s : -E F (oppRay F σ j_s) (F.edgeStep σ j_r) = d := by
      rw [hopp_s]
      let q := M.vertex σ + F.edgeStep σ j_r
      have hsl : ∀ m : Fin 4, D M (F.coneRays σ m) q = if m = j_r then 1 else 0 := fun m => by
        dsimp only [q]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hqA : D M rA q = 0 := by rw [← hmA, hsl]; simp [hmAr]
      have h1 := hfar_s q hqA
      have h0 := hfar_s (M.vertex σ) (by rw [← hmA, D_tight])
      dsimp only [q] at h1; rw [D_add] at h1
      rw [← hjs, hsl, ← hjr, hsl] at h1; rw [← hjs, D_tight, ← hjr, D_tight] at h0
      simp [hne] at h1; linarith
    have hslope_r : -E F (oppRay F σ j_r) (F.edgeStep σ j_s) = c := by
      rw [hopp_r]
      let q := M.vertex σ + F.edgeStep σ j_s
      have hsl : ∀ m : Fin 4, D M (F.coneRays σ m) q = if m = j_s then 1 else 0 := fun m => by
        dsimp only [q]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hqB : D M rB q = 0 := by rw [← hmB, hsl]; simp [hmBs]
      have h1 := hfar_r q hqB
      have h0 := hfar_r (M.vertex σ) (by rw [← hmB, D_tight])
      dsimp only [q] at h1; rw [D_add] at h1
      rw [← hjs, hsl, ← hjr, hsl] at h1; rw [← hjs, D_tight, ← hjr, D_tight] at h0
      simp [hne.symm] at h1; linarith
    -- Apply `smooth_twoface_polysq`!
    obtain ⟨_, _, hturn_s, hturn_r, hsq, _, _⟩ :=
      smooth_twoface_polysq M σ hne (by change 1 ≤ -E F (oppRay F σ j_s) (F.edgeStep σ j_r); omega)
        (by change 1 ≤ -E F (oppRay F σ j_r) (F.edgeStep σ j_s); omega)
    change ∃ s, ((M.edgeLength σ j_s + 2 * -E F (oppRay F σ j_s) (F.edgeStep σ j_r) - 1 : ℤ) : ℝ) ≤ s ∧
      twoFacePtR M σ j_s j_r s 2 ∈ M.toSet at hturn_s
    change ∃ r, ((M.edgeLength σ j_r + 2 * -E F (oppRay F σ j_r) (F.edgeStep σ j_s) - 1 : ℤ) : ℝ) ≤ r ∧
      twoFacePtR M σ j_s j_r 2 r ∈ M.toSet at hturn_r
    rw [hlen_s_eq, hslope_s] at hturn_s
    rw [hlen_r_eq, hslope_r] at hturn_r
    have htwo_slacks : ∀ s r : ℝ, twoFacePtR M σ j_s j_r s r ∈ M.toSet →
        ∃ pt ∈ M.toSet, DR M T.tRay pt = s ∧ DR M (T.yRay l) pt = r ∧
          DR M rA pt = 0 ∧ DR M rB pt = 0 := fun s r hmem => by
      refine ⟨twoFacePtR M σ j_s j_r s r, hmem, ?_, ?_, ?_, ?_⟩
      · rw [← hjs]; unfold twoFacePtR; rw [DR_chartPtR_coneRay]; simp
      · rw [← hjr]; unfold twoFacePtR; rw [DR_chartPtR_coneRay]; simp [hne.symm]
      · rw [← hmA]; unfold twoFacePtR; rw [DR_chartPtR_coneRay]; simp [hmAs, hmAr]
      · rw [← hmB]; unfold twoFacePtR; rw [DR_chartPtR_coneRay]; simp [hmBs, hmBr]
    intro s r hcase
    rcases hcase with ⟨hs1, hs2, hr1, hr2⟩ | ⟨rfl, hr2, hrhi⟩ | ⟨rfl, hs2, hshi⟩
    · exact htwo_slacks s r (hsq s r hs1 hs2 hr1 hr2)
    · obtain ⟨r_hi, hr_ge, hr_mem⟩ := hturn_r
      have h22 : twoFacePtR M σ j_s j_r 2 2 ∈ M.toSet := hsq 2 2 (by norm_num) le_rfl (by norm_num) le_rfl
      rcases hr2.eq_or_lt with rfl | hr_gt
      · exact htwo_slacks 2 2 h22
      · have hpos : 0 < r_hi - 2 := by linarith
        let lam : ℝ := (r - 2) / (r_hi - 2)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hpos)
        have hlam1 : 0 ≤ 1 - lam := by have : lam ≤ 1 := (div_le_one hpos).mpr (by linarith); linarith
        have hcomb := M.convex_toSet h22 hr_mem hlam1 hlam0 (by ring)
        have heq : (1 - lam) • twoFacePtR M σ j_s j_r 2 2 + lam • twoFacePtR M σ j_s j_r 2 r_hi
            = twoFacePtR M σ j_s j_r 2 r := by
          rw [← chartPtR_coords M σ ((1 - lam) • twoFacePtR M σ j_s j_r 2 2 + lam • twoFacePtR M σ j_s j_r 2 r_hi)]
          unfold twoFacePtR; congr 1; ext m
          rw [DR_convex_comb M _ (by ring), DR_chartPtR_coneRay, DR_chartPtR_coneRay]
          split_ifs
          · ring
          · dsimp only [lam]; field_simp [ne_of_gt hpos]; ring
          · ring
        exact htwo_slacks 2 r (heq ▸ hcomb)
    · obtain ⟨s_hi, hs_ge, hs_mem⟩ := hturn_s
      have h22 : twoFacePtR M σ j_s j_r 2 2 ∈ M.toSet := hsq 2 2 (by norm_num) le_rfl (by norm_num) le_rfl
      rcases hs2.eq_or_lt with rfl | hs_gt
      · exact htwo_slacks 2 2 h22
      · have hpos : 0 < s_hi - 2 := by linarith
        let lam : ℝ := (s - 2) / (s_hi - 2)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hpos)
        have hlam1 : 0 ≤ 1 - lam := by have : lam ≤ 1 := (div_le_one hpos).mpr (by linarith); linarith
        have hcomb := M.convex_toSet h22 hs_mem hlam1 hlam0 (by ring)
        have heq : (1 - lam) • twoFacePtR M σ j_s j_r 2 2 + lam • twoFacePtR M σ j_s j_r s_hi 2
            = twoFacePtR M σ j_s j_r s 2 := by
          rw [← chartPtR_coords M σ ((1 - lam) • twoFacePtR M σ j_s j_r 2 2 + lam • twoFacePtR M σ j_s j_r s_hi 2)]
          unfold twoFacePtR; congr 1; ext m
          rw [DR_convex_comb M _ (by ring), DR_chartPtR_coneRay, DR_chartPtR_coneRay]
          split_ifs
          · dsimp only [lam]; field_simp [ne_of_gt hpos]; ring
          · ring
          · ring
        exact htwo_slacks s 2 (heq ▸ hcomb)
  -- Apply `hface` to the 4 base cones (`baseCone j`, `wCone j`, `baseCone k`, `wCone k`) and interpolate!
  intro s r u v hcase hu0 hule hv0 hvle
  obtain ⟨p00, hp00M, hp00s, hp00r, hp00x, hp00v⟩ := hface (T.baseCone j) (T.tIdx j) (T.yIdx j l hjl.symm)
    (T.tIdx_ne_yIdx hjl.symm) T.xRay (T.yRay k) (T.coneRays_tIdx j) (T.coneRays_yIdx j l hjl.symm)
    ⟨T.xIdx j, T.xIdx_ne_tIdx j, T.xIdx_ne_yIdx hjl.symm, T.coneRays_xIdx j⟩
    ⟨T.yIdx j k hjk.symm, (T.tIdx_ne_yIdx hjk.symm).symm, T.yIdx_ne_yIdx hjk.symm hjl.symm hkl, T.coneRays_yIdx j k hjk.symm⟩
    (Or.inl rfl) (Or.inl rfl) s r hcase
  obtain ⟨p10, hp10M, hp10s, hp10r, hp10W, hp10v⟩ := hface (T.wCone j) (T.wTIdx j) (T.wYIdx j l hjl.symm)
    (T.wTIdx_ne_wYIdx hjl.symm) W (T.yRay k) (T.coneRays_wTIdx j) (T.coneRays_wYIdx j l hjl.symm)
    ⟨T.wXIdx j, T.wXIdx_ne_wTIdx j, T.wXIdx_ne_wYIdx hjl.symm, T.coneRays_wXIdx j⟩
    ⟨T.wYIdx j k hjk.symm, (T.wTIdx_ne_wYIdx hjk.symm).symm, T.wYIdx_ne_wYIdx hjk.symm hjl.symm hkl, T.coneRays_wYIdx j k hjk.symm⟩
    (Or.inr rfl) (Or.inl rfl) s r hcase
  obtain ⟨p01, hp01M, hp01s, hp01r, hp01x, hp01w⟩ := hface (T.baseCone k) (T.tIdx k) (T.yIdx k l hkl.symm)
    (T.tIdx_ne_yIdx hkl.symm) T.xRay (T.yRay j) (T.coneRays_tIdx k) (T.coneRays_yIdx k l hkl.symm)
    ⟨T.xIdx k, T.xIdx_ne_tIdx k, T.xIdx_ne_yIdx hkl.symm, T.coneRays_xIdx k⟩
    ⟨T.yIdx k j hjk, (T.tIdx_ne_yIdx hjk).symm, T.yIdx_ne_yIdx hjk hkl.symm hjl, T.coneRays_yIdx k j hjk⟩
    (Or.inl rfl) (Or.inr rfl) s r hcase
  obtain ⟨p11, hp11M, hp11s, hp11r, hp11W, hp11w⟩ := hface (T.wCone k) (T.wTIdx k) (T.wYIdx k l hkl.symm)
    (T.wTIdx_ne_wYIdx hkl.symm) W (T.yRay j) (T.coneRays_wTIdx k) (T.coneRays_wYIdx k l hkl.symm)
    ⟨T.wXIdx k, T.wXIdx_ne_wTIdx k, T.wXIdx_ne_wYIdx hkl.symm, (T.coneRays_wXIdx k).trans hprim_kj⟩
    ⟨T.wYIdx k j hjk, (T.wTIdx_ne_wYIdx hjk).symm, T.wYIdx_ne_wYIdx hjk hkl.symm hjl, T.coneRays_wYIdx k j hjk⟩
    (Or.inr rfl) (Or.inr rfl) s r hcase
  set uMax : ℝ := (B : ℝ) + (d : ℝ) * r - s
  set vMax : ℝ := (A : ℝ) + (c : ℝ) * s - r
  have hp10x : DR M T.xRay p10 = uMax := by have := hW_R p10; rw [hp10W, hp10s, hp10r] at this; dsimp only [uMax]; linarith
  have hp11x : DR M T.xRay p11 = uMax := by have := hW_R p11; rw [hp11W, hp11s, hp11r] at this; dsimp only [uMax]; linarith
  have hp01v : DR M (T.yRay k) p01 = vMax := by have := hmass_R p01; rw [hp01w, hp01s, hp01r] at this; dsimp only [vMax]; linarith
  have hp11v : DR M (T.yRay k) p11 = vMax := by have := hmass_R p11; rw [hp11w, hp11s, hp11r] at this; dsimp only [vMax]; linarith
  -- Interpolate in `u ∈ [0, uMax]` at `v = 0` and at `v = vMax`.
  have hseg_u : ∀ (q0 q1 : Fin 4 → ℝ) (v0 : ℝ), q0 ∈ M.toSet → q1 ∈ M.toSet →
      DR M T.tRay q0 = s → DR M T.tRay q1 = s →
      DR M (T.yRay l) q0 = r → DR M (T.yRay l) q1 = r →
      DR M T.xRay q0 = 0 → DR M T.xRay q1 = uMax →
      DR M (T.yRay k) q0 = v0 → DR M (T.yRay k) q1 = v0 →
      ∃ pt ∈ M.toSet, DR M T.tRay pt = s ∧ DR M T.xRay pt = u ∧
        DR M (T.yRay l) pt = r ∧ DR M (T.yRay k) pt = v0 := by
    intro q0 q1 v0 hq0 hq1 hs0 hs1 hr0 hr1 hx0 hx1 hv0' hv1'
    rcases hu0.eq_or_lt with rfl | hu_pos
    · exact ⟨q0, hq0, hs0, hx0, hr0, hv0'⟩
    · have huMax_pos : 0 < uMax := by linarith
      let lam : ℝ := u / uMax
      have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hu_pos) (le_of_lt huMax_pos)
      have hlam1 : 0 ≤ 1 - lam := by have : lam ≤ 1 := (div_le_one huMax_pos).mpr hule; linarith
      refine ⟨(1 - lam) • q0 + lam • q1, M.convex_toSet hq0 hq1 hlam1 hlam0 (by ring), ?_, ?_, ?_, ?_⟩
      · rw [DR_convex_comb M _ (by ring), hs0, hs1]; ring
      · rw [DR_convex_comb M _ (by ring), hx0, hx1]; dsimp only [lam]; field_simp [ne_of_gt huMax_pos]; ring
      · rw [DR_convex_comb M _ (by ring), hr0, hr1]; ring
      · rw [DR_convex_comb M _ (by ring), hv0', hv1']; ring
  obtain ⟨pbot, hpbotM, hpbots, hpbotx, hpbotr, hpbotv⟩ :=
    hseg_u p00 p10 0 hp00M hp10M hp00s hp10s hp00r hp10r hp00x hp10x hp00v hp10v
  obtain ⟨ptop, hptopM, hptops, hptopx, hptopr, hptopv⟩ :=
    hseg_u p01 p11 vMax hp01M hp11M hp01s hp11s hp01r hp11r hp01x hp11x hp01v hp11v
  -- Interpolate in `v ∈ [0, vMax]`.
  rcases hv0.eq_or_lt with rfl | hv_pos
  · exact ⟨pbot, hpbotM, hpbots, hpbotx, hpbotr, hpbotv⟩
  · have hvMax_pos : 0 < vMax := by linarith
    let lam : ℝ := v / vMax
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hv_pos) (le_of_lt hvMax_pos)
    have hlam1 : 0 ≤ 1 - lam := by have : lam ≤ 1 := (div_le_one hvMax_pos).mpr hvle; linarith
    refine ⟨(1 - lam) • pbot + lam • ptop, M.convex_toSet hpbotM hptopM hlam1 hlam0 (by ring), ?_, ?_, ?_, ?_⟩
    · rw [DR_convex_comb M _ (by ring), hpbots, hptops]; ring
    · rw [DR_convex_comb M _ (by ring), hpbotx, hptopx]; ring
    · rw [DR_convex_comb M _ (by ring), hpbotr, hptopr]; ring
    · rw [DR_convex_comb M _ (by ring), hpbotv, hptopv]; dsimp only [lam]; field_simp [ne_of_gt hvMax_pos]; ring

/-- On any side `M` where `¬ (A_M = 1 ∧ B_M = 1 ∧ c = 1)` (and `¬ SumTwoNarrow M`),
    all 16 corners of `singleZero` (in coords `(s, u, v, w) = (t, x, y_k, y_j)` at `T.baseCone l`)
    belong to `M`! -/
private lemma two_shared_singleZero_on_side (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (z : Fin 4 → ℤ) (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0)
    (M : SmoothPolytopeD F) (hNM : ¬ SumTwoNarrow M)
    (hnot111 : ¬ (T.a M = 1 ∧ T.xLen M j = 1 ∧ T.c = 1)) :
    let π := T.swap.chartPerm l k j hkl hjl hjk.symm
    ∀ S : Finset (Fin 4), InP M (chartPt M (T.baseCone l) (fun m => singleZero.pCorner S (π.symm m))) := by
  intro π S
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j).1 M
  have hfour := T.two_shared_fourpoly hb0 hc ha1 hjl hkl hjk hord_l hsh_j hβjk0 M
  have hnot4 := T.two_shared_not_all_one hb0 hc hNM hjl hkl hjk hsh_j hβjk0
  have hp_j : T.p j = -1 := (T.shared_props (by omega) (by omega) hsh_j).2.2.1
  have hd_pos : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j hord_l
  have hA_pos := T.a_pos M
  have hB_pos := T.xLen_pos M j
  have hsc := singleZero_corners S
  dsimp only at hsc
  change InP M (chartPt M (T.swap.baseCone l) (fun m => corner singleZero.p_sh singleZero.steps S (π.symm m)))
  generalize corner singleZero.p_sh singleZero.steps S = c at hsc ⊢
  obtain ⟨hs0, hs2, hu01, hv01, hw01, hvs_lo, hvs_hi⟩ := hsc
  apply T.swap.inP_baseCone_of_slice M l k j hkl hjl hjk.symm c
  set r : ℤ := T.a M + T.c * c 0 - c 2 - c 3
  have hr0 : 0 ≤ r := by
    have hc2 : c 2 ≤ 1 := by omega
    have hc3 : c 3 ≤ 1 := by omega
    dsimp only [r]
    rcases (show c 0 = 0 ∨ 1 ≤ c 0 by omega) with h0 | h1
    · rw [h0] at hvs_hi ⊢; omega
    · nlinarith
  by_cases hs_le1 : c 0 ≤ 1
  · -- `s ∈ {0, 1}`: directly verified by `stripineq`!
    let Y : Fin 3 → ℝ := fun idx =>
      if idx = l then (r : ℝ) else if idx = k then (c 2 : ℝ) else (c 3 : ℝ)
    have hY0 : ∀ idx, 0 ≤ Y idx := fun idx => by
      dsimp only [Y]; split_ifs <;> exact_mod_cast (by omega : (0 : ℤ) ≤ _)
    have hYsum : ∑ idx : Fin 3, Y idx = (T.a M : ℝ) + (T.c : ℝ) * (c 0 : ℝ) := by
      rw [fin3_sum_three hkl hjl hjk.symm]; simp [Y, hkl, hjl, hjk, r]; ring
    have hu_le : (c 1 : ℝ) ≤ (T.xLen M j : ℝ) + (T.p j : ℝ) * (c 0 : ℝ) +
        ∑ idx : Fin 3, (T.β j idx : ℝ) * Y idx := by
      rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hβjk0, hp_j]
      simp [Y, hjk]
      have h1 : c 1 ≤ T.xLen M j - c 0 + T.β j l * r := by
        have hc1 : c 1 ≤ 1 := by omega
        rcases (show c 0 = 0 ∨ c 0 = 1 by omega) with hs | hs
        · rw [hs]; nlinarith
        · by_cases hr1 : 1 ≤ r
          · rw [hs]; nlinarith
          · have hr_eq0 : r = 0 := by omega
            have hc2 : c 2 ≤ 1 := by omega
            have hc3 : c 3 ≤ 1 := by omega
            dsimp only [r] at hr_eq0; rw [hs] at hr_eq0
            have hA1 : T.a M = 1 := by omega
            have hc1' : T.c = 1 := by nlinarith
            have hB2 : 2 ≤ T.xLen M j := by by_contra hlt; exact hnot111 ⟨hA1, by omega, hc1'⟩
            rw [hs]; nlinarith
      have h1r : (c 1 : ℝ) ≤ ((T.xLen M j - c 0 + T.β j l * r : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r ⊢; linarith
    obtain ⟨pt, hptM, hpx, hpt, hpy⟩ := hstrip (c 0 : ℝ) (c 1 : ℝ) Y
      (by exact_mod_cast hs0) (by exact_mod_cast hs_le1) hY0 hYsum
      (by exact_mod_cast (by omega : 0 ≤ c 1)) hu_le
    exact ⟨pt, hptM, hpt, hpx,
      by change DR M (T.yRay k) pt = _; rw [hpy k]; simp [Y, hkl],
      by change DR M (T.yRay j) pt = _; rw [hpy j]; simp [Y, hjl, hjk]⟩
  · -- `s = 2`: `c 2 = 1`, `c 3 ∈ {0, 1}`, `r = A + 2*c - 1 - c 3 ∈ [1, A + 2*c - 1]`!
    have hs_eq2 : c 0 = 2 := by omega
    have hv_eq1 : c 2 = 1 := by omega
    have hr_ge1 : 1 ≤ r := by dsimp only [r]; rw [hs_eq2, hv_eq1]; omega
    have hr_le : r ≤ T.a M + 2 * T.c - 1 := by dsimp only [r]; rw [hs_eq2, hv_eq1]; omega
    have hcase : (1 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 2 ∧ 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2) ∨
        ((2 : ℝ) = 2 ∧ 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ ((T.a M + 2 * T.c - 1 : ℤ) : ℝ)) ∨
        ((r : ℝ) = 2 ∧ 2 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ ((T.xLen M j + 2 * T.β j l - 1 : ℤ) : ℝ)) := by
      by_cases hr2 : r ≤ 2
      · exact Or.inl ⟨by norm_num, le_rfl, by exact_mod_cast hr_ge1, by exact_mod_cast hr2⟩
      · exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast (by omega : 2 ≤ r), by exact_mod_cast hr_le⟩)
    have hu_le : (c 1 : ℝ) ≤ (T.xLen M j : ℝ) + (T.β j l : ℝ) * (r : ℝ) - 2 := by
      have h1 : c 1 ≤ T.xLen M j + T.β j l * r - 2 := by
        have hc1 : c 1 ≤ 1 := by omega
        by_cases hBd3 : 3 ≤ T.xLen M j + T.β j l * r
        · omega
        · exfalso
          have hB1 : T.xLen M j = 1 := by nlinarith
          have hd1 : T.β j l = 1 := by nlinarith
          have hr1 : r = 1 := by nlinarith
          have hA1 : T.a M = 1 := by dsimp only [r] at hr1; rw [hs_eq2, hv_eq1] at hr1; omega
          have hc1' : T.c = 1 := by
            have hc3 : c 3 ≤ 1 := by omega
            dsimp only [r] at hr1; rw [hs_eq2, hv_eq1] at hr1; nlinarith
          exact hnot4 ⟨hA1, hB1, hc1', hd1⟩
      have h1r : (c 1 : ℝ) ≤ ((T.xLen M j + T.β j l * r - 2 : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r ⊢; linarith
    have hv_le : (c 2 : ℝ) ≤ (T.a M : ℝ) + (T.c : ℝ) * 2 - (r : ℝ) := by
      have h1 : c 2 ≤ T.a M + T.c * 2 - r := by dsimp only [r]; rw [hs_eq2]; omega
      have h1r : (c 2 : ℝ) ≤ ((T.a M + T.c * 2 - r : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r ⊢; linarith
    obtain ⟨pt, hptM, hpts, hptu, hptr, hptv⟩ := hfour 2 (r : ℝ) (c 1 : ℝ) (c 2 : ℝ) hcase
      (by exact_mod_cast (by omega : 0 ≤ c 1)) hu_le (by exact_mod_cast (by omega : 0 ≤ c 2)) hv_le
    have hptw : DR M (T.yRay j) pt = (c 3 : ℝ) := by
      have hm := T.mass_sum_real M pt
      rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hpts, hptr, hptv] at hm
      have hr_r : (r : ℝ) = (T.a M : ℝ) + (T.c : ℝ) * 2 - (c 2 : ℝ) - (c 3 : ℝ) := by
        dsimp only [r]; rw [hs_eq2]; push_cast; ring
      push_cast at hm; linarith
    exact ⟨pt, hptM,
      by change DR M T.tRay pt = (c 0 : ℝ); rw [hs_eq2, hpts]; norm_num,
      hptu, hptv, hptw⟩

/-- **Section 11.2 ("What failure forces", Part 1):**
    Under `A_P = B_P = c = 1`, if `w = y_j = 0` fails at `s = 3, u = u₀, v = 2` on `Q`, then
    `2 ≤ A_Q`, `0 ≤ T.swap.p l`, `1 ≤ T.swap.β l k`, and `E_Q = T.tLen Q l + T.swap.p l * u₀ = 1`. -/
private lemma two_shared_E_eq_one (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc1 : T.c = 1)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hAP1 : T.a P = 1) (hBP1 : T.xLen P j = 1)
    (hz : InP (P.add Q) z) (hNP : ¬ SumTwoNarrow P)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0)
    (u₀ : ℤ) (hu₀ : u₀ = 0 ∨ u₀ = 1)
    (hfail : ¬ ∃ pt ∈ Q.toSet, DR Q T.tRay pt = 3 ∧ DR Q T.xRay pt = (u₀ : ℝ) ∧
      DR Q (T.yRay k) pt = 2 ∧ DR Q (T.yRay j) pt = 0) :
    2 ≤ T.a Q ∧ 0 ≤ T.swap.p l ∧ 1 ≤ T.swap.β l k ∧ T.tLen Q l + T.swap.p l * u₀ = 1 ∧
    (∀ pt ∈ Q.toSet, DR Q T.tRay pt = 3 → DR Q T.xRay pt = (u₀ : ℝ) →
      DR Q (T.yRay j) pt = 0 → DR Q (T.yRay k) pt ≤ 2 → False) := by
  have hc : 1 ≤ T.c := by omega
  have ha1 : T.a P = 1 ∨ T.a Q = 1 := Or.inl hAP1
  have hnot4P := T.two_shared_not_all_one hb0 hc hNP hjl hkl hjk hsh_j hβjk0
  have hd_pos : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j hord_l
  have hd2 : 2 ≤ T.β j l := by by_contra hlt; exact hnot4P ⟨hAP1, hBP1, hc1, by omega⟩
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j).1
  have hfourQ := T.two_shared_fourpoly hb0 hc ha1 hjl hkl hjk hord_l hsh_j hβjk0 Q
  have hp_j : T.p j = -1 := (T.shared_props (by omega) (by omega) hsh_j).2.2.1
  have hAQ_pos := T.a_pos Q
  have hBQ_pos := T.xLen_pos Q j
  -- Step 1: `2 ≤ T.a Q` (if `T.a Q = 1`, `hfourQ` at `(s = 3, r = 2)` already produces `(3, u₀, 2, 0)`!).
  have hAQ2 : 2 ≤ T.a Q := by
    by_contra hlt
    have hAQ1 : T.a Q = 1 := by omega
    apply hfail
    obtain ⟨pt, hptQ, hpts, hptu, hptr, hptv⟩ := hfourQ 3 2 (u₀ : ℝ) 2
      (Or.inr (Or.inr ⟨rfl, by norm_num, by exact_mod_cast (by nlinarith : (3 : ℤ) ≤ T.xLen Q j + 2 * T.β j l - 1)⟩))
      (by exact_mod_cast (by omega : 0 ≤ u₀))
      (by have : u₀ ≤ T.xLen Q j + T.β j l * 2 - 3 := by omega
          have h1 : (u₀ : ℝ) ≤ ((T.xLen Q j + T.β j l * 2 - 3 : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at h1 ⊢; linarith)
      (by norm_num) (by rw [hAQ1, hc1]; norm_num)
    have hptw : DR Q (T.yRay j) pt = 0 := by
      have hm := T.mass_sum_real Q pt
      rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAQ1, hpts, hptr, hptv] at hm; push_cast at hm; linarith
    exact ⟨pt, hptQ, hpts, hptu, hptv, hptw⟩
  -- Step 2: Reaching `s = 3, u = u₀, w = 0` on `Q` with ANY `0 ≤ v ≤ 2` is impossible (interpolating with `r = 2`)!
  have hno_v_le2 : ∀ pt ∈ Q.toSet, DR Q T.tRay pt = 3 → DR Q T.xRay pt = (u₀ : ℝ) →
      DR Q (T.yRay j) pt = 0 → DR Q (T.yRay k) pt ≤ 2 → False := by
    intro pt hptQ hpts hptu hptw hptv_le
    obtain ⟨pt_hi, hhiQ, hhis, hhiu, hhir, hhiv⟩ := hfourQ 3 2 (u₀ : ℝ) ((T.a Q + 1 : ℤ) : ℝ)
      (Or.inr (Or.inr ⟨rfl, by norm_num, by exact_mod_cast (by nlinarith : (3 : ℤ) ≤ T.xLen Q j + 2 * T.β j l - 1)⟩))
      (by exact_mod_cast (by omega : 0 ≤ u₀))
      (by have : u₀ ≤ T.xLen Q j + T.β j l * 2 - 3 := by omega
          have h1 : (u₀ : ℝ) ≤ ((T.xLen Q j + T.β j l * 2 - 3 : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at h1 ⊢; linarith)
      (by exact_mod_cast (by omega : (0 : ℤ) ≤ T.a Q + 1)) (by rw [hc1]; push_cast; linarith)
    have hhiw : DR Q (T.yRay j) pt_hi = 0 := by
      have hm := T.mass_sum_real Q pt_hi
      rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hhis, hhir, hhiv] at hm; push_cast at hm; linarith
    set v0 := DR Q (T.yRay k) pt
    set v1 : ℝ := ((T.a Q + 1 : ℤ) : ℝ)
    have hv1_ge3 : (3 : ℝ) ≤ v1 := by dsimp only [v1]; exact_mod_cast (by omega : (3 : ℤ) ≤ T.a Q + 1)
    have hden_pos : 0 < v1 - v0 := by linarith
    let lam : ℝ := (2 - v0) / (v1 - v0)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hlam1 : 0 ≤ 1 - lam := by have : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith); linarith
    refine hfail ⟨(1 - lam) • pt + lam • pt_hi, Q.convex_toSet hptQ hhiQ hlam1 hlam0 (by ring), ?_, ?_, ?_, ?_⟩
    · rw [DR_convex_comb Q _ (by ring), hpts, hhis]; ring
    · rw [DR_convex_comb Q _ (by ring), hptu, hhiu]; ring
    · rw [DR_convex_comb Q _ (by ring), hhiv]
      change (1 - lam) * v0 + lam * v1 = 2
      have hne : v1 - v0 ≠ 0 := ne_of_gt hden_pos
      dsimp only [lam]; field_simp [hne]; ring
    · rw [DR_convex_comb Q _ (by ring), hptw, hhiw]; ring
  -- Step 3: Terminal slack `T_ray = T.swap.primRay l` on `w = 0`: `T = D_M + p*u + β*v - s`.
  set T_ray := T.swap.primRay l
  set p_sl := T.swap.p l
  set β_v := T.swap.β l k
  have hT_w0 : ∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ), D M (T.yRay j) q = 0 →
      D M T_ray q = T.tLen M l + p_sl * D M T.xRay q + β_v * D M (T.yRay k) q - D M T.tRay q := by
    intro M q hqw
    have h := T.swap.D_primRay_eq M l q
    rw [fin3_sum_three hkl hjl hjk.symm, T.swap.β_self] at h
    change D M T_ray q = T.tLen M l - D M T.tRay q + p_sl * D M T.xRay q +
      (0 * D M (T.yRay l) q + β_v * D M (T.yRay k) q + T.swap.β l j * D M (T.yRay j) q) at h
    rw [hqw] at h; linarith
  have hT_w0R : ∀ (M : SmoothPolytopeD F) (pt : Fin 4 → ℝ), DR M (T.yRay j) pt = 0 →
      DR M T_ray pt = (T.tLen M l : ℝ) + (p_sl : ℝ) * DR M T.xRay pt +
        (β_v : ℝ) * DR M (T.yRay k) pt - DR M T.tRay pt := by
    intro M pt hptw
    have h := T.swap.DR_primRay_eq M l pt
    rw [fin3_sum_three hkl hjl hjk.symm, T.swap.β_self] at h
    change DR M T_ray pt = (T.tLen M l : ℝ) - DR M T.tRay pt + (p_sl : ℝ) * DR M T.xRay pt +
      ((0 : ℤ) * DR M (T.yRay l) pt + (β_v : ℝ) * DR M (T.yRay k) pt +
        (T.swap.β l j : ℝ) * DR M (T.yRay j) pt) at h
    rw [hptw] at h; push_cast at h; linarith
  -- Pure `l`-point at `s = 1, u = 4` lies in `Q` ⇒ `1 ≤ D_Q + 4*p_sl`!
  have hDQ_4p : 1 ≤ T.tLen Q l + 4 * p_sl := by
    let Y4 : Fin 3 → ℝ := fun r => if r = l then ((T.a Q + 1 : ℤ) : ℝ) else 0
    have hY4_0 : ∀ r, 0 ≤ Y4 r := fun r => by
      dsimp only [Y4]; split_ifs
      · exact_mod_cast (by omega : (0 : ℤ) ≤ T.a Q + 1)
      · exact le_rfl
    have hY4_sum : ∑ r : Fin 3, Y4 r = (T.a Q : ℝ) + (T.c : ℝ) * 1 := by
      dsimp only [Y4]; rw [Finset.sum_ite_eq' Finset.univ l, hc1]; simp
    have h4_le : (4 : ℝ) ≤ (T.xLen Q j : ℝ) + (T.p j : ℝ) * 1 + ∑ r : Fin 3, (T.β j r : ℝ) * Y4 r := by
      have hs : ∑ r : Fin 3, (T.β j r : ℝ) * Y4 r = (T.β j l : ℝ) * ((T.a Q + 1 : ℤ) : ℝ) := by
        dsimp only [Y4]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
      rw [hs, hp_j]
      have h1 : (4 : ℤ) ≤ T.xLen Q j + (-1) * 1 + T.β j l * (T.a Q + 1) := by nlinarith
      have h1r : ((4 : ℤ) : ℝ) ≤ ((T.xLen Q j + (-1) * 1 + T.β j l * (T.a Q + 1) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r ⊢; linarith
    obtain ⟨pt4, hpt4Q, hpt4x, hpt4t, hpt4y⟩ := hstrip Q 1 4 Y4 zero_le_one le_rfl hY4_0 hY4_sum (by norm_num) h4_le
    have hpt4w : DR Q (T.yRay j) pt4 = 0 := by rw [hpt4y j]; simp [Y4, hjl]
    have hpt4v : DR Q (T.yRay k) pt4 = 0 := by rw [hpt4y k]; simp [Y4, hkl]
    have hnn := mem_toSet_iff_DR.mp hpt4Q T_ray
    rw [hT_w0R Q pt4 hpt4w, hpt4x, hpt4t, hpt4v] at hnn
    have h1r : (1 : ℝ) ≤ ((T.tLen Q l + 4 * p_sl : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h1r
  -- Pure `l`-interval at `u₀`: `E_Q = D_Q + p_sl * u₀` satisfies `1 ≤ E_Q ≤ 2`, hence `0 ≤ p_sl` and `D_Q ≤ E_Q ≤ 2`!
  set E_Q : ℤ := T.tLen Q l + p_sl * u₀
  have hQ_ord : InP Q (T.swap.purePt Q l 1 1) := by rw [T.purePt_swap]; exact hord_l.2
  have hE_ge1 : 1 ≤ E_Q := by
    dsimp only [E_Q]; rcases hu₀ with rfl | rfl
    · simpa using T.tLen_pos Q l
    · have := T.swap.pure_end1_ge_one Q hQ_ord; change 1 ≤ T.tLen Q l + p_sl at this; linarith
  have hE_le2 : E_Q ≤ 2 := by
    by_contra hgt
    have hE3 : 3 ≤ E_Q := by omega
    have h3_mem : T.purePtR Q l (u₀ : ℝ) 3 ∈ Q.toSet := by
      rw [← T.purePtR_swap Q l]
      rcases hu₀ with rfl | rfl
      · have hE3' : (3 : ℤ) ≤ T.swap.xLen Q l := by
          dsimp only [E_Q] at hE3; change 3 ≤ T.tLen Q l; omega
        simpa using T.swap.purePtR_mem_xAxis Q l (by norm_num) (by exact_mod_cast hE3')
      · have hE3' : (3 : ℤ) ≤ T.swap.xLen Q l + T.swap.p l := by
          dsimp only [E_Q] at hE3; change 3 ≤ T.tLen Q l + p_sl; linarith
        simpa using T.swap.pure_interval_t1 Q hQ_ord (by norm_num) (by exact_mod_cast hE3')
    exact hno_v_le2 (T.purePtR Q l (u₀ : ℝ) 3) h3_mem (T.DR_tRay_purePtR Q l _ 3) (T.DR_xRay_purePtR Q l _ 3)
      (T.DR_yRay_purePtR_ne Q hjl _ 3) (by rw [T.DR_yRay_purePtR_ne Q hkl]; norm_num)
  have hp_sl_nn : 0 ≤ p_sl := by dsimp only [E_Q] at hE_le2; rcases hu₀ with rfl | rfl <;> omega
  have hDQ_le2 : T.tLen Q l ≤ 2 := by dsimp only [E_Q] at hE_le2; rcases hu₀ with rfl | rfl <;> omega
  -- Test `s = 4, r = 2, u = 0, w = 0` on `Q` ⇒ `1 ≤ β_v`!
  have hβ_pos : 1 ≤ β_v := by
    obtain ⟨pt4, hpt4Q, hpt4s, hpt4u, hpt4r, hpt4v⟩ := hfourQ 4 2 0 ((T.a Q + 2 : ℤ) : ℝ)
      (Or.inr (Or.inr ⟨rfl, by norm_num, by exact_mod_cast (by nlinarith : (4 : ℤ) ≤ T.xLen Q j + 2 * T.β j l - 1)⟩))
      le_rfl (by have : (0 : ℤ) ≤ T.xLen Q j + T.β j l * 2 - 4 := by nlinarith
                 have h1 : (0 : ℝ) ≤ ((T.xLen Q j + T.β j l * 2 - 4 : ℤ) : ℝ) := by exact_mod_cast this
                 push_cast at h1 ⊢; linarith)
      (by exact_mod_cast (by omega : (0 : ℤ) ≤ T.a Q + 2)) (by rw [hc1]; push_cast; linarith)
    have hpt4w : DR Q (T.yRay j) pt4 = 0 := by
      have hm := T.mass_sum_real Q pt4
      rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hpt4s, hpt4r, hpt4v] at hm; push_cast at hm; linarith
    have hnn := mem_toSet_iff_DR.mp hpt4Q T_ray
    rw [hT_w0R Q pt4 hpt4w, hpt4u, hpt4s, hpt4v] at hnn
    have hAQ2r : (4 : ℝ) ≤ ((T.a Q + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : (4 : ℤ) ≤ T.a Q + 2)
    have hDQr : (T.tLen Q l : ℝ) ≤ 2 := by exact_mod_cast hDQ_le2
    have hβr : (0 : ℝ) < (β_v : ℝ) := by nlinarith
    have : (0 : ℤ) < β_v := by exact_mod_cast hβr
    omega
  -- Step 4: Rule out `E_Q = 2`!
  have hE_eq1 : E_Q = 1 := by
    by_contra hne1
    have hE2 : E_Q = 2 := by omega
    rcases hu₀ with rfl | rfl
    · -- `u₀ = 0, D_Q = 2`: release `v` at `T.swap.wCone l`!
      have hDQ2 : T.tLen Q l = 2 := by simpa [E_Q] using hE2
      have hβr : (1 : ℝ) ≤ (β_v : ℝ) := by exact_mod_cast hβ_pos
      let lam : ℝ := 1 / (β_v : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr hβr
      have hlen1 : (1 : ℝ) ≤ (Q.edgeLength (T.swap.wCone l) (T.swap.wYIdx l k hkl) : ℝ) := by
        exact_mod_cast Q.edgeLength_pos (T.swap.wCone l) (T.swap.wYIdx l k hkl)
      let pt := toReal (Q.vertex (T.swap.wCone l)) + lam • toReal (F.edgeStep (T.swap.wCone l) (T.swap.wYIdx l k hkl))
      have hptQ : pt ∈ Q.toSet := edge_point_mem Q (T.swap.wCone l) (T.swap.wYIdx l k hkl) hlam0 (hlam1.trans hlen1)
      have hsl : ∀ m : Fin 4, DR Q (F.coneRays (T.swap.wCone l) m) pt = if m = T.swap.wYIdx l k hkl then lam else 0 := fun m => by
        dsimp only [pt]; rw [DR_add_smul_int, DR_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hptu : DR Q T.xRay pt = 0 := by
        change DR Q T.swap.tRay pt = 0; rw [← T.swap.coneRays_wTIdx l, hsl]; simp [T.swap.wTIdx_ne_wYIdx hkl]
      have hptT : DR Q T_ray pt = 0 := by
        dsimp only [T_ray]; rw [← T.swap.coneRays_wXIdx l, hsl]; simp [T.swap.wXIdx_ne_wYIdx hkl]
      have hptv : DR Q (T.yRay k) pt = lam := by
        change DR Q (T.swap.yRay k) pt = lam; rw [← T.swap.coneRays_wYIdx l k hkl, hsl]; simp
      have hptw : DR Q (T.yRay j) pt = 0 := by
        change DR Q (T.swap.yRay j) pt = 0
        rw [← T.swap.coneRays_wYIdx l j hjl, hsl]; simp [T.swap.wYIdx_ne_wYIdx hjl hkl hjk]
      have hpts : DR Q T.tRay pt = 3 := by
        have h := hT_w0R Q pt hptw; rw [hptT, hDQ2, hptu, hptv] at h
        have hm : (β_v : ℝ) * lam = 1 := mul_one_div_cancel (by linarith)
        push_cast at h; linarith
      exact hno_v_le2 pt hptQ hpts (by simpa using hptu) hptw (by rw [hptv]; linarith)
    · -- `u₀ = 1, D_Q + p_sl = 2`: check noncollapsed vs collapsed!
      have hE2' : T.tLen Q l + p_sl = 2 := by simpa [E_Q] using hE2
      by_cases hcol : T.swap.CollapsesAt Q l k hkl
      · -- Collapsed: `u + v ≤ 1 + q'*T` on `w = 0`, prove `q' ≥ 1` and `q'*β ≥ 2`, then apply `simplex_lift_fee`!
        obtain ⟨hQlt1, hray_k⟩ := (T.swap.collapsesAt_iff_fan Q hkl).mp hcol
        have hck : T.swap.cSec0 l k = -1 := (T.swap.collapse_ray_edgeLength_eq hkl hray_k).1
        set q' := T.swap.qSec l
        have hsec_w0 : ∀ pt : Fin 4 → ℝ, DR Q (T.yRay j) pt = 0 →
            DR Q (T.swap.secRay l) pt = 1 - DR Q T.xRay pt - DR Q (T.yRay k) pt + (q' : ℝ) * DR Q T_ray pt := by
          intro pt hptw
          have h := T.swap.DR_secRay_eq Q l pt
          rw [hQlt1, fin3_sum_three hkl hjl hjk.symm, T.swap.cSec0_self, hck] at h
          change DR Q (T.swap.secRay l) pt = (1 : ℤ) - DR Q T.xRay pt + (q' : ℝ) * DR Q T_ray pt +
            ((0 : ℤ) * DR Q (T.yRay l) pt + (-1 : ℤ) * DR Q (T.yRay k) pt +
              (T.swap.cSec0 l j : ℝ) * DR Q (T.yRay j) pt) at h
          rw [hptw] at h; push_cast at h; linarith
        -- `q' ≥ 1`: test `(s = 1, u = 1, r = 1, v = A_Q, w = 0) ∈ Q`!
        have hq'_pos : 1 ≤ q' := by
          let Y1 : Fin 3 → ℝ := fun r => if r = l then 1 else if r = k then (T.a Q : ℝ) else 0
          have hY1_0 : ∀ r, 0 ≤ Y1 r := fun r => by
            dsimp only [Y1]; split_ifs
            · exact zero_le_one
            · exact_mod_cast (by omega : (0 : ℤ) ≤ T.a Q)
            · exact le_rfl
          have hY1_sum : ∑ r : Fin 3, Y1 r = (T.a Q : ℝ) + (T.c : ℝ) * 1 := by
            rw [fin3_sum_three hkl hjl hjk.symm, hc1]; simp [Y1, hkl, hjl, hjk]; ring
          have h1_le : (1 : ℝ) ≤ (T.xLen Q j : ℝ) + (T.p j : ℝ) * 1 + ∑ r : Fin 3, (T.β j r : ℝ) * Y1 r := by
            rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hβjk0, hp_j]
            simp [Y1, hjk]
            have : (1 : ℤ) ≤ T.xLen Q j - 1 + T.β j l := by omega
            have hr : ((1 : ℤ) : ℝ) ≤ ((T.xLen Q j - 1 + T.β j l : ℤ) : ℝ) := by exact_mod_cast this
            push_cast at hr ⊢; linarith
          obtain ⟨pt1, hpt1Q, hpt1x, hpt1t, hpt1y⟩ := hstrip Q 1 1 Y1 zero_le_one le_rfl hY1_0 hY1_sum zero_le_one h1_le
          have hpt1w : DR Q (T.yRay j) pt1 = 0 := by rw [hpt1y j]; simp [Y1, hjl, hjk]
          have hpt1v : DR Q (T.yRay k) pt1 = (T.a Q : ℝ) := by rw [hpt1y k]; simp [Y1, hkl]
          have hT1 : DR Q T_ray pt1 = 1 + (β_v : ℝ) * (T.a Q : ℝ) := by
            rw [hT_w0R Q pt1 hpt1w, hpt1x, hpt1t, hpt1v]
            have hE2r : (T.tLen Q l : ℝ) + (p_sl : ℝ) = 2 := by exact_mod_cast hE2'
            linarith
          have hnn := mem_toSet_iff_DR.mp hpt1Q (T.swap.secRay l)
          rw [hsec_w0 pt1 hpt1w, hpt1x, hpt1v, hT1] at hnn
          have hAQr : (2 : ℝ) ≤ (T.a Q : ℝ) := by exact_mod_cast hAQ2
          have hβr : (1 : ℝ) ≤ (β_v : ℝ) := by exact_mod_cast hβ_pos
          have hTpos : (0 : ℝ) < 1 + (β_v : ℝ) * (T.a Q : ℝ) := by nlinarith
          have hq'r : (0 : ℝ) < (q' : ℝ) := by nlinarith
          have : (0 : ℤ) < q' := by exact_mod_cast hq'r
          omega
        -- `2 ≤ q' * β_v` (else `q' = β_v = 1`, giving `s ≤ D_Q + 1 ≤ 3` at `u = 0, w = 0`, contradicting `s = 4, r = 2`!).
        have hqβ2 : 2 ≤ q' * β_v := by
          by_contra hlt
          have hq'1 : q' = 1 := by nlinarith
          have hβ1 : β_v = 1 := by nlinarith
          obtain ⟨pt4, hpt4Q, hpt4s, hpt4u, hpt4r, hpt4v⟩ := hfourQ 4 2 0 ((T.a Q + 2 : ℤ) : ℝ)
            (Or.inr (Or.inr ⟨rfl, by norm_num, by exact_mod_cast (by nlinarith : (4 : ℤ) ≤ T.xLen Q j + 2 * T.β j l - 1)⟩))
            le_rfl (by have : (0 : ℤ) ≤ T.xLen Q j + T.β j l * 2 - 4 := by nlinarith
                       have h1 : (0 : ℝ) ≤ ((T.xLen Q j + T.β j l * 2 - 4 : ℤ) : ℝ) := by exact_mod_cast this
                       push_cast at h1 ⊢; linarith)
            (by exact_mod_cast (by omega : (0 : ℤ) ≤ T.a Q + 2)) (by rw [hc1]; push_cast; linarith)
          have hpt4w : DR Q (T.yRay j) pt4 = 0 := by
            have hm := T.mass_sum_real Q pt4
            rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hpt4s, hpt4r, hpt4v] at hm; push_cast at hm; linarith
          have hnn := mem_toSet_iff_DR.mp hpt4Q (T.swap.secRay l)
          rw [hsec_w0 pt4 hpt4w, hT_w0R Q pt4 hpt4w, hq'1, hβ1, hpt4u, hpt4s] at hnn
          have hDQr : (T.tLen Q l : ℝ) ≤ 2 := by exact_mod_cast hDQ_le2
          push_cast at hnn; linarith
        -- Lift the unit triangle to `T = 1` via `T.swap.collapse_X1_corner_lifts`, interpolate to `u = 1`, and apply `simplex_lift_fee`!
        obtain ⟨⟨pt_t, hpttQ, hpttT, hpttu, hpttv, hptto⟩, ⟨pt_k, hptkQ, hptkT, hptku, hptkv, hptko⟩⟩ :=
          T.swap.collapse_X1_corner_lifts Q hkl hray_k
        have hpttw : DR Q (T.yRay j) pt_t = 0 := hptto j hjl hjk
        have hptkw : DR Q (T.yRay j) pt_k = 0 := hptko j hjl hjk
        rw [hQlt1] at hpttu hptkv
        have hq'r : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pos
        have h1q_pos : (0 : ℝ) < 1 + (q' : ℝ) := by linarith
        let μ : ℝ := 1 / (1 + (q' : ℝ))
        have hμ0 : 0 ≤ μ := div_nonneg zero_le_one (le_of_lt h1q_pos)
        have hμ1 : 0 ≤ 1 - μ := by
          have : μ ≤ 1 := (div_le_one h1q_pos).mpr (by linarith)
          linarith
        let pt_mid : Fin 4 → ℝ := μ • pt_t + (1 - μ) • pt_k
        have hmidQ : pt_mid ∈ Q.toSet := Q.convex_toSet hpttQ hptkQ hμ0 hμ1 (by ring)
        have hmidT : DR Q T_ray pt_mid = 1 := by
          dsimp only [pt_mid]; rw [DR_convex_comb Q _ (by ring)]; change μ * DR Q (T.swap.primRay l) pt_t + (1 - μ) * DR Q (T.swap.primRay l) pt_k = 1
          rw [hpttT, hptkT]; ring
        have hmidu : DR Q T.xRay pt_mid = 1 := by
          dsimp only [pt_mid]; rw [DR_convex_comb Q _ (by ring)]
          change μ * DR Q T.swap.tRay pt_t + (1 - μ) * DR Q T.swap.tRay pt_k = 1
          rw [hpttu, hptku]
          have hne : 1 + (q' : ℝ) ≠ 0 := ne_of_gt h1q_pos
          change μ * (1 + (q' : ℝ)) + (1 - μ) * 0 = 1
          dsimp only [μ]; field_simp [hne]; ring
        have hmidv : DR Q (T.yRay k) pt_mid = (q' : ℝ) := by
          dsimp only [pt_mid]; rw [DR_convex_comb Q _ (by ring)]
          change μ * DR Q (T.swap.yRay k) pt_t + (1 - μ) * DR Q (T.swap.yRay k) pt_k = (q' : ℝ)
          rw [hpttv, hptkv]
          have hne : 1 + (q' : ℝ) ≠ 0 := ne_of_gt h1q_pos
          change μ * 0 + (1 - μ) * (1 + (q' : ℝ)) = (q' : ℝ)
          dsimp only [μ]; field_simp [hne]; ring
        have hmidw : DR Q (T.yRay j) pt_mid = 0 := by
          dsimp only [pt_mid]; rw [DR_convex_comb Q _ (by ring), hpttw, hptkw]; ring
        -- Now interpolate `T.swap.wLift Q l` (`T = 0, u = 1, v = 0, w = 0`) and `pt_mid` using `simplex_lift_fee`!
        obtain ⟨hlam0, hlam1, hfee_eq, hfee_v⟩ := simplex_lift_fee hq'_pos hqβ2
        set lam : ℝ := 1 / ((q' : ℝ) * (β_v : ℝ) - 1)
        obtain ⟨hwl_eq, hwl_in⟩ := T.swap.wLift_eq_purePt Q l
        let pt_wl : Fin 4 → ℝ := toReal (T.swap.wLift Q l)
        have hwlQ : pt_wl ∈ Q.toSet := inP_iff.mp hwl_in
        have hwl_u : DR Q T.xRay pt_wl = 1 := by
          dsimp only [pt_wl]; rw [hwl_eq, T.purePt_swap, DR_toReal, T.D_xRay_purePt]; norm_num
        have hwl_s : DR Q T.tRay pt_wl = 2 := by
          dsimp only [pt_wl]; rw [hwl_eq, T.purePt_swap, DR_toReal, T.D_tRay_purePt]
          change ((T.tLen Q l + p_sl : ℤ) : ℝ) = 2; rw [hE2']; norm_num
        have hwl_v : DR Q (T.yRay k) pt_wl = 0 := by
          dsimp only [pt_wl]; rw [hwl_eq, T.purePt_swap, DR_toReal, T.D_yRay_purePt_ne Q hkl]; norm_num
        have hwl_w : DR Q (T.yRay j) pt_wl = 0 := by
          dsimp only [pt_wl]; rw [hwl_eq, T.purePt_swap, DR_toReal, T.D_yRay_purePt_ne Q hjl]; norm_num
        have hwl_T : DR Q T_ray pt_wl = 0 := by
          rw [hT_w0R Q pt_wl hwl_w, hwl_u, hwl_v, hwl_s]
          have : (T.tLen Q l : ℝ) + (p_sl : ℝ) = 2 := by exact_mod_cast hE2'
          linarith
        let pt_res : Fin 4 → ℝ := (1 - lam) • pt_wl + lam • pt_mid
        have hresQ : pt_res ∈ Q.toSet := Q.convex_toSet hwlQ hmidQ (by linarith) hlam0 (by ring)
        have hres_u : DR Q T.xRay pt_res = 1 := by
          dsimp only [pt_res]; rw [DR_convex_comb Q _ (by ring), hwl_u, hmidu]; ring
        have hres_w : DR Q (T.yRay j) pt_res = 0 := by
          dsimp only [pt_res]; rw [DR_convex_comb Q _ (by ring), hwl_w, hmidw]; ring
        have hres_T : DR Q T_ray pt_res = lam := by
          dsimp only [pt_res]; rw [DR_convex_comb Q _ (by ring), hwl_T, hmidT]; ring
        have hres_v : DR Q (T.yRay k) pt_res = lam * (q' : ℝ) := by
          dsimp only [pt_res]; rw [DR_convex_comb Q _ (by ring), hwl_v, hmidv]; ring
        have hres_s : DR Q T.tRay pt_res = 3 := by
          have h := hT_w0R Q pt_res hres_w
          rw [hres_T, hres_u, hres_v] at h
          have : (T.tLen Q l : ℝ) + (p_sl : ℝ) = 2 := by exact_mod_cast hE2'
          linarith
        have hres_v_le2 : DR Q (T.yRay k) pt_res ≤ 2 := by
          rw [hres_v, hfee_v]
          have hden_pos : (0 : ℝ) < (q' : ℝ) * (β_v : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (q' : ℝ) * (β_v : ℝ) := by exact_mod_cast hqβ2
            linarith
          rw [div_le_iff₀ hden_pos]
          have h2 : q' ≤ 2 * (q' * β_v - 1) := by
            by_cases hβ2 : 2 ≤ β_v
            · nlinarith
            · have hβ1 : β_v = 1 := by omega
              have hq'2 : 2 ≤ q' := by nlinarith
              nlinarith
          have h2r : (q' : ℝ) ≤ ((2 * (q' * β_v - 1) : ℤ) : ℝ) := by exact_mod_cast h2
          push_cast at h2r; linarith
        exact hno_v_le2 pt_res hresQ hres_s (by simpa using hres_u) hres_w hres_v_le2
      · -- Noncollapsed: `T.swap.wYLift Q l k` gains `β_v * M ≥ 1` on `T = 0`, so interpolating reaches `s = 3` at `v = 1/β_v ≤ 1`!
        obtain ⟨hpin, hu1, hT0, hoth, _⟩ := T.swap.wYLift_slacks Q hkl
        have hM_pos : 1 ≤ D Q (T.yRay k) (T.swap.wYLift Q l k hkl) := by
          have hnn := hpin (T.yRay k)
          have hne : D Q (T.yRay k) (T.swap.wYLift Q l k hkl) ≠ 0 := mt (T.swap.collapsesAt_iff_y_zero Q hkl).mpr hcol
          omega
        set Mv := D Q (T.yRay k) (T.swap.wYLift Q l k hkl)
        have hw0 : D Q (T.yRay j) (T.swap.wYLift Q l k hkl) = 0 := hoth j hjl hjk
        have hs_yl : D Q T.tRay (T.swap.wYLift Q l k hkl) = 2 + β_v * Mv := by
          have h := hT_w0 Q (T.swap.wYLift Q l k hkl) hw0
          change D Q T.xRay _ = 1 at hu1; rw [hT0, hu1] at h; linarith
        have hβM_int : (1 : ℤ) ≤ β_v * Mv := one_le_mul_of_one_le_of_one_le hβ_pos hM_pos
        have hβM_ge1 : (1 : ℝ) ≤ (β_v : ℝ) * (Mv : ℝ) := by exact_mod_cast hβM_int
        let lam : ℝ := 1 / ((β_v : ℝ) * (Mv : ℝ))
        have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr hβM_ge1
        obtain ⟨hwl_eq, hwl_in⟩ := T.swap.wLift_eq_purePt Q l
        let pt := (1 - lam) • toReal (T.swap.wLift Q l) + lam • toReal (T.swap.wYLift Q l k hkl)
        have hptQ : pt ∈ Q.toSet := Q.convex_toSet (inP_iff.mp hwl_in) (inP_iff.mp hpin) (by linarith) hlam0 (by ring)
        have hpts : DR Q T.tRay pt = 3 := by
          dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
            T.D_tRay_purePt, hs_yl]
          have hE2r : ((T.tLen Q l + p_sl : ℤ) : ℝ) = 2 := by rw [hE2']; norm_num
          change (1 - lam) * ((T.tLen Q l + p_sl : ℤ) : ℝ) + lam * ((2 + β_v * Mv : ℤ) : ℝ) = 3
          have hne : (β_v : ℝ) * (Mv : ℝ) ≠ 0 := by linarith
          rw [hE2r]; dsimp only [lam]; push_cast; field_simp [hne]; ring
        have hptu : DR Q T.xRay pt = 1 := by
          dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
            T.D_xRay_purePt]; change (1 - lam) * (1 : ℝ) + lam * (D Q T.swap.tRay _ : ℝ) = 1; rw [hu1]; push_cast; ring
        have hptw : DR Q (T.yRay j) pt = 0 := by
          dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
            T.D_yRay_purePt_ne Q hjl, hw0]; norm_num
        have hptv : DR Q (T.yRay k) pt ≤ 2 := by
          dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
            T.D_yRay_purePt_ne Q hkl]
          have hβr : (1 : ℝ) ≤ (β_v : ℝ) := by exact_mod_cast hβ_pos
          have hMr : (1 : ℝ) ≤ (Mv : ℝ) := by exact_mod_cast hM_pos
          have hβne : (β_v : ℝ) ≠ 0 := by linarith
          have hMne : (Mv : ℝ) ≠ 0 := by linarith
          have heq : lam * (Mv : ℝ) = 1 / (β_v : ℝ) := by dsimp only [lam]; field_simp [hβne, hMne]
          have hle1 : 1 / (β_v : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβr
          change (1 - lam) * ((0 : ℤ) : ℝ) + lam * (Mv : ℝ) ≤ 2; rw [Int.cast_zero]; linarith
        exact hno_v_le2 pt hptQ hpts (by simpa using hptu) hptw hptv
  exact ⟨hAQ2, hp_sl_nn, hβ_pos, hE_eq1, hno_v_le2⟩

/-- **Section 11.2 ("What failure forces", Part 2):**
    When `A_P = B_P = c = 1` (hence `d ≥ 2`), if the extreme `w = y_j = 0` fails at
    `s = 3, r = A_Q + 1` (i.e. `v = 2`) for some `u₀ ∈ {0, 1}` on `Q`, then
    `2 ≤ A_Q`, `0 ≤ T.swap.p l`, `T.swap.β l k = 1`, and `2 ≤ T.tLen P l`. -/
private lemma two_shared_failure_forces (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc1 : T.c = 1)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hAP1 : T.a P = 1) (hBP1 : T.xLen P j = 1)
    (hz : InP (P.add Q) z) (hNP : ¬ SumTwoNarrow P)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0)
    (u₀ : ℤ) (hu₀ : u₀ = 0 ∨ u₀ = 1)
    (hfail : ¬ ∃ pt ∈ Q.toSet, DR Q T.tRay pt = 3 ∧ DR Q T.xRay pt = (u₀ : ℝ) ∧
      DR Q (T.yRay k) pt = 2 ∧ DR Q (T.yRay j) pt = 0) :
    2 ≤ T.a Q ∧ 0 ≤ T.swap.p l ∧ T.swap.β l k = 1 ∧ 2 ≤ T.tLen P l := by
  obtain ⟨hAQ2, hp_sl_nn, hβ_pos, hE_eq1, hno_v_le2⟩ :=
    T.two_shared_E_eq_one P Q z hb0 hc1 hjl hkl hjk hAP1 hBP1 hz hNP hord_l hsh_j hβjk0 u₀ hu₀ hfail
  have hc : 1 ≤ T.c := by omega
  have ha1 : T.a P = 1 ∨ T.a Q = 1 := Or.inl hAP1
  have hnot4P := T.two_shared_not_all_one hb0 hc hNP hjl hkl hjk hsh_j hβjk0
  have hd_pos : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j hord_l
  have hd2 : 2 ≤ T.β j l := by by_contra hlt; exact hnot4P ⟨hAP1, hBP1, hc1, by omega⟩
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j).1
  have hstrip_r := T.two_shared_strip_r hb0 hc hjl hkl hjk hord_l hsh_j hβjk0
  have hfourP := T.two_shared_fourpoly hb0 hc ha1 hjl hkl hjk hord_l hsh_j hβjk0 P
  have hp_j : T.p j = -1 := (T.shared_props (by omega) (by omega) hsh_j).2.2.1
  have hBQ_pos := T.xLen_pos Q j
  set T_ray := T.swap.primRay l
  set p_sl := T.swap.p l
  set β_v := T.swap.β l k
  set E_Q : ℤ := T.tLen Q l + p_sl * u₀
  have hT_w0 : ∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ), D M (T.yRay j) q = 0 →
      D M T_ray q = T.tLen M l + p_sl * D M T.xRay q + β_v * D M (T.yRay k) q - D M T.tRay q := by
    intro M q hqw
    have h := T.swap.D_primRay_eq M l q
    rw [fin3_sum_three hkl hjl hjk.symm, T.swap.β_self] at h
    change D M T_ray q = T.tLen M l - D M T.tRay q + p_sl * D M T.xRay q +
      (0 * D M (T.yRay l) q + β_v * D M (T.yRay k) q + T.swap.β l j * D M (T.yRay j) q) at h
    rw [hqw] at h; linarith
  have hT_w0R : ∀ (M : SmoothPolytopeD F) (pt : Fin 4 → ℝ), DR M (T.yRay j) pt = 0 →
      DR M T_ray pt = (T.tLen M l : ℝ) + (p_sl : ℝ) * DR M T.xRay pt +
        (β_v : ℝ) * DR M (T.yRay k) pt - DR M T.tRay pt := by
    intro M pt hptw
    have h := T.swap.DR_primRay_eq M l pt
    rw [fin3_sum_three hkl hjl hjk.symm, T.swap.β_self] at h
    change DR M T_ray pt = (T.tLen M l : ℝ) - DR M T.tRay pt + (p_sl : ℝ) * DR M T.xRay pt +
      ((0 : ℤ) * DR M (T.yRay l) pt + (β_v : ℝ) * DR M (T.yRay k) pt +
        (T.swap.β l j : ℝ) * DR M (T.yRay j) pt) at h
    rw [hptw] at h; push_cast at h; linarith
  -- Step 5: Now `E_Q = 1` and `D_Q = 1`! Deduce `β_v = 1` and `K_Q + h*u₀ ≤ 1`!
  have hDQ1 : T.tLen Q l = 1 := by have := T.tLen_pos Q l; dsimp only [E_Q] at hE_eq1; rcases hu₀ with rfl | rfl <;> omega
  have hp_eq0_if_u1 : u₀ = 1 → p_sl = 0 := fun h1 => by dsimp only [E_Q] at hE_eq1; rw [h1, hDQ1] at hE_eq1; omega
  have hnc_Q_if_u1 : u₀ = 1 → ¬ T.swap.CollapsesAt Q l k hkl := by
    intro hu1 hcol
    have hp0 := hp_eq0_if_u1 hu1
    have hlt1 : Q.edgeLength (T.swap.wCone l) (T.swap.wTIdx l) = 1 :=
      ((T.swap.collapsesAt_iff_fan Q hkl).mp hcol).1
    -- Test `s = 1, u = 4, v = 0, w = 0` (`T = 0`) in `T.swap.secRay l` → `1 - 4 = -3 < 0`!
    let Y4 : Fin 3 → ℝ := fun r => if r = l then ((T.a Q + 1 : ℤ) : ℝ) else 0
    have hY4_0 : ∀ r, 0 ≤ Y4 r := fun r => by
      dsimp only [Y4]; split_ifs
      · exact_mod_cast (by omega : (0 : ℤ) ≤ T.a Q + 1)
      · exact le_rfl
    have hY4_sum : ∑ r : Fin 3, Y4 r = (T.a Q : ℝ) + (T.c : ℝ) * 1 := by
      dsimp only [Y4]; rw [Finset.sum_ite_eq' Finset.univ l, hc1]; simp
    have h4_le : (4 : ℝ) ≤ (T.xLen Q j : ℝ) + (T.p j : ℝ) * 1 + ∑ r : Fin 3, (T.β j r : ℝ) * Y4 r := by
      have hs : ∑ r : Fin 3, (T.β j r : ℝ) * Y4 r = (T.β j l : ℝ) * ((T.a Q + 1 : ℤ) : ℝ) := by
        dsimp only [Y4]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; simp
      rw [hs, hp_j]
      have h1 : (4 : ℤ) ≤ T.xLen Q j + (-1) * 1 + T.β j l * (T.a Q + 1) := by nlinarith
      have h1r : ((4 : ℤ) : ℝ) ≤ ((T.xLen Q j + (-1) * 1 + T.β j l * (T.a Q + 1) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h1r ⊢; linarith
    obtain ⟨pt4, hpt4Q, hpt4x, hpt4t, hpt4y⟩ := hstrip Q 1 4 Y4 zero_le_one le_rfl hY4_0 hY4_sum (by norm_num) h4_le
    have hpt4w : DR Q (T.yRay j) pt4 = 0 := by rw [hpt4y j]; simp [Y4, hjl]
    have hpt4v : DR Q (T.yRay k) pt4 = 0 := by rw [hpt4y k]; simp [Y4, hkl]
    have hpt4T : DR Q T_ray pt4 = 0 := by rw [hT_w0R Q pt4 hpt4w, hDQ1, hp0, hpt4x, hpt4t, hpt4v]; norm_num
    have hnn := mem_toSet_iff_DR.mp hpt4Q (T.swap.secRay l)
    rw [T.swap.DR_secRay_eq Q l pt4, hlt1, fin3_sum_three hkl hjl hjk.symm, T.swap.cSec0_self] at hnn
    change 0 ≤ (1 : ℤ) - DR Q T.xRay pt4 + (T.swap.qSec l : ℝ) * DR Q T_ray pt4 +
      ((0 : ℤ) * DR Q (T.yRay l) pt4 + (T.swap.cSec0 l k : ℝ) * DR Q (T.yRay k) pt4 +
        (T.swap.cSec0 l j : ℝ) * DR Q (T.yRay j) pt4) at hnn
    rw [hpt4x, hpt4T, hpt4v, hpt4w] at hnn; push_cast at hnn; linarith
  -- Define `K_ray = oppRay F (T.swap.wCone l) (T.swap.wYIdx l k)` and its expansion on `w = 0`:
  -- `D M K_ray = K M + h_K * u + q_K * T - v`.
  set K_ray := oppRay F (T.swap.wCone l) (T.swap.wYIdx l k hkl)
  set K_len : SmoothPolytopeD F → ℤ := fun M => M.edgeLength (T.swap.wCone l) (T.swap.wYIdx l k hkl)
  set h_K : ℤ := -E F K_ray (F.edgeStep (T.swap.wCone l) (T.swap.wTIdx l))
  set q_K : ℤ := -E F K_ray (F.edgeStep (T.swap.wCone l) (T.swap.wXIdx l))
  have hK_w0 : ∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ), D M (T.yRay j) q = 0 →
      D M K_ray q = K_len M + h_K * D M T.xRay q + q_K * D M T_ray q - D M (T.yRay k) q := by
    intro M q hqw
    dsimp only [K_ray, K_len]
    rw [D_oppRay_eq M (T.swap.wCone l) (T.swap.wYIdx l k hkl) q, T.swap.coneRays_wYIdx l k hkl]
    have herase : Finset.univ.erase (T.swap.wYIdx l k hkl) =
        {T.swap.wXIdx l, T.swap.wTIdx l, T.swap.wYIdx l j hjl} := by
      ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        let π := equivOfFour (T.swap.wYIdx l k hkl) (T.swap.wXIdx l) (T.swap.wTIdx l) (T.swap.wYIdx l j hjl)
          (T.swap.wXIdx_ne_wYIdx hkl).symm (T.swap.wTIdx_ne_wYIdx hkl).symm
          (T.swap.wYIdx_ne_wYIdx hkl hjl hjk.symm) (T.swap.wXIdx_ne_wTIdx l)
          (T.swap.wXIdx_ne_wYIdx hjl) (T.swap.wTIdx_ne_wYIdx hjl)
        obtain ⟨idx, rfl⟩ := π.surjective m
        fin_cases idx
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact T.swap.wXIdx_ne_wYIdx hkl
        · exact T.swap.wTIdx_ne_wYIdx hkl
        · exact T.swap.wYIdx_ne_wYIdx hjl hkl hjk
    rw [herase, Finset.sum_insert (by simp [T.swap.wXIdx_ne_wTIdx l, T.swap.wXIdx_ne_wYIdx hjl]),
      Finset.sum_insert (by simp [T.swap.wTIdx_ne_wYIdx hjl]), Finset.sum_singleton,
      T.swap.coneRays_wXIdx l, T.swap.coneRays_wTIdx l, T.swap.coneRays_wYIdx l j hjl]
    change M.edgeLength (T.swap.wCone l) (T.swap.wYIdx l k hkl) - D M (T.yRay k) q +
      (q_K * D M T_ray q + (h_K * D M T.xRay q +
        (-E F K_ray (F.edgeStep (T.swap.wCone l) (T.swap.wYIdx l j hjl))) * D M (T.yRay j) q)) = _
    rw [hqw]; ring
  -- On `Q` at `u₀`: the `v`-endpoint on `T = w = 0` is `M_v := K_len Q + h_K * u₀ ≥ 1`!
  have hMv_pt : ∃ pt_v ∈ Q.toSet, DR Q T.xRay pt_v = (u₀ : ℝ) ∧ DR Q T_ray pt_v = 0 ∧
      DR Q (T.yRay j) pt_v = 0 ∧ DR Q (T.yRay k) pt_v = ((K_len Q + h_K * u₀ : ℤ) : ℝ) ∧
      1 ≤ K_len Q + h_K * u₀ := by
    rcases hu₀ with rfl | rfl
    · let τ := T.swap.wYAdj l k hkl
      have hτ_u : D Q T.xRay (Q.vertex τ) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone l) (T.swap.wYIdx l k hkl) (T.swap.wTIdx l) (T.swap.wTIdx_ne_wYIdx hkl)
        rw [T.swap.coneRays_wTIdx l] at hm; change F.coneRays τ m = T.swap.tRay at hm
        change D Q T.swap.tRay _ = 0; rw [← hm, D_tight]
      have hτ_T : D Q T_ray (Q.vertex τ) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone l) (T.swap.wYIdx l k hkl) (T.swap.wXIdx l) (T.swap.wXIdx_ne_wYIdx hkl)
        rw [T.swap.coneRays_wXIdx l] at hm; change F.coneRays τ m = T.swap.primRay l at hm
        dsimp only [T_ray]; rw [← hm, D_tight]
      have hτ_w : D Q (T.yRay j) (Q.vertex τ) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone l) (T.swap.wYIdx l k hkl) (T.swap.wYIdx l j hjl)
          (T.swap.wYIdx_ne_wYIdx hjl hkl hjk)
        rw [T.swap.coneRays_wYIdx l j hjl] at hm; change F.coneRays τ m = T.swap.yRay j at hm
        change D Q (T.swap.yRay j) _ = 0; rw [← hm, D_tight]
      have hτ_K : D Q K_ray (Q.vertex τ) = 0 := D_tight Q τ (oppIdx F (T.swap.wCone l) (T.swap.wYIdx l k hkl))
      have hτ_v : D Q (T.yRay k) (Q.vertex τ) = K_len Q := by
        have h := hK_w0 Q (Q.vertex τ) hτ_w; rw [hτ_K, hτ_u, hτ_T] at h; omega
      refine ⟨toReal (Q.vertex τ), Q.vertex_mem τ, by rw [DR_toReal, hτ_u],
        by rw [DR_toReal, hτ_T]; norm_num, by rw [DR_toReal, hτ_w]; norm_num,
        by rw [DR_toReal, hτ_v]; simp, by simpa using Q.edgeLength_pos (T.swap.wCone l) (T.swap.wYIdx l k hkl)⟩
    · obtain ⟨hpin, hu1, hT0, hoth, hK0⟩ := T.swap.wYLift_slacks Q hkl
      have hw0 : D Q (T.yRay j) (T.swap.wYLift Q l k hkl) = 0 := hoth j hjl hjk
      have hv_eq : D Q (T.yRay k) (T.swap.wYLift Q l k hkl) = K_len Q + h_K := by
        have h := hK_w0 Q (T.swap.wYLift Q l k hkl) hw0
        change D Q T.xRay _ = 1 at hu1; change D Q K_ray _ = 0 at hK0
        rw [hK0, hu1, hT0] at h; linarith
      have hv_pos : 1 ≤ K_len Q + h_K := by
        have hnn := hpin (T.yRay k)
        have hne : D Q (T.yRay k) (T.swap.wYLift Q l k hkl) ≠ 0 :=
          mt (T.swap.collapsesAt_iff_y_zero Q hkl).mpr (hnc_Q_if_u1 rfl)
        omega
      refine ⟨toReal (T.swap.wYLift Q l k hkl), inP_iff.mp hpin,
        by rw [DR_toReal]; change (D Q T.swap.tRay _ : ℝ) = 1; rw [hu1]; norm_num,
        by rw [DR_toReal]; change (D Q (T.swap.primRay l) _ : ℝ) = 0; rw [hT0]; norm_num,
        by rw [DR_toReal, hw0]; norm_num, by rw [DR_toReal, hv_eq]; simp, by simpa using hv_pos⟩
  -- Interpolating `(u₀, s = 1, v = 0, w = 0)` and `pt_v` (`u₀, s = 1 + β_v * Mv, v = Mv, w = 0`)
  -- forces `β_v = 1` AND `K_len Q + h_K * u₀ = 1`!
  obtain ⟨pt_v, hptvQ, hptvu, hptvT, hptvw, hptvv, hMv1⟩ := hMv_pt
  have hβ1_and_Mv1 : β_v = 1 ∧ K_len Q + h_K * u₀ = 1 := by
    have hptvs : DR Q T.tRay pt_v = 1 + (β_v : ℝ) * ((K_len Q + h_K * u₀ : ℤ) : ℝ) := by
      have h := hT_w0R Q pt_v hptvw
      rw [hptvT, hptvu, hptvv] at h
      have hE1r : (T.tLen Q l : ℝ) + (p_sl : ℝ) * (u₀ : ℝ) = 1 := by exact_mod_cast hE_eq1
      linarith
    have hβM_lt2 : β_v * (K_len Q + h_K * u₀) < 2 := by
      by_contra hge2
      push Not at hge2
      have hβMr : (2 : ℝ) ≤ (β_v : ℝ) * ((K_len Q + h_K * u₀ : ℤ) : ℝ) := by exact_mod_cast hge2
      let lam : ℝ := 2 / ((β_v : ℝ) * ((K_len Q + h_K * u₀ : ℤ) : ℝ))
      have hlam0 : 0 ≤ lam := div_nonneg (by norm_num) (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr hβMr
      have h10_mem : T.purePtR Q l (u₀ : ℝ) 1 ∈ Q.toSet := by
        rcases hu₀ with rfl | rfl
        · simpa using T.purePtR_mem_tAxis Q l zero_le_one (by exact_mod_cast T.tLen_pos Q l)
        · have h := inP_iff.mp hord_l.2; rw [T.toReal_purePt] at h; simpa using h
      let pt := (1 - lam) • T.purePtR Q l (u₀ : ℝ) 1 + lam • pt_v
      have hptQ : pt ∈ Q.toSet := Q.convex_toSet h10_mem hptvQ (by linarith) hlam0 (by ring)
      have hpts : DR Q T.tRay pt = 3 := by
        dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), T.DR_tRay_purePtR, hptvs]
        dsimp only [lam]; field_simp [show (β_v : ℝ) * ((K_len Q + h_K * u₀ : ℤ) : ℝ) ≠ 0 by linarith]; ring
      have hptu : DR Q T.xRay pt = (u₀ : ℝ) := by
        dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), T.DR_xRay_purePtR, hptvu]; ring
      have hptw : DR Q (T.yRay j) pt = 0 := by
        dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), T.DR_yRay_purePtR_ne Q hjl, hptvw]; ring
      have hptv_le2 : DR Q (T.yRay k) pt ≤ 2 := by
        dsimp only [pt]; rw [DR_convex_comb Q _ (by ring), T.DR_yRay_purePtR_ne Q hkl, hptvv]
        have hβr : (1 : ℝ) ≤ (β_v : ℝ) := by exact_mod_cast hβ_pos
        have hMr : (1 : ℝ) ≤ ((K_len Q + h_K * u₀ : ℤ) : ℝ) := by exact_mod_cast hMv1
        have heq : lam * ((K_len Q + h_K * u₀ : ℤ) : ℝ) = 2 / (β_v : ℝ) := by
          dsimp only [lam]; field_simp [show (β_v : ℝ) ≠ 0 by linarith, show ((K_len Q + h_K * u₀ : ℤ) : ℝ) ≠ 0 by linarith]
        have hle2 : 2 / (β_v : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith
      exact hno_v_le2 pt hptQ hpts hptu hptw hptv_le2
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hβ1, hMv_eq1⟩ := hβ1_and_Mv1
  -- Step 6: Prove `2 ≤ T.tLen P l` (`D_P ≥ 2`)!
  have hDP2 : 2 ≤ T.tLen P l := by
    by_contra hlt
    have hDP1 : T.tLen P l = 1 := by have := T.tLen_pos P l; omega
    -- On `P` at `u = 0, w = 0`: `T = 2 - r`!
    have hT_P_u0 : ∀ q : Fin 4 → ℤ, D P T.xRay q = 0 → D P (T.yRay j) q = 0 →
        D P T_ray q = 2 - D P (T.yRay l) q := by
      intro q hqu hqw
      have h1 := hT_w0 P q hqw
      have hm := T.mass_sum P q
      rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAP1, hqw] at hm
      rw [hDP1, hqu, hβ1] at h1; linarith
    -- Test `s = B_P + 2*d - 1, r = 2, u = 0, w = 0` on `P` ⇒ `B_P + 2*d - 1 ≤ 1 + K_len P`!
    have hKP_ge : 1 + 2 * T.β j l - 1 ≤ 1 + K_len P := by
      obtain ⟨ptP, hptPM, hptPs, hptPu, hptPr, hptPv⟩ :=
        hfourP ((1 + 2 * T.β j l - 1 : ℤ) : ℝ) 2 0 ((1 + (1 + 2 * T.β j l - 1) - 2 : ℤ) : ℝ)
          (Or.inr (Or.inr ⟨rfl, by exact_mod_cast (by nlinarith : (2 : ℤ) ≤ 1 + 2 * T.β j l - 1), by rw [hBP1]⟩))
          le_rfl (by rw [hBP1]; push_cast; linarith)
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ 1 + (1 + 2 * T.β j l - 1) - 2))
          (by rw [hAP1, hc1]; push_cast; linarith)
      have hptPw : DR P (T.yRay j) ptP = 0 := by
        have hm := T.mass_sum_real P ptP
        rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAP1, hptPs, hptPr, hptPv] at hm; push_cast at hm; linarith
      have hptPT : DR P T_ray ptP = 0 := by
        rw [hT_w0R P ptP hptPw, hDP1, hptPu, hβ1, hptPs, hptPv]; push_cast; ring
      -- Evaluate `K_ray ≥ 0` at `ptP` (using integer lift or real expansion at `wCone' l`!).
      have hKR : DR P K_ray ptP = (K_len P : ℝ) + (h_K : ℝ) * DR P T.xRay ptP +
          (q_K : ℝ) * DR P T_ray ptP - DR P (T.yRay k) ptP := by
        dsimp only [K_ray, K_len]
        rw [DR_oppRay_eq P (T.swap.wCone l) (T.swap.wYIdx l k hkl) ptP, T.swap.coneRays_wYIdx l k hkl]
        have herase : Finset.univ.erase (T.swap.wYIdx l k hkl) =
            {T.swap.wXIdx l, T.swap.wTIdx l, T.swap.wYIdx l j hjl} := by
          ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hne
            let π := equivOfFour (T.swap.wYIdx l k hkl) (T.swap.wXIdx l) (T.swap.wTIdx l) (T.swap.wYIdx l j hjl)
              (T.swap.wXIdx_ne_wYIdx hkl).symm (T.swap.wTIdx_ne_wYIdx hkl).symm
              (T.swap.wYIdx_ne_wYIdx hkl hjl hjk.symm) (T.swap.wXIdx_ne_wTIdx l)
              (T.swap.wXIdx_ne_wYIdx hjl) (T.swap.wTIdx_ne_wYIdx hjl)
            obtain ⟨idx, rfl⟩ := π.surjective m
            fin_cases idx
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact T.swap.wXIdx_ne_wYIdx hkl
            · exact T.swap.wTIdx_ne_wYIdx hkl
            · exact T.swap.wYIdx_ne_wYIdx hjl hkl hjk
        rw [herase, Finset.sum_insert (by simp [T.swap.wXIdx_ne_wTIdx l, T.swap.wXIdx_ne_wYIdx hjl]),
          Finset.sum_insert (by simp [T.swap.wTIdx_ne_wYIdx hjl]), Finset.sum_singleton,
          T.swap.coneRays_wXIdx l, T.swap.coneRays_wTIdx l, T.swap.coneRays_wYIdx l j hjl]
        change (P.edgeLength (T.swap.wCone l) (T.swap.wYIdx l k hkl) : ℝ) - DR P (T.yRay k) ptP +
          ((q_K : ℝ) * DR P T_ray ptP + ((h_K : ℝ) * DR P T.xRay ptP +
            (-(E F K_ray (F.edgeStep (T.swap.wCone l) (T.swap.wYIdx l j hjl))) : ℝ) * DR P (T.yRay j) ptP)) = _
        rw [hptPw]; ring
      have hnn := mem_toSet_iff_DR.mp hptPM K_ray
      rw [hKR, hptPu, hptPT, hptPv] at hnn
      have hle' : ((1 + 2 * T.β j l - 1 : ℤ) : ℝ) ≤ ((1 + K_len P : ℤ) : ℝ) := by push_cast at hnn ⊢; linarith
      exact_mod_cast hle'
    -- Release `T_ray` at `τ := T.swap.wYAdj l k hkl` on `P` ⇒ `K_len P + q_K ≤ 1 + d`, hence `q_K ≤ 0`!
    have hqK_le0 : q_K ≤ 0 := by
      let τ := T.swap.wYAdj l k hkl
      obtain ⟨mT, hmT⟩ := F.adj_shares (T.swap.wCone l) (T.swap.wYIdx l k hkl) (T.swap.wXIdx l) (T.swap.wXIdx_ne_wYIdx hkl)
      rw [T.swap.coneRays_wXIdx l] at hmT
      let pt_rel := P.vertex τ + F.edgeStep τ mT
      have hrel_in : InP P pt_rel := InP.step P τ mT
      have hrel_sl : ∀ m : Fin 4, D P (F.coneRays τ m) pt_rel = if m = mT then 1 else 0 := fun m => by
        dsimp only [pt_rel]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hrel_T : D P T_ray pt_rel = 1 := by
        change F.coneRays τ mT = T.swap.primRay l at hmT
        dsimp only [T_ray]; rw [← hmT, hrel_sl]; simp
      have hrel_u : D P T.xRay pt_rel = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone l) (T.swap.wYIdx l k hkl) (T.swap.wTIdx l) (T.swap.wTIdx_ne_wYIdx hkl)
        rw [T.swap.coneRays_wTIdx l] at hm
        have hne : m ≠ mT := fun e => T.swap.wXIdx_ne_wTIdx l (F.coneRays_injective (T.swap.wCone l) (by
          rw [T.swap.coneRays_wXIdx l, T.swap.coneRays_wTIdx l, ← hm, e, hmT]))
        change F.coneRays τ m = T.swap.tRay at hm
        change D P T.swap.tRay _ = 0; rw [← hm, hrel_sl]; simp [hne]
      have hrel_w : D P (T.yRay j) pt_rel = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone l) (T.swap.wYIdx l k hkl) (T.swap.wYIdx l j hjl)
          (T.swap.wYIdx_ne_wYIdx hjl hkl hjk)
        rw [T.swap.coneRays_wYIdx l j hjl] at hm
        have hne : m ≠ mT := fun e => T.swap.wXIdx_ne_wYIdx hjl (F.coneRays_injective (T.swap.wCone l) (by
          rw [T.swap.coneRays_wXIdx l, T.swap.coneRays_wYIdx l j hjl, ← hm, e, hmT]))
        change F.coneRays τ m = T.swap.yRay j at hm
        change D P (T.swap.yRay j) pt_rel = 0; rw [← hm, hrel_sl]; simp [hne]
      have hrel_K : D P K_ray pt_rel = 0 := by
        have hne : oppIdx F (T.swap.wCone l) (T.swap.wYIdx l k hkl) ≠ mT := fun e =>
          oppRay_ne_coneRays F (T.swap.wCone l) (T.swap.wYIdx l k hkl) (T.swap.wXIdx l)
            (by rw [T.swap.coneRays_wXIdx l, ← hmT, ← e]; rfl)
        change D P (F.coneRays τ (oppIdx F (T.swap.wCone l) (T.swap.wYIdx l k hkl))) pt_rel = 0
        rw [hrel_sl]; simp [hne]
      have hrel_r : D P (T.yRay l) pt_rel = 1 := by have := hT_P_u0 pt_rel hrel_u hrel_w; omega
      have hrel_v : D P (T.yRay k) pt_rel = K_len P + q_K := by
        have := hK_w0 P pt_rel hrel_w; rw [hrel_K, hrel_u, hrel_T] at this; linarith
      have hrel_s : D P T.tRay pt_rel = K_len P + q_K := by
        have hm := T.mass_sum P pt_rel
        rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAP1, hrel_w, hrel_r, hrel_v] at hm; linarith
      have hW_nn := hrel_in (T.primRay j)
      have hW := T.D_primRay_eq P j pt_rel
      rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hBP1, hp_j, hβjk0, hrel_u, hrel_s, hrel_r] at hW
      omega
    -- On `Q`, test `r = 1, s = B_Q + d - u₀, w = 0` (`v = A_Q + B_Q + d - u₀ - 1 ≥ 3`) in `K_ray ≥ 0` ⇒ contradiction with `K_Q + h*u₀ = 1`!
    obtain ⟨ptQ, hptQM, hptQs, hptQu, hptQr, hptQv⟩ :=
      hstrip_r Q ((T.xLen Q j + T.β j l - u₀ : ℤ) : ℝ) (u₀ : ℝ) 1
        ((T.a Q + T.xLen Q j + T.β j l - u₀ - 1 : ℤ) : ℝ)
        zero_le_one le_rfl (by exact_mod_cast (by omega : 0 ≤ u₀))
        (by exact_mod_cast (by omega : 0 ≤ T.xLen Q j + T.β j l - u₀))
        (by push_cast; linarith)
        (by exact_mod_cast (by omega : 0 ≤ T.a Q + T.xLen Q j + T.β j l - u₀ - 1))
        (by rw [hc1]; push_cast; linarith)
    have hptQw : DR Q (T.yRay j) ptQ = 0 := by
      have hm := T.mass_sum_real Q ptQ
      rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hptQs, hptQr, hptQv] at hm; push_cast at hm; linarith
    have hKR_Q : DR Q K_ray ptQ = (K_len Q : ℝ) + (h_K : ℝ) * DR Q T.xRay ptQ +
        (q_K : ℝ) * DR Q T_ray ptQ - DR Q (T.yRay k) ptQ := by
      dsimp only [K_ray, K_len]
      rw [DR_oppRay_eq Q (T.swap.wCone l) (T.swap.wYIdx l k hkl) ptQ, T.swap.coneRays_wYIdx l k hkl]
      have herase : Finset.univ.erase (T.swap.wYIdx l k hkl) =
          {T.swap.wXIdx l, T.swap.wTIdx l, T.swap.wYIdx l j hjl} := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hne
          let π := equivOfFour (T.swap.wYIdx l k hkl) (T.swap.wXIdx l) (T.swap.wTIdx l) (T.swap.wYIdx l j hjl)
            (T.swap.wXIdx_ne_wYIdx hkl).symm (T.swap.wTIdx_ne_wYIdx hkl).symm
            (T.swap.wYIdx_ne_wYIdx hkl hjl hjk.symm) (T.swap.wXIdx_ne_wTIdx l)
            (T.swap.wXIdx_ne_wYIdx hjl) (T.swap.wTIdx_ne_wYIdx hjl)
          obtain ⟨idx, rfl⟩ := π.surjective m
          fin_cases idx
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact T.swap.wXIdx_ne_wYIdx hkl
          · exact T.swap.wTIdx_ne_wYIdx hkl
          · exact T.swap.wYIdx_ne_wYIdx hjl hkl hjk
      rw [herase, Finset.sum_insert (by simp [T.swap.wXIdx_ne_wTIdx l, T.swap.wXIdx_ne_wYIdx hjl]),
        Finset.sum_insert (by simp [T.swap.wTIdx_ne_wYIdx hjl]), Finset.sum_singleton,
        T.swap.coneRays_wXIdx l, T.swap.coneRays_wTIdx l, T.swap.coneRays_wYIdx l j hjl]
      change (Q.edgeLength (T.swap.wCone l) (T.swap.wYIdx l k hkl) : ℝ) - DR Q (T.yRay k) ptQ +
        ((q_K : ℝ) * DR Q T_ray ptQ + ((h_K : ℝ) * DR Q T.xRay ptQ +
          (-(E F K_ray (F.edgeStep (T.swap.wCone l) (T.swap.wYIdx l j hjl))) : ℝ) * DR Q (T.yRay j) ptQ)) = _
      rw [hptQw]; ring
    have hK_nn := mem_toSet_iff_DR.mp hptQM K_ray
    have hT_nn := mem_toSet_iff_DR.mp hptQM T_ray
    rw [hKR_Q, hptQu, hptQv] at hK_nn
    have hqK_r : (q_K : ℝ) ≤ 0 := by exact_mod_cast hqK_le0
    have hprod_le : (q_K : ℝ) * DR Q T_ray ptQ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hqK_r hT_nn
    have hMv_r : (K_len Q : ℝ) + (h_K : ℝ) * (u₀ : ℝ) = 1 := by exact_mod_cast hMv_eq1
    have hge2_r : (2 : ℝ) ≤ ((T.a Q + T.xLen Q j + T.β j l - u₀ - 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (2 : ℤ) ≤ T.a Q + T.xLen Q j + T.β j l - u₀ - 1)
    linarith
  exact ⟨hAQ2, hp_sl_nn, hβ1, hDP2⟩

/-- **Section 11.2 ("Translation on `P`"):**
    Given `A_P = B_P = c = 1`, `2 ≤ A_Q`, `0 ≤ T.swap.p l`, `T.swap.β l k = 1`, `2 ≤ T.tLen P l`,
    `singleZeroShiftP` (on `P`, cost `(3, 1, 1, 1)`) paired with `singleZero` (on `Q`) places a
    valid unimodular 4D box at `T.baseCone l`! -/
private lemma two_shared_shiftP_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc1 : T.c = 1)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hAP1 : T.a P = 1) (hBP1 : T.xLen P j = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0)
    (hAQ2 : 2 ≤ T.a Q) (hp_sl_nn : 0 ≤ T.swap.p l) (hβ1 : T.swap.β l k = 1) (hDP2 : 2 ≤ T.tLen P l) :
    HasBoxAt P Q z (T.baseCone l) := by
  have hc : 1 ≤ T.c := by omega
  have ha1 : T.a P = 1 ∨ T.a Q = 1 := Or.inl hAP1
  have hnot4P := T.two_shared_not_all_one hb0 hc hNP hjl hkl hjk hsh_j hβjk0
  have hd_pos : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j hord_l
  have hd2 : 2 ≤ T.β j l := by by_contra hlt; exact hnot4P ⟨hAP1, hBP1, hc1, by omega⟩
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j).1
  have hfourP := T.two_shared_fourpoly hb0 hc ha1 hjl hkl hjk hord_l hsh_j hβjk0 P
  have hp_j : T.p j = -1 := (T.shared_props (by omega) (by omega) hsh_j).2.2.1
  set T_ray := T.swap.primRay l
  set p_sl := T.swap.p l
  set β_v := T.swap.β l k
  have hT_w0 : ∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ), D M (T.yRay j) q = 0 →
      D M T_ray q = T.tLen M l + p_sl * D M T.xRay q + β_v * D M (T.yRay k) q - D M T.tRay q := by
    intro M q hqw
    have h := T.swap.D_primRay_eq M l q
    rw [fin3_sum_three hkl hjl hjk.symm, T.swap.β_self] at h
    change D M T_ray q = T.tLen M l - D M T.tRay q + p_sl * D M T.xRay q +
      (0 * D M (T.yRay l) q + β_v * D M (T.yRay k) q + T.swap.β l j * D M (T.yRay j) q) at h
    rw [hqw] at h; linarith
  have hT_w0R : ∀ (M : SmoothPolytopeD F) (pt : Fin 4 → ℝ), DR M (T.yRay j) pt = 0 →
      DR M T_ray pt = (T.tLen M l : ℝ) + (p_sl : ℝ) * DR M T.xRay pt +
        (β_v : ℝ) * DR M (T.yRay k) pt - DR M T.tRay pt := by
    intro M pt hptw
    have h := T.swap.DR_primRay_eq M l pt
    rw [fin3_sum_three hkl hjl hjk.symm, T.swap.β_self] at h
    change DR M T_ray pt = (T.tLen M l : ℝ) - DR M T.tRay pt + (p_sl : ℝ) * DR M T.xRay pt +
      ((0 : ℤ) * DR M (T.yRay l) pt + (β_v : ℝ) * DR M (T.yRay k) pt +
        (T.swap.β l j : ℝ) * DR M (T.yRay j) pt) at h
    rw [hptw] at h; push_cast at h; linarith
  let π := T.swap.chartPerm l k j hkl hjl hjk.symm
  have hQ_box : ∀ S : Finset (Fin 4),
      InP Q (chartPt Q (T.baseCone l) (fun m => singleZeroShiftP.qCorner S (π.symm m))) := by
    intro S
    exact T.two_shared_singleZero_on_side z hb0 hc ha1 hz hjl hkl hjk hord_l hsh_j hβjk0 Q hNQ
      (by intro h; omega) S
  have hP_box : ∀ S : Finset (Fin 4),
      InP P (chartPt P (T.baseCone l) (fun m => singleZeroShiftP.pCorner S (π.symm m))) := by
    intro S
    have hpc := singleZeroShiftP_pCorners S
    dsimp only at hpc
    change InP P (chartPt P (T.swap.baseCone l) (fun m => corner singleZeroShiftP.p_sh singleZeroShiftP.steps S (π.symm m)))
    generalize corner singleZeroShiftP.p_sh singleZeroShiftP.steps S = c at hpc ⊢
    obtain ⟨hs1, hs3, hu01, hv01, hw01, hvs_lo, hvs_hi⟩ := hpc
    apply T.swap.inP_baseCone_of_slice P l k j hkl hjl hjk.symm c
    set r : ℤ := 1 + c 0 - c 2 - c 3
    have hr_def : r = T.a P + T.c * c 0 - c 2 - c 3 := by rw [hAP1, hc1]; dsimp only [r]; ring
    rcases (show c 0 = 1 ∨ c 0 = 2 ∨ c 0 = 3 by omega) with hs | hs | hs
    · -- `s = 1`: `v = 0, w ∈ {0, 1}, r = 2 - w ≥ 1` → `hstrip`!
      have hv0 : c 2 = 0 := by omega
      have hr1 : 1 ≤ r := by dsimp only [r]; omega
      let Y : Fin 3 → ℝ := fun idx =>
        if idx = l then (r : ℝ) else if idx = k then 0 else (c 3 : ℝ)
      have hY0 : ∀ idx, 0 ≤ Y idx := fun idx => by
        dsimp only [Y]; split_ifs
        · exact_mod_cast (by omega : (0 : ℤ) ≤ r)
        · exact le_rfl
        · exact_mod_cast (by omega : (0 : ℤ) ≤ c 3)
      have hYsum : ∑ idx : Fin 3, Y idx = (T.a P : ℝ) + (T.c : ℝ) * 1 := by
        rw [fin3_sum_three hkl hjl hjk.symm, hAP1, hc1]; simp [Y, hkl, hjl, hjk, r, hs, hv0]; ring
      have hu_le : (c 1 : ℝ) ≤ (T.xLen P j : ℝ) + (T.p j : ℝ) * 1 + ∑ idx : Fin 3, (T.β j idx : ℝ) * Y idx := by
        rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hβjk0, hp_j, hBP1]
        simp [Y, hjk]
        have hc1_le : c 1 ≤ 1 := by omega
        have h1 : c 1 ≤ T.β j l * r := by nlinarith
        have h1r : (c 1 : ℝ) ≤ ((T.β j l * r : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h1r ⊢; linarith
      obtain ⟨pt, hptP, hpx, hpt, hpy⟩ := hstrip P 1 (c 1 : ℝ) Y zero_le_one le_rfl hY0 hYsum
        (by exact_mod_cast (by omega : 0 ≤ c 1)) hu_le
      exact ⟨pt, hptP, by change DR P T.tRay pt = (c 0 : ℝ); rw [hs, hpt]; norm_num, hpx,
        by change DR P (T.yRay k) pt = _; rw [hpy k, hv0]; simp [Y, hkl],
        by change DR P (T.yRay j) pt = _; rw [hpy j]; simp [Y, hjl, hjk]⟩
    · -- `s = 2`: `r = 3 - v - w ∈ {1, 2, 3}`!
      by_cases hr_le2 : r ≤ 2
      · -- `r ∈ {1, 2}`: `hfourP` on `[1, 2]^2`!
        have hr1 : 1 ≤ r := by dsimp only [r]; omega
        obtain ⟨pt, hptP, hpts, hptu, hptr, hptv⟩ := hfourP 2 (r : ℝ) (c 1 : ℝ) (c 2 : ℝ)
          (Or.inl ⟨by norm_num, le_rfl, by exact_mod_cast hr1, by exact_mod_cast hr_le2⟩)
          (by exact_mod_cast (by omega : 0 ≤ c 1))
          (by have hc1_le : c 1 ≤ 1 := by omega
              have h1 : c 1 ≤ 1 + T.β j l * r - 2 := by nlinarith
              have h1r : (c 1 : ℝ) ≤ ((1 + T.β j l * r - 2 : ℤ) : ℝ) := by exact_mod_cast h1
              rw [hBP1]; push_cast at h1r ⊢; linarith)
          (by exact_mod_cast (by omega : 0 ≤ c 2))
          (by have h1 : c 2 ≤ 1 + 2 - r := by dsimp only [r]; omega
              have h1r : (c 2 : ℝ) ≤ ((1 + 2 - r : ℤ) : ℝ) := by exact_mod_cast h1
              rw [hAP1, hc1]; push_cast at h1r ⊢; linarith)
        have hptw : DR P (T.yRay j) pt = (c 3 : ℝ) := by
          have hm := T.mass_sum_real P pt
          rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAP1, hpts, hptr, hptv] at hm
          have hr_r : (r : ℝ) = 1 + 2 - (c 2 : ℝ) - (c 3 : ℝ) := by dsimp only [r]; rw [hs]; push_cast; ring
          push_cast at hm; linarith
        exact ⟨pt, hptP, by change DR P T.tRay pt = (c 0 : ℝ); rw [hs, hpts]; norm_num, hptu, hptv, hptw⟩
      · -- `r = 3`: `v = 0, w = 0` → pure `l` at `(s = 2, u ∈ {0, 1})` (`D_P ≥ 2, p_sl ≥ 0`)!
        have hv0 : c 2 = 0 := by dsimp only [r] at hr_le2; omega
        have hw0 : c 3 = 0 := by dsimp only [r] at hr_le2; omega
        have hP_ord : InP P (T.swap.purePt P l 1 1) := by rw [T.purePt_swap]; exact hord_l.1
        have hmem : T.swap.purePtR P l 2 (c 1 : ℝ) ∈ P.toSet := by
          rcases hu01 with hu0' | hu1'
          · rw [hu0']; simpa using T.swap.purePtR_mem_xAxis P l (by norm_num)
              (by exact_mod_cast (by change 2 ≤ T.tLen P l; omega : (2 : ℤ) ≤ T.swap.xLen P l))
          · rw [hu1']; simpa using T.swap.pure_interval_t1 P hP_ord (by norm_num)
              (by exact_mod_cast (by change 2 ≤ T.tLen P l + p_sl; omega : (2 : ℤ) ≤ T.swap.xLen P l + T.swap.p l))
        exact ⟨T.swap.purePtR P l 2 (c 1 : ℝ), hmem, by rw [hs, T.swap.DR_xRay_purePtR]; norm_num,
          T.swap.DR_tRay_purePtR P l 2 (c 1 : ℝ),
          by rw [hv0, T.swap.DR_yRay_purePtR_ne P hkl]; norm_num,
          by rw [hw0, T.swap.DR_yRay_purePtR_ne P hjl]; norm_num⟩
    · -- `s = 3`: `v = 1, w ∈ {0, 1}`!
      have hv1 : c 2 = 1 := by omega
      rcases hw01 with hw0 | hw1
      · -- `w = 0, v = 1, s = 3`: interpolate between a point with `v ≤ 1` and `(s = 3, u, v = 2, w = 0) ∈ P`!
        obtain ⟨pt_hi, hhiP, hhis, hhiu, hhir, hhiv⟩ := hfourP 3 2 (c 1 : ℝ) 2
          (Or.inr (Or.inr ⟨rfl, by norm_num, by rw [hBP1]; exact_mod_cast (by nlinarith : (3 : ℤ) ≤ 1 + 2 * T.β j l - 1)⟩))
          (by exact_mod_cast (by omega : 0 ≤ c 1))
          (by have hc1_le : c 1 ≤ 1 := by omega
              have h1 : c 1 ≤ 1 + T.β j l * 2 - 3 := by nlinarith
              have h1r : (c 1 : ℝ) ≤ ((1 + T.β j l * 2 - 3 : ℤ) : ℝ) := by exact_mod_cast h1
              rw [hBP1]; push_cast at h1r ⊢; linarith)
          (by norm_num) (by rw [hAP1, hc1]; norm_num)
        have hhiw : DR P (T.yRay j) pt_hi = 0 := by
          have hm := T.mass_sum_real P pt_hi
          rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAP1, hhis, hhir, hhiv] at hm; push_cast at hm; linarith
        -- Produce `pt_lo ∈ P.toSet` with `s = 3, u = c 1, w = 0, v ≤ 1`!
        have hlo_ex : ∃ pt_lo ∈ P.toSet, DR P T.tRay pt_lo = 3 ∧ DR P T.xRay pt_lo = (c 1 : ℝ) ∧
            DR P (T.yRay j) pt_lo = 0 ∧ DR P (T.yRay k) pt_lo ≤ 1 := by
          by_cases hEP3 : 3 ≤ T.tLen P l + p_sl * c 1
          · -- Pure `l` reaches `(s = 3, u = c 1)`!
            have hP_ord : InP P (T.swap.purePt P l 1 1) := by rw [T.purePt_swap]; exact hord_l.1
            have hmem : T.swap.purePtR P l 3 (c 1 : ℝ) ∈ P.toSet := by
              rcases hu01 with hu0' | hu1'
              · rw [hu0']; rw [hu0'] at hEP3
                simpa using T.swap.purePtR_mem_xAxis P l (by norm_num)
                  (by exact_mod_cast (by change 3 ≤ T.tLen P l; omega : (3 : ℤ) ≤ T.swap.xLen P l))
              · rw [hu1']; rw [hu1'] at hEP3
                simpa using T.swap.pure_interval_t1 P hP_ord (by norm_num)
                  (by exact_mod_cast (by change 3 ≤ T.tLen P l + p_sl; omega : (3 : ℤ) ≤ T.swap.xLen P l + T.swap.p l))
            exact ⟨T.swap.purePtR P l 3 (c 1 : ℝ), hmem, T.swap.DR_xRay_purePtR P l 3 _,
              T.swap.DR_tRay_purePtR P l 3 _, T.swap.DR_yRay_purePtR_ne P hjl 3 _,
              by change DR P (T.swap.yRay k) _ ≤ 1; rw [T.swap.DR_yRay_purePtR_ne P hkl]; norm_num⟩
          · -- `D_P + p_sl * u = 2` (so `D_P = 2`, and if `u = 1` then `p_sl = 0`): release `v` on `T = 0`!
            have hEP2 : T.tLen P l + p_sl * c 1 = 2 := by rcases hu01 with h | h <;> (rw [h] at hEP3 ⊢; omega)
            rcases hu01 with hu0' | hu1'
            · -- `u = 0, D_P = 2`: first step releasing `v` at `T.swap.wCone l` hits `(s = 3, u = 0, v = 1, w = 0)`!
              have hDP_eq2 : T.tLen P l = 2 := by rw [hu0'] at hEP2; omega
              let q := P.vertex (T.swap.wCone l) + F.edgeStep (T.swap.wCone l) (T.swap.wYIdx l k hkl)
              have hqP : InP P q := InP.step P (T.swap.wCone l) (T.swap.wYIdx l k hkl)
              have hsl : ∀ m : Fin 4, D P (F.coneRays (T.swap.wCone l) m) q = if m = T.swap.wYIdx l k hkl then 1 else 0 := fun m => by
                dsimp only [q]; rw [D_add, D_tight]; dsimp only [E]
                rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
              have hqu : D P T.xRay q = 0 := by
                change D P T.swap.tRay q = 0; rw [← T.swap.coneRays_wTIdx l, hsl]; simp [T.swap.wTIdx_ne_wYIdx hkl]
              have hqT : D P T_ray q = 0 := by
                dsimp only [T_ray]; rw [← T.swap.coneRays_wXIdx l, hsl]; simp [T.swap.wXIdx_ne_wYIdx hkl]
              have hqv : D P (T.yRay k) q = 1 := by
                change D P (T.swap.yRay k) q = 1; rw [← T.swap.coneRays_wYIdx l k hkl, hsl]; simp
              have hqw : D P (T.yRay j) q = 0 := by
                change D P (T.swap.yRay j) q = 0
                rw [← T.swap.coneRays_wYIdx l j hjl, hsl]; simp [T.swap.wYIdx_ne_wYIdx hjl hkl hjk]
              have hqs : D P T.tRay q = 3 := by
                have := hT_w0 P q hqw; rw [hqT, hDP_eq2, hqu, hβ1, hqv] at this; linarith
              exact ⟨toReal q, inP_iff.mp hqP, by rw [DR_toReal, hqs]; norm_num,
                by rw [DR_toReal, hqu, hu0'], by rw [DR_toReal, hqw]; norm_num,
                by rw [DR_toReal, hqv]; norm_num⟩
            · -- `u = 1, D_P = 2, p_sl = 0`: turning bound on pure `D_l(P)` at `s = 2` gives `u ≥ 3d - 2 ≥ 4`, precluding collapse!
              have hDP_eq2 : T.tLen P l = 2 := by rw [hu1'] at hEP2; omega
              have hp_eq0 : p_sl = 0 := by rw [hu1'] at hEP2; omega
              have hnc_P : ¬ T.swap.CollapsesAt P l k hkl := by
                intro hcol
                have hlt1 : P.edgeLength (T.swap.wCone l) (T.swap.wTIdx l) = 1 :=
                  ((T.swap.collapsesAt_iff_fan P hkl).mp hcol).1
                have hP_ord : InP P (T.swap.purePt P l 1 1) := by rw [T.purePt_swap]; exact hord_l.1
                have h12 : twoFacePtR P (T.baseCone l) (T.xIdx l) (T.tIdx l) 1 2 ∈ P.toSet := by
                  change T.purePtR P l 1 2 ∈ P.toSet
                  rw [← T.purePtR_swap P l]
                  exact T.swap.pure_interval_t1 P hP_ord (by norm_num)
                    (by exact_mod_cast (by change 2 ≤ T.tLen P l + p_sl; omega : (2 : ℤ) ≤ T.swap.xLen P l + T.swap.p l))
                obtain ⟨u_hi, hu_ge, hu_mem⟩ := smooth_twoface_turn_at_two P (T.baseCone l) (T.xIdx_ne_tIdx l) h12
                obtain ⟨_, hxShift, hpShift, _⟩ := T.zero_incline_far_facet hb0 ha1 j
                have hxl : P.edgeLength (T.baseCone l) (T.xIdx l) = 1 + T.β j l := by
                  change T.xLen P l = 1 + T.β j l; rw [hxShift P l, hBP1, hAP1]; ring
                have hsl_l : -E F (oppRay F (T.baseCone l) (T.xIdx l)) (F.edgeStep (T.baseCone l) (T.tIdx l)) = T.β j l - 1 := by
                  change T.p l = T.β j l - 1; rw [hpShift l, hp_j, hc1]; ring
                rw [hxl, hsl_l] at hu_ge
                have hu_ge4 : (4 : ℝ) ≤ u_hi := by
                  have h4 : (4 : ℤ) ≤ 1 + T.β j l + 2 * (T.β j l - 1) - 1 := by omega
                  exact le_trans (by exact_mod_cast h4) hu_ge
                set pt_t := twoFacePtR P (T.baseCone l) (T.xIdx l) (T.tIdx l) u_hi 2
                have hpt_u : DR P T.xRay pt_t = u_hi := T.DR_xRay_purePtR P l u_hi 2
                have hpt_s : DR P T.tRay pt_t = 2 := T.DR_tRay_purePtR P l u_hi 2
                have hpt_v : DR P (T.yRay k) pt_t = 0 := T.DR_yRay_purePtR_ne P hkl u_hi 2
                have hpt_w : DR P (T.yRay j) pt_t = 0 := T.DR_yRay_purePtR_ne P hjl u_hi 2
                have hpt_T : DR P T_ray pt_t = 0 := by rw [hT_w0R P pt_t hpt_w, hDP_eq2, hp_eq0, hpt_u, hpt_s, hpt_v]; norm_num
                have hnn := mem_toSet_iff_DR.mp hu_mem (T.swap.secRay l)
                rw [T.swap.DR_secRay_eq P l pt_t, hlt1, fin3_sum_three hkl hjl hjk.symm, T.swap.cSec0_self] at hnn
                change 0 ≤ (1 : ℤ) - DR P T.xRay pt_t + (T.swap.qSec l : ℝ) * DR P T_ray pt_t +
                  ((0 : ℤ) * DR P (T.yRay l) pt_t + (T.swap.cSec0 l k : ℝ) * DR P (T.yRay k) pt_t +
                    (T.swap.cSec0 l j : ℝ) * DR P (T.yRay j) pt_t) at hnn
                rw [hpt_u, hpt_T, hpt_v, hpt_w] at hnn; push_cast at hnn; linarith
              -- Noncollapsed `T.swap.wYLift P l k`: interpolate with `T.swap.wLift P l` to reach `(s = 3, u = 1, v = 1, w = 0)`!
              obtain ⟨hpin, hu1, hT0, hoth, _⟩ := T.swap.wYLift_slacks P hkl
              have hM_pos : 1 ≤ D P (T.yRay k) (T.swap.wYLift P l k hkl) := by
                have hnn := hpin (T.yRay k)
                have hne : D P (T.yRay k) (T.swap.wYLift P l k hkl) ≠ 0 := mt (T.swap.collapsesAt_iff_y_zero P hkl).mpr hnc_P
                omega
              set Mv := D P (T.yRay k) (T.swap.wYLift P l k hkl)
              have hw0' : D P (T.yRay j) (T.swap.wYLift P l k hkl) = 0 := hoth j hjl hjk
              have hs_yl : D P T.tRay (T.swap.wYLift P l k hkl) = 2 + Mv := by
                have := hT_w0 P (T.swap.wYLift P l k hkl) hw0'
                change D P T.xRay _ = 1 at hu1; rw [hT0, hDP_eq2, hp_eq0, hu1, hβ1] at this; linarith
              have hMr : (1 : ℝ) ≤ (Mv : ℝ) := by exact_mod_cast hM_pos
              let lam : ℝ := 1 / (Mv : ℝ)
              have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (by linarith)
              have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr hMr
              obtain ⟨hwl_eq, hwl_in⟩ := T.swap.wLift_eq_purePt P l
              let pt := (1 - lam) • toReal (T.swap.wLift P l) + lam • toReal (T.swap.wYLift P l k hkl)
              refine ⟨pt, P.convex_toSet (inP_iff.mp hwl_in) (inP_iff.mp hpin) (by linarith) hlam0 (by ring), ?_, ?_, ?_, ?_⟩
              · dsimp only [pt]; rw [DR_convex_comb P _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
                  T.D_tRay_purePt, hs_yl]
                change (1 - lam) * ((T.tLen P l + p_sl : ℤ) : ℝ) + lam * ((2 + Mv : ℤ) : ℝ) = 3
                rw [hDP_eq2, hp_eq0]; dsimp only [lam]; push_cast; field_simp [show (Mv : ℝ) ≠ 0 by linarith]; ring
              · dsimp only [pt]; rw [DR_convex_comb P _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
                  T.D_xRay_purePt, hu1']
                change (1 - lam) * (1 : ℝ) + lam * (D P T.swap.tRay _ : ℝ) = 1; rw [hu1]; push_cast; ring
              · dsimp only [pt]; rw [DR_convex_comb P _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
                  T.D_yRay_purePt_ne P hjl, hw0']; norm_num
              · dsimp only [pt]; rw [DR_convex_comb P _ (by ring), DR_toReal, DR_toReal, hwl_eq, T.purePt_swap,
                  T.D_yRay_purePt_ne P hkl]
                change (1 - lam) * ((0 : ℤ) : ℝ) + lam * (Mv : ℝ) ≤ 1
                rw [Int.cast_zero]; dsimp only [lam]; field_simp [show (Mv : ℝ) ≠ 0 by linarith]; linarith
        obtain ⟨pt_lo, hloP, hlos, hlou, hlow, hlov_le⟩ := hlo_ex
        -- Interpolate `pt_lo` (`v ≤ 1`) and `pt_hi` (`v = 2`) at `v = 1`!
        set v0 := DR P (T.yRay k) pt_lo
        have hden_pos : 0 < 2 - v0 := by linarith
        let lam : ℝ := (1 - v0) / (2 - v0)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
        have hlam1 : 0 ≤ 1 - lam := by have : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith); linarith
        refine ⟨(1 - lam) • pt_lo + lam • pt_hi, P.convex_toSet hloP hhiP hlam1 hlam0 (by ring), ?_, ?_, ?_, ?_⟩
        · change DR P T.tRay _ = (c 0 : ℝ); rw [DR_convex_comb P _ (by ring), hlos, hhis, hs]; norm_num; ring
        · change DR P T.xRay _ = (c 1 : ℝ); rw [DR_convex_comb P _ (by ring), hlou, hhiu]; ring
        · change DR P (T.yRay k) _ = (c 2 : ℝ); rw [DR_convex_comb P _ (by ring), hhiv, hv1]
          change (1 - lam) * v0 + lam * 2 = ((1 : ℤ) : ℝ)
          have hne : 2 - v0 ≠ 0 := ne_of_gt hden_pos
          dsimp only [lam]; push_cast; field_simp [hne]; ring
        · change DR P (T.yRay j) _ = (c 3 : ℝ); rw [DR_convex_comb P _ (by ring), hlow, hhiw, hw0]; norm_num
      · -- `w = 1, v = 1, s = 3` (`r = 2`): directly from `hfourP` at `(s = 3, r = 2)`!
        obtain ⟨pt, hptP, hpts, hptu, hptr, hptv⟩ := hfourP 3 2 (c 1 : ℝ) 1
          (Or.inr (Or.inr ⟨rfl, by norm_num, by rw [hBP1]; exact_mod_cast (by nlinarith : (3 : ℤ) ≤ 1 + 2 * T.β j l - 1)⟩))
          (by exact_mod_cast (by omega : 0 ≤ c 1))
          (by have hc1_le : c 1 ≤ 1 := by omega
              have h1 : c 1 ≤ 1 + T.β j l * 2 - 3 := by nlinarith
              have h1r : (c 1 : ℝ) ≤ ((1 + T.β j l * 2 - 3 : ℤ) : ℝ) := by exact_mod_cast h1
              rw [hBP1]; push_cast at h1r ⊢; linarith)
          zero_le_one (by rw [hAP1, hc1]; norm_num)
        have hptw : DR P (T.yRay j) pt = 1 := by
          have hm := T.mass_sum_real P pt
          rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAP1, hpts, hptr, hptv] at hm; push_cast at hm; linarith
        exact ⟨pt, hptP, by change DR P T.tRay pt = (c 0 : ℝ); rw [hs, hpts]; norm_num, hptu,
          by change DR P (T.yRay k) pt = _; rw [hv1, hptv]; norm_num,
          by change DR P (T.yRay j) pt = _; rw [hw1, hptw]; norm_num⟩
  refine ⟨singleZeroShiftP, π, hP_box, hQ_box, fun m => ?_⟩
  fin_cases m
  · change 3 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z
    rw [T.coneRays_tIdx]; exact hHt3
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z
    rw [T.coneRays_xIdx]; exact hpos T.xRay
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l k hkl)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay k)
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l j hjl)) z
    rw [T.coneRays_yIdx]; exact hpos (T.yRay j)

/-- **Section 11.2 Main Theorem (`zero_two_shared_box`):**
    When `b = 0`, `c ≥ 1`, `a_P = 1 ∨ a_Q = 1`, `l` is ordinary, `j` is shared, and `β j k = 0`
    (so both `j, k` are shared), `T.baseCone l` ALWAYS admits a valid unimodular 4D box
    (via `singleZero`, `twoSharedBoth`, or `singleZeroShiftP`)! -/
theorem zero_two_shared_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    {l j k : Fin 3} (hjl : j ≠ l) (hkl : k ≠ l) (hjk : j ≠ k)
    (hord_l : T.IsOrdinary P Q l) (hsh_j : T.IsShared P Q j) (hβjk0 : T.β j k = 0) :
    HasBoxAt P Q z (T.baseCone l) := by
  -- Helper handling `A_P = B_P = c = 1` (then applied symmetrically to `(P, Q)` or `(Q, P)`).
  have hcase111 : ∀ (P' Q' : SmoothPolytopeD F),
      (P' = P ∧ Q' = Q) ∨ (P' = Q ∧ Q' = P) →
      T.a P' = 1 → T.xLen P' j = 1 → T.c = 1 →
      HasBoxAt P' Q' z (T.baseCone l) := by
    intro P' Q' hPQ' hAP1 hBP1 hc1
    have hz' : InP (P'.add Q') z := by
      rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hz; exact fun r => by rw [D_add_comm_tri]; exact hz r
    have hpos' : ∀ r : F.RayIdx, 1 ≤ D (P'.add Q') r z := by
      rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hpos; exact fun r => by rw [D_add_comm_tri]; exact hpos r
    have hHt3' : 3 ≤ D (P'.add Q') T.tRay z := by
      rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hHt3; rw [D_add_comm_tri]; exact hHt3
    have hNP' : ¬ SumTwoNarrow P' := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hNP; exact hNQ
    have hNQ' : ¬ SumTwoNarrow Q' := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hNQ; exact hNP
    have hord_l' : T.IsOrdinary P' Q' l := by
      rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hord_l; exact T.isOrdinary_symm hord_l
    have hsh_j' : T.IsShared P' Q' j := by
      rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hsh_j; exact T.isShared_symm hsh_j
    have ha1' : T.a P' = 1 ∨ T.a Q' = 1 := Or.inl hAP1
    -- Check if both extremes `w = 0` and `v = 0` succeed at `s = 3, u ∈ {0, 1}` on `Q'`.
    by_cases hQ_w0 : ∀ u : ℤ, (u = 0 ∨ u = 1) →
        ∃ pt ∈ Q'.toSet, DR Q' T.tRay pt = 3 ∧ DR Q' T.xRay pt = (u : ℝ) ∧
          DR Q' (T.yRay k) pt = 2 ∧ DR Q' (T.yRay j) pt = 0
    · by_cases hQ_v0 : ∀ u : ℤ, (u = 0 ∨ u = 1) →
          ∃ pt ∈ Q'.toSet, DR Q' T.tRay pt = 3 ∧ DR Q' T.xRay pt = (u : ℝ) ∧
            DR Q' (T.yRay j) pt = 2 ∧ DR Q' (T.yRay k) pt = 0
      · -- Both extremes succeed on `Q'`: place `twoSharedBoth` on BOTH `P'` and `Q'`!
        have hstrip := (T.zero_first_strip P' Q' z hb0 (by omega) ha1' hz' j).1
        have hfourP := T.two_shared_fourpoly hb0 hc ha1' hjl hkl hjk hord_l' hsh_j' hβjk0 P'
        have hfourQ := T.two_shared_fourpoly hb0 hc ha1' hjl hkl hjk hord_l' hsh_j' hβjk0 Q'
        have hnot4P := T.two_shared_not_all_one hb0 hc hNP' hjl hkl hjk hsh_j' hβjk0
        have hd_pos : 1 ≤ T.β j l := T.shared_coeff_ordinary_pos (by omega) (by omega) hsh_j' hord_l'
        have hd2 : 2 ≤ T.β j l := by by_contra hlt; exact hnot4P ⟨hAP1, hBP1, hc1, by omega⟩
        have hp_j : T.p j = -1 := (T.shared_props (by omega) (by omega) hsh_j').2.2.1
        let π := T.swap.chartPerm l k j hkl hjl hjk.symm
        have hbox_M : ∀ (M : SmoothPolytopeD F), (M = P' ∨ M = Q') → ∀ S : Finset (Fin 4),
            InP M (chartPt M (T.baseCone l) (fun m => twoSharedBoth.pCorner S (π.symm m))) := by
          intro M hM S
          have htc := twoSharedBoth_corners S
          dsimp only at htc
          change InP M (chartPt M (T.swap.baseCone l) (fun m => corner twoSharedBoth.p_sh twoSharedBoth.steps S (π.symm m)))
          generalize corner twoSharedBoth.p_sh twoSharedBoth.steps S = c at htc ⊢
          obtain ⟨hs0, hs3, hu01, hv01, hw01, hvw_lo, hvw_hi⟩ := htc
          apply T.swap.inP_baseCone_of_slice M l k j hkl hjl hjk.symm c
          have hAM_pos := T.a_pos M
          have hBM_pos := T.xLen_pos M j
          set r : ℤ := T.a M + c 0 - c 2 - c 3
          rcases (show c 0 ≤ 1 ∨ c 0 = 2 ∨ c 0 = 3 by omega) with hs_le1 | hs2 | hs3'
          · -- `s ∈ {0, 1}`: `r ≥ A_M ≥ 1` (since `s = 0 → v = w = 0`, `s = 1 → v + w ≤ 1`), so `stripineq` holds!
            have hr_ge1 : 1 ≤ r := by dsimp only [r]; omega
            let Y : Fin 3 → ℝ := fun idx =>
              if idx = l then (r : ℝ) else if idx = k then (c 2 : ℝ) else (c 3 : ℝ)
            have hY0 : ∀ idx, 0 ≤ Y idx := fun idx => by
              dsimp only [Y]; split_ifs <;> exact_mod_cast (by omega : (0 : ℤ) ≤ _)
            have hYsum : ∑ idx : Fin 3, Y idx = (T.a M : ℝ) + (T.c : ℝ) * (c 0 : ℝ) := by
              rw [fin3_sum_three hkl hjl hjk.symm, hc1]; simp [Y, hkl, hjl, hjk, r]; ring
            have hu_le : (c 1 : ℝ) ≤ (T.xLen M j : ℝ) + (T.p j : ℝ) * (c 0 : ℝ) +
                ∑ idx : Fin 3, (T.β j idx : ℝ) * Y idx := by
              rw [fin3_sum_three hjl.symm hjk.symm hkl.symm, T.β_self, hβjk0, hp_j]
              simp [Y, hjk]
              have hc1_le : c 1 ≤ 1 := by omega
              have h1 : c 1 ≤ T.xLen M j - c 0 + T.β j l * r := by nlinarith
              have h1r : (c 1 : ℝ) ≤ ((T.xLen M j - c 0 + T.β j l * r : ℤ) : ℝ) := by exact_mod_cast h1
              push_cast at h1r; linarith
            obtain ⟨pt, hptM, hpx, hpt, hpy⟩ := hstrip M (c 0 : ℝ) (c 1 : ℝ) Y
              (by exact_mod_cast hs0) (by exact_mod_cast hs_le1) hY0 hYsum
              (by exact_mod_cast (by omega : 0 ≤ c 1)) hu_le
            exact ⟨pt, hptM, hpt, hpx,
              by change DR M (T.yRay k) pt = _; rw [hpy k]; simp [Y, hkl],
              by change DR M (T.yRay j) pt = _; rw [hpy j]; simp [Y, hjl, hjk]⟩
          · -- `s = 2`: `1 ≤ v + w ≤ 2`, so `1 ≤ r ≤ A_M + 1 = A_M + 2c - 1`!
            have hr1 : 1 ≤ r := by dsimp only [r]; omega
            have hrhi : r ≤ T.a M + 2 * T.c - 1 := by dsimp only [r]; rw [hc1]; omega
            have hcase : (1 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 2 ∧ 1 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2) ∨
                ((2 : ℝ) = 2 ∧ 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ ((T.a M + 2 * T.c - 1 : ℤ) : ℝ)) ∨
                ((r : ℝ) = 2 ∧ 2 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ ((T.xLen M j + 2 * T.β j l - 1 : ℤ) : ℝ)) := by
              by_cases hr2 : r ≤ 2
              · exact Or.inl ⟨by norm_num, le_rfl, by exact_mod_cast hr1, by exact_mod_cast hr2⟩
              · exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast (by omega : 2 ≤ r), by exact_mod_cast hrhi⟩)
            have hfourM := T.two_shared_fourpoly hb0 hc ha1' hjl hkl hjk hord_l' hsh_j' hβjk0 M
            obtain ⟨pt, hptM, hpts, hptu, hptr, hptv⟩ := hfourM 2 (r : ℝ) (c 1 : ℝ) (c 2 : ℝ) hcase
              (by exact_mod_cast (by omega : 0 ≤ c 1))
              (by have hc1_le : c 1 ≤ 1 := by omega
                  have h1 : c 1 ≤ T.xLen M j + T.β j l * r - 2 := by nlinarith
                  have h1r : (c 1 : ℝ) ≤ ((T.xLen M j + T.β j l * r - 2 : ℤ) : ℝ) := by exact_mod_cast h1
                  push_cast at h1r ⊢; linarith)
              (by exact_mod_cast (by omega : 0 ≤ c 2))
              (by have h1 : c 2 ≤ T.a M + 2 - r := by dsimp only [r]; omega
                  have h1r : (c 2 : ℝ) ≤ ((T.a M + 2 - r : ℤ) : ℝ) := by exact_mod_cast h1
                  rw [hc1]; push_cast at h1r ⊢; linarith)
            have hptw : DR M (T.yRay j) pt = (c 3 : ℝ) := by
              have hm := T.mass_sum_real M pt
              rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hpts, hptr, hptv] at hm
              have hr_r : (r : ℝ) = (T.a M : ℝ) + 2 - (c 2 : ℝ) - (c 3 : ℝ) := by dsimp only [r]; rw [hs2]; push_cast; ring
              push_cast at hm; linarith
            exact ⟨pt, hptM, by change DR M T.tRay pt = (c 0 : ℝ); rw [hs2, hpts]; norm_num, hptu, hptv, hptw⟩
          · -- `s = 3`: `v = 1, w = 1`! On `P'` use `hfourP` at `(3, 2)`; on `Q'` average `hQ_w0` and `hQ_v0`!
            have hv1 : c 2 = 1 := by omega
            have hw1 : c 3 = 1 := by omega
            rcases hM with rfl | rfl
            · obtain ⟨pt, hptP, hpts, hptu, hptr, hptv⟩ := hfourP 3 2 (c 1 : ℝ) 1
                (Or.inr (Or.inr ⟨rfl, by norm_num, by rw [hBP1]; exact_mod_cast (by nlinarith : (3 : ℤ) ≤ 1 + 2 * T.β j l - 1)⟩))
                (by exact_mod_cast (by omega : 0 ≤ c 1))
                (by have hc1_le : c 1 ≤ 1 := by omega
                    have h1 : c 1 ≤ 1 + T.β j l * 2 - 3 := by nlinarith
                    have h1r : (c 1 : ℝ) ≤ ((1 + T.β j l * 2 - 3 : ℤ) : ℝ) := by exact_mod_cast h1
                    rw [hBP1]; push_cast at h1r ⊢; linarith)
                zero_le_one (by rw [hAP1, hc1]; norm_num)
              have hptw : DR M (T.yRay j) pt = 1 := by
                have hm := T.mass_sum_real M pt
                rw [fin3_sum_three hjk.symm hjl.symm hkl, hb0, hc1, hAP1, hpts, hptr, hptv] at hm; push_cast at hm; linarith
              exact ⟨pt, hptP, by change DR M T.tRay pt = (c 0 : ℝ); rw [hs3', hpts]; norm_num, hptu,
                by change DR M (T.yRay k) pt = _; rw [hv1, hptv]; norm_num,
                by change DR M (T.yRay j) pt = _; rw [hw1, hptw]; norm_num⟩
            · obtain ⟨p1, hp1Q, hp1s, hp1u, hp1v, hp1w⟩ := hQ_w0 (c 1) hu01
              obtain ⟨p2, hp2Q, hp2s, hp2u, hp2w, hp2v⟩ := hQ_v0 (c 1) hu01
              refine ⟨((1 : ℝ) / 2) • p1 + ((1 : ℝ) / 2) • p2,
                M.convex_toSet hp1Q hp2Q (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩
              · change DR M T.tRay _ = (c 0 : ℝ); rw [DR_convex_comb M _ (by norm_num), hp1s, hp2s, hs3']; norm_num
              · change DR M T.xRay _ = (c 1 : ℝ); rw [DR_convex_comb M _ (by norm_num), hp1u, hp2u]; ring
              · change DR M (T.yRay k) _ = _; rw [DR_convex_comb M _ (by norm_num), hp1v, hp2v, hv1]; norm_num
              · change DR M (T.yRay j) _ = _; rw [DR_convex_comb M _ (by norm_num), hp1w, hp2w, hw1]; norm_num
        refine ⟨twoSharedBoth, π, hbox_M P' (Or.inl rfl), hbox_M Q' (Or.inr rfl), fun m => ?_⟩
        fin_cases m
        · change 3 ≤ D (P'.add Q') (F.coneRays (T.baseCone l) (T.tIdx l)) z
          rw [T.coneRays_tIdx]; exact hHt3'
        · change 1 ≤ D (P'.add Q') (F.coneRays (T.baseCone l) (T.xIdx l)) z
          rw [T.coneRays_xIdx]; exact hpos' T.xRay
        · change 1 ≤ D (P'.add Q') (F.coneRays (T.baseCone l) (T.yIdx l k hkl)) z
          rw [T.coneRays_yIdx]; exact hpos' (T.yRay k)
        · change 1 ≤ D (P'.add Q') (F.coneRays (T.baseCone l) (T.yIdx l j hjl)) z
          rw [T.coneRays_yIdx]; exact hpos' (T.yRay j)
      · -- `v = 0` (`y_k = 0`) fails on `Q'`: swap the symmetric roles of `j` and `k`!
        obtain ⟨u₀, hu₀, hfail⟩ : ∃ u₀ : ℤ, (u₀ = 0 ∨ u₀ = 1) ∧
            ¬ ∃ pt ∈ Q'.toSet, DR Q' T.tRay pt = 3 ∧ DR Q' T.xRay pt = (u₀ : ℝ) ∧
              DR Q' (T.yRay j) pt = 2 ∧ DR Q' (T.yRay k) pt = 0 := by
          by_contra hall; apply hQ_v0; intro u hu
          by_contra hno; exact hall ⟨u, hu, hno⟩
        obtain ⟨hsh_k', hprim_kj, hxLen_kj⟩ :=
          T.shared_zero_coeff_is_shared (by omega) (by omega) hsh_j' hjk.symm hβjk0
        have hβkj0 : T.β k j = 0 := by
          have h := (T.zero_incline_far_facet hb0 ha1' j).2.2.2 k j
          rw [T.β_self, hβjk0] at h; omega
        obtain ⟨hAQ2, hp_sl_nn, hβ1, hDP2⟩ :=
          T.two_shared_failure_forces P' Q' z hb0 hc1 hkl hjl hjk.symm hAP1 (by rw [hxLen_kj P', hBP1])
            hz' hNP' hord_l' hsh_k' hβkj0 u₀ hu₀ hfail
        exact T.two_shared_shiftP_box P' Q' z hb0 hc1 hkl hjl hjk.symm hAP1 (by rw [hxLen_kj P', hBP1])
          hz' hpos' hHt3' hNP' hNQ' hord_l' hsh_k' hβkj0 hAQ2 hp_sl_nn hβ1 hDP2
    · -- `w = 0` (`y_j = 0`) fails on `Q'`: invoke `two_shared_failure_forces` + `two_shared_shiftP_box`!
      obtain ⟨u₀, hu₀, hfail⟩ : ∃ u₀ : ℤ, (u₀ = 0 ∨ u₀ = 1) ∧
          ¬ ∃ pt ∈ Q'.toSet, DR Q' T.tRay pt = 3 ∧ DR Q' T.xRay pt = (u₀ : ℝ) ∧
            DR Q' (T.yRay k) pt = 2 ∧ DR Q' (T.yRay j) pt = 0 := by
        by_contra hall; apply hQ_w0; intro u hu
        by_contra hno; exact hall ⟨u, hu, hno⟩
      obtain ⟨hAQ2, hp_sl_nn, hβ1, hDP2⟩ :=
        T.two_shared_failure_forces P' Q' z hb0 hc1 hjl hkl hjk hAP1 hBP1
          hz' hNP' hord_l' hsh_j' hβjk0 u₀ hu₀ hfail
      exact T.two_shared_shiftP_box P' Q' z hb0 hc1 hjl hkl hjk hAP1 hBP1
        hz' hpos' hHt3' hNP' hNQ' hord_l' hsh_j' hβjk0 hAQ2 hp_sl_nn hβ1 hDP2
  -- Main dispatch for 11.2: if `A_P = B_P = c = 1` or `A_Q = B_Q = c = 1`, use `hcase111`; else `singleZero`!
  by_cases hP111 : T.a P = 1 ∧ T.xLen P j = 1 ∧ T.c = 1
  · exact hcase111 P Q (Or.inl ⟨rfl, rfl⟩) hP111.1 hP111.2.1 hP111.2.2
  · by_cases hQ111 : T.a Q = 1 ∧ T.xLen Q j = 1 ∧ T.c = 1
    · exact (hcase111 Q P (Or.inr ⟨rfl, rfl⟩) hQ111.1 hQ111.2.1 hQ111.2.2).symm
    · let π := T.swap.chartPerm l k j hkl hjl hjk.symm
      refine ⟨singleZero, π,
        T.two_shared_singleZero_on_side z hb0 hc ha1 hz hjl hkl hjk hord_l hsh_j hβjk0 P hNP hP111,
        T.two_shared_singleZero_on_side z hb0 hc ha1 hz hjl hkl hjk hord_l hsh_j hβjk0 Q hNQ hQ111,
        fun m => ?_⟩
      fin_cases m
      · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z
        rw [T.coneRays_tIdx]; omega
      · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z
        rw [T.coneRays_xIdx]; exact hpos T.xRay
      · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l k hkl)) z
        rw [T.coneRays_yIdx]; exact hpos (T.yRay k)
      · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l j hjl)) z
        rw [T.coneRays_yIdx]; exact hpos (T.yRay j)

end TwoShared

/-! ### 3. Section 11.3 — No shared label: small maximum in `t` (`zero_all_ord_smallmax_box_or_split`) -/

section AllOrdSmallMax

/-- Normalize Eq. `(prism)` when `b = 0`, `a_P = 1 ∨ a_Q = 1`, and all three labels are ordinary:
    pick `j₀ : Fin 3` minimizing `T.β 0 r` so that `∀ r, 0 ≤ T.β j₀ r`, `T.β j₀ j₀ = 0`,
    and `1 ≤ T.xLen L j₀ + T.p j₀` on both sides `L ∈ {P, Q}`. -/
private lemma zero_all_ord_normalize (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r) :
    ∃ j₀ : Fin 3, (∀ r : Fin 3, 0 ≤ T.β j₀ r) ∧
      1 ≤ T.xLen P j₀ + T.p j₀ ∧ 1 ≤ T.xLen Q j₀ + T.p j₀ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, ∀ r : Fin 3, T.β 0 j₀ ≤ T.β 0 r := by
    by_cases h01 : T.β 0 0 ≤ T.β 0 1
    · by_cases h02 : T.β 0 0 ≤ T.β 0 2
      · exact ⟨0, fun r => by rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> omega⟩
      · exact ⟨2, fun r => by rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> omega⟩
    · by_cases h12 : T.β 0 1 ≤ T.β 0 2
      · exact ⟨1, fun r => by rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> omega⟩
      · exact ⟨2, fun r => by rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> omega⟩
  have hβShift := (T.zero_incline_far_facet hb0 ha1 0).2.2.2
  refine ⟨j₀, fun r => by have := hj₀ r; rw [hβShift j₀ r]; omega,
    T.pure_end1_ge_one P (hall j₀).1, T.pure_end1_ge_one Q (hall j₀).2⟩

/-- **Section 11.3 Pure-Polygon Dichotomy:**
    Under `T.swap.smallmax_prism` (`t ≤ C_M + q * x`, `q ≥ 1`) with all labels ordinary and
    `W = T.primRay j₀` normalized (`∀ r, 0 ≤ d_r`, `1 ≤ B_M + p`):
    for every `M ∈ {P, Q}` and `r : Fin 3`, EITHER:
    - `2 ≤ T.xLen M r + T.p r` and the pure point `(2, 2)` lies in `D_r(M)`, OR
    - `B_M = 1, p = 0, d_r = 0`, there exists `s` with `1 ≤ d_s` (by `¬ TwoPlanes4D M T.xRay`),
      and for EVERY `s` with `1 ≤ d_s`, releasing `y_s` at `T.swap.rCone r` and interpolating with
      the strip at `t = 1` gives `pt ∈ M.toSet` at `(x = 2, t = 2, y_s ≤ 1, y_other = 0)`. -/
private lemma zero_smallmax_22_transfer (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {M : SmoothPolytopeD F} (hM : M = P ∨ M = Q)
    (hno2x : ¬ TwoPlanes4D M T.xRay)
    {j₀ : Fin 3} (hd_nn : ∀ r : Fin 3, 0 ≤ T.β j₀ r)
    (hBp1 : 1 ≤ T.xLen M j₀ + T.p j₀)
    (hpr_t : (∀ r u : Fin 3, T.swap.β r u = 0) ∧
      (∀ r : Fin 3, T.swap.primRay r = T.swap.primRay 0) ∧
      (∀ r : Fin 3, T.swap.p r = T.swap.p 0) ∧
      1 ≤ T.swap.p 0 ∧
      (∀ L : SmoothPolytopeD F, ∀ r : Fin 3, T.swap.xLen L r = T.swap.xLen L 0) ∧
      (∀ L : SmoothPolytopeD F, ∀ p : Fin 4 → ℤ,
        D L (T.swap.primRay 0) p = T.swap.xLen L 0 - D L T.swap.xRay p + T.swap.p 0 * D L T.swap.tRay p) ∧
      (∀ L : SmoothPolytopeD F, ∀ r : Fin 3, ∀ t x : ℝ,
        0 ≤ x → x ≤ 1 → 0 ≤ t → t ≤ (T.swap.xLen L 0 : ℝ) + (T.swap.p 0 : ℝ) * x →
        T.swap.purePtR L r t x ∈ L.toSet) ∧
      (∀ L : SmoothPolytopeD F, ∀ t x : ℝ, ∀ Y : Fin 3 → ℝ,
        0 ≤ x → x ≤ 1 → 0 ≤ t → t ≤ (T.swap.xLen L 0 : ℝ) + (T.swap.p 0 : ℝ) * x →
        (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = (T.swap.a L : ℝ) + (T.swap.b : ℝ) * t + (T.swap.c : ℝ) * x →
        ∃ pt ∈ L.toSet, DR L T.swap.xRay pt = t ∧ DR L T.swap.tRay pt = x ∧ ∀ r, DR L (T.swap.yRay r) pt = Y r) ∧
      (∀ L : SmoothPolytopeD F, ∀ r : Fin 3,
        InP L (T.swap.purePt L r 1 1) ∧ InP L (T.swap.purePt L r 2 1)))
    (hstrip : ∀ (t x : ℝ) (y : Fin 3 → ℝ),
      0 ≤ t → t ≤ 1 → (∀ r : Fin 3, 0 ≤ y r) →
      (∑ r : Fin 3, y r = (T.a M : ℝ) + (T.c : ℝ) * t) →
      0 ≤ x → x ≤ (T.xLen M j₀ : ℝ) + (T.p j₀ : ℝ) * t + ∑ r : Fin 3, (T.β j₀ r : ℝ) * y r →
      ∃ pt ∈ M.toSet, DR M T.xRay pt = x ∧ DR M T.tRay pt = t ∧ ∀ r : Fin 3, DR M (T.yRay r) pt = y r)
    (r : Fin 3) :
    (2 ≤ T.xLen M r + T.p r ∧ T.purePtR M r 2 2 ∈ M.toSet) ∨
    (T.xLen M j₀ = 1 ∧ T.p j₀ = 0 ∧ T.β j₀ r = 0 ∧
      (∃ s : Fin 3, 1 ≤ T.β j₀ s) ∧
      ∀ s : Fin 3, 1 ≤ T.β j₀ s →
        ∃ pt ∈ M.toSet, DR M T.xRay pt = 2 ∧ DR M T.tRay pt = 2 ∧
          DR M (T.yRay s) pt ≤ 1 ∧ ∀ u : Fin 3, u ≠ r → u ≠ s → DR M (T.yRay u) pt = 0) := by
  obtain ⟨hβ_G, hprim_G, hp_G, hq1, hxLen_G, hG_eq, _, _, hpure_12⟩ := hpr_t
  obtain ⟨hprim_W, hxShift, hpShift, _⟩ := T.zero_incline_far_facet hb0 ha1 j₀
  set G := T.swap.primRay 0
  set C_M := T.swap.xLen M 0
  set q := T.swap.p 0
  have hCM_pos : 1 ≤ C_M := T.swap.xLen_pos M 0
  have hr11 : InP M (T.purePt M r 1 1) := by rcases hM with rfl | rfl; exact (hall r).1; exact (hall r).2
  by_cases hBp2 : 2 ≤ T.xLen M r + T.p r
  · -- Case A: `B_r + p_r ≥ 2`: `(2, 1) ∈ D_r(M)` and `smooth_twoface_turn_at_two` gives `(2, t_hi)` with `t_hi ≥ 2`!
    left
    refine ⟨hBp2, ?_⟩
    have h21 : T.purePtR M r 2 1 ∈ M.toSet :=
      T.pure_interval_t1 M hr11 (by norm_num) (by exact_mod_cast hBp2)
    have h21_tf : twoFacePtR M (T.baseCone r) (T.tIdx r) (T.xIdx r) 1 2 ∈ M.toSet := by
      have heq : twoFacePtR M (T.baseCone r) (T.tIdx r) (T.xIdx r) 1 2 = T.purePtR M r 2 1 := by
        unfold purePtR twoFacePtR; congr 1; ext m
        by_cases hmx : m = T.xIdx r
        · subst hmx; simp [T.xIdx_ne_tIdx r]
        · by_cases hmt : m = T.tIdx r
          · subst hmt; simp [(T.xIdx_ne_tIdx r).symm]
          · simp [hmx, hmt]
      rwa [heq]
    obtain ⟨t_hi, ht_ge, ht_mem⟩ := smooth_twoface_turn_at_two M (T.baseCone r) (T.xIdx_ne_tIdx r).symm h21_tf
    have hlen_t : M.edgeLength (T.baseCone r) (T.tIdx r) = C_M := hxLen_G M r
    have hsl_t : -E F (oppRay F (T.baseCone r) (T.tIdx r)) (F.edgeStep (T.baseCone r) (T.xIdx r)) = q := hp_G r
    rw [hlen_t, hsl_t] at ht_ge
    have ht_hi_ge2 : (2 : ℝ) ≤ t_hi := le_trans (by exact_mod_cast (by omega : (2 : ℤ) ≤ C_M + 2 * q - 1)) ht_ge
    have h2thi : T.purePtR M r 2 t_hi ∈ M.toSet := by
      have heq : twoFacePtR M (T.baseCone r) (T.tIdx r) (T.xIdx r) t_hi 2 = T.purePtR M r 2 t_hi := by
        unfold purePtR twoFacePtR; congr 1; ext m
        by_cases hmx : m = T.xIdx r
        · subst hmx; simp [T.xIdx_ne_tIdx r]
        · by_cases hmt : m = T.tIdx r
          · subst hmt; simp [(T.xIdx_ne_tIdx r).symm]
          · simp [hmx, hmt]
      rwa [← heq]
    have hden_pos : (0 : ℝ) < t_hi - 1 := by linarith
    let lam : ℝ := 1 / (t_hi - 1)
    have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hden_pos)
    have hlam1 : 0 ≤ 1 - lam := by have : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith); linarith
    have hcomb := M.convex_toSet h21 h2thi hlam1 hlam0 (by ring)
    have heq : (1 - lam) • T.purePtR M r 2 1 + lam • T.purePtR M r 2 t_hi = T.purePtR M r 2 2 := by
      refine T.eq_of_DR_tri_eq M r ?_ ?_ ?_
      · rw [DR_convex_comb M _ (by ring), T.DR_xRay_purePtR, T.DR_xRay_purePtR, T.DR_xRay_purePtR]; ring
      · rw [DR_convex_comb M _ (by ring), T.DR_tRay_purePtR, T.DR_tRay_purePtR, T.DR_tRay_purePtR]
        have hne : t_hi - 1 ≠ 0 := ne_of_gt hden_pos
        dsimp only [lam]; field_simp [hne]; ring
      · intro u hur; rw [DR_convex_comb M _ (by ring), T.DR_yRay_purePtR_ne M hur,
          T.DR_yRay_purePtR_ne M hur, T.DR_yRay_purePtR_ne M hur]; ring
    rwa [← heq]
  · -- Case B: `B_r + p_r = 1` ⇒ `B_r = 1, p_r = 0`, hence `B_M = 1, p = 0, d_r = 0`!
    right
    have hBp_r1 : T.xLen M r + T.p r = 1 := by have := T.pure_end1_ge_one M hr11; omega
    have h12_in : InP M (T.purePt M r 1 2) := by
      rw [← T.purePt_swap]; exact (hpure_12 M r).2
    have hpr_nn : 0 ≤ T.p r := by
      have hnn := h12_in (T.primRay r)
      rw [T.D_primRay_eq, T.D_xRay_purePt, T.D_tRay_purePt] at hnn
      have hsum0 : ∑ u : Fin 3, T.β r u * D M (T.yRay u) (T.purePt M r 1 2) = 0 :=
        Finset.sum_eq_zero fun u _ => by
          by_cases hur : u = r
          · subst hur; simp
          · rw [T.D_yRay_purePt_ne M hur, mul_zero]
      rw [hsum0] at hnn; omega
    have hBr1 : T.xLen M r = 1 := by have := T.xLen_pos M r; omega
    have hpr0 : T.p r = 0 := by omega
    have hBM1_p0_dr0 : T.xLen M j₀ = 1 ∧ T.p j₀ = 0 ∧ T.β j₀ r = 0 := by
      have h1 := hxShift M r
      have h2 := hpShift r
      have haM := T.a_pos M
      have hd_r := hd_nn r
      have hBM_pos := T.xLen_pos M j₀
      have hdr0 : T.β j₀ r = 0 := by nlinarith
      rw [hdr0] at h1 h2; omega
    obtain ⟨hBM1, hp0, hdr0⟩ := hBM1_p0_dr0
    set W := T.primRay j₀
    have hW_eq : ∀ q : Fin 4 → ℤ, D M W q = 1 - D M T.xRay q + ∑ u : Fin 3, T.β j₀ u * D M (T.yRay u) q := fun q => by
      dsimp only [W]; rw [T.D_primRay_eq, hBM1, hp0]; ring
    have hW_R : ∀ pt : Fin 4 → ℝ, DR M W pt = 1 - DR M T.xRay pt + ∑ u : Fin 3, (T.β j₀ u : ℝ) * DR M (T.yRay u) pt := fun pt => by
      dsimp only [W]; rw [T.DR_primRay_eq, hBM1, hp0]; push_cast; ring
    have hG_R : ∀ pt : Fin 4 → ℝ, DR M G pt = (C_M : ℝ) - DR M T.tRay pt + (q : ℝ) * DR M T.xRay pt := fun pt => by
      have h := T.swap.DR_primRay_eq M 0 pt
      have hsum0 : ∑ u : Fin 3, (T.swap.β 0 u : ℝ) * DR M (T.swap.yRay u) pt = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [hβ_G 0 u]; simp
      rw [hsum0] at h; change DR M G pt = (C_M : ℝ) - DR M T.tRay pt + (q : ℝ) * DR M T.xRay pt + 0 at h
      linarith
    -- Existence of `s` with `1 ≤ d_s` from `¬ TwoPlanes4D M T.xRay`!
    have hex_s : ∃ s : Fin 3, 1 ≤ T.β j₀ s := by
      obtain ⟨σ, hσx⟩ := reaches_two_of_not_twoPlanes hno2x
      have hnn := InP.vert M σ W
      rw [hW_eq] at hnn
      by_contra hno; push Not at hno
      have hsum0 : ∑ u : Fin 3, T.β j₀ u * D M (T.yRay u) (M.vertex σ) = 0 :=
        Finset.sum_eq_zero fun u _ => by
          have h0 : T.β j₀ u = 0 := by have := hd_nn u; have := hno u; omega
          rw [h0, zero_mul]
      omega
    refine ⟨hBM1, hp0, hdr0, hex_s, fun s hds => ?_⟩
    have hsr : s ≠ r := fun e => by rw [e] at hds; omega
    obtain ⟨u, hur, hus, _⟩ := fin3_third hsr
    -- Release `y_s` at `ρ := T.swap.rCone r` (vertex `(x = 1, t = C_M + q, y_s = 0, y_u = 0)` on `W = G = 0`)!
    set τ := T.swap.wCone r
    set ρ := T.swap.rCone r
    have hτ_W : D M W (M.vertex τ) = 1 := by
      have hτ_x : D M T.xRay (M.vertex τ) = 0 := by
        change D M T.swap.tRay (M.vertex τ) = 0; rw [← T.swap.coneRays_wTIdx r, D_tight]
      have hτ_s : D M (T.yRay s) (M.vertex τ) = 0 := by
        change D M (T.swap.yRay s) (M.vertex τ) = 0; rw [← T.swap.coneRays_wYIdx r s hsr, D_tight]
      have hτ_u : D M (T.yRay u) (M.vertex τ) = 0 := by
        change D M (T.swap.yRay u) (M.vertex τ) = 0; rw [← T.swap.coneRays_wYIdx r u hur, D_tight]
      rw [hW_eq, hτ_x, fin3_sum_three hsr hur hus.symm, hdr0, hτ_s, hτ_u]; ring
    have hρ_s0 : D M (T.yRay s) (M.vertex ρ) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares τ (T.swap.wTIdx r) (T.swap.wYIdx r s hsr) (T.swap.wTIdx_ne_wYIdx hsr).symm
      rw [T.swap.coneRays_wYIdx r s hsr] at hm; change F.coneRays ρ m = T.yRay s at hm; rw [← hm, D_tight]
    have hρ_u0 : D M (T.yRay u) (M.vertex ρ) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares τ (T.swap.wTIdx r) (T.swap.wYIdx r u hur) (T.swap.wTIdx_ne_wYIdx hur).symm
      rw [T.swap.coneRays_wYIdx r u hur] at hm; change F.coneRays ρ m = T.yRay u at hm; rw [← hm, D_tight]
    have hρ_x : D M T.xRay (M.vertex ρ) = M.edgeLength τ (T.swap.wTIdx r) := by
      change D M T.swap.tRay (M.vertex (F.adj τ (T.swap.wTIdx r))) = M.edgeLength τ (T.swap.wTIdx r)
      unfold SmoothPolytopeD.edgeLength D; rw [T.swap.coneRays_wTIdx r]
    have hρ_W0 : D M W (M.vertex ρ) = 0 := by
      have hnn := InP.vert M ρ W
      rw [hW_eq, hρ_x, fin3_sum_three hsr hur hus.symm, hdr0, hρ_s0, hρ_u0] at hnn
      have hlen1 := M.edgeLength_pos τ (T.swap.wTIdx r)
      have hlen_eq1 : M.edgeLength τ (T.swap.wTIdx r) = 1 := by omega
      rw [hW_eq, hρ_x, hlen_eq1, fin3_sum_three hsr hur hus.symm, hdr0, hρ_s0, hρ_u0]; ring
    have hW_opp : W = oppRay F τ (T.swap.wTIdx r) := eq_oppRay_of_tight_adj (by omega) hρ_W0
    obtain ⟨m_s, hm_s⟩ := F.adj_shares τ (T.swap.wTIdx r) (T.swap.wYIdx r s hsr) (T.swap.wTIdx_ne_wYIdx hsr).symm
    rw [T.swap.coneRays_wYIdx r s hsr] at hm_s
    change F.coneRays ρ m_s = T.yRay s at hm_s
    obtain ⟨m_u, hm_u⟩ := F.adj_shares τ (T.swap.wTIdx r) (T.swap.wYIdx r u hur) (T.swap.wTIdx_ne_wYIdx hur).symm
    rw [T.swap.coneRays_wYIdx r u hur] at hm_u
    change F.coneRays ρ m_u = T.yRay u at hm_u
    obtain ⟨m_G, hm_G⟩ := F.adj_shares τ (T.swap.wTIdx r) (T.swap.wXIdx r) (T.swap.wXIdx_ne_wTIdx r)
    rw [T.swap.coneRays_wXIdx r, hprim_G r] at hm_G
    change F.coneRays ρ m_G = G at hm_G
    have hds_r : (1 : ℝ) ≤ (T.β j₀ s : ℝ) := by exact_mod_cast hds
    have hds_pos : (0 : ℝ) < (T.β j₀ s : ℝ) := by linarith
    let lam : ℝ := 1 / (T.β j₀ s : ℝ)
    have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hds_pos)
    have hlam1 : lam ≤ 1 := (div_le_one hds_pos).mpr hds_r
    have hlen_s : (1 : ℝ) ≤ (M.edgeLength ρ m_s : ℝ) := by exact_mod_cast M.edgeLength_pos ρ m_s
    let pt_hi : Fin 4 → ℝ := toReal (M.vertex ρ) + lam • toReal (F.edgeStep ρ m_s)
    have hhiM : pt_hi ∈ M.toSet := edge_point_mem M ρ m_s hlam0 (hlam1.trans hlen_s)
    have hhi_sl : ∀ m : Fin 4, DR M (F.coneRays ρ m) pt_hi = if m = m_s then lam else 0 := fun m => by
      dsimp only [pt_hi]; rw [DR_add_smul_int, DR_tight]; dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
    have hhi_s : DR M (T.yRay s) pt_hi = lam := by rw [← hm_s, hhi_sl]; simp
    have hhi_u : DR M (T.yRay u) pt_hi = 0 := by
      have hne : m_u ≠ m_s := fun e => hus (T.yRay_injective (hm_u.symm.trans (e ▸ hm_s)))
      rw [← hm_u, hhi_sl]; simp [hne]
    have hhi_G : DR M G pt_hi = 0 := by
      have hne : m_G ≠ m_s := fun e => by
        have h1 : T.swap.primRay r = T.swap.yRay s := (hprim_G r).trans (hm_G.symm.trans (e ▸ hm_s))
        exact oppRay_ne_coneRays F (T.baseCone r) (T.tIdx r) (T.yIdx r s hsr)
          (by rw [T.coneRays_yIdx r s hsr]; exact h1.symm)
      rw [← hm_G, hhi_sl]; simp [hne]
    have hhi_W : DR M W pt_hi = 0 := by
      have hne : oppIdx F τ (T.swap.wTIdx r) ≠ m_s := fun e =>
        oppRay_ne_coneRays F τ (T.swap.wTIdx r) (T.swap.wYIdx r s hsr)
          (by rw [T.swap.coneRays_wYIdx r s hsr]; change T.yRay s = _; rw [← hm_s, ← e]; rfl)
      rw [hW_opp]
      change DR M (F.coneRays ρ (oppIdx F τ (T.swap.wTIdx r))) pt_hi = 0
      rw [hhi_sl]; simp [hne]
    have hhi_x : DR M T.xRay pt_hi = 2 := by
      have h := hW_R pt_hi
      rw [hhi_W, fin3_sum_three hsr hur hus.symm, hdr0, hhi_s, hhi_u] at h
      have hmul : (T.β j₀ s : ℝ) * lam = 1 := mul_one_div_cancel (ne_of_gt hds_pos)
      push_cast at h; linarith
    have hhi_t : DR M T.tRay pt_hi = (C_M : ℝ) + 2 * (q : ℝ) := by
      have h := hG_R pt_hi; rw [hhi_G, hhi_x] at h; linarith
    -- Build `pt_lo ∈ M.toSet` at `(x = 2, t = 1, y_s = lam, y_u = 0)` from `hstrip` and interpolate to `t = 2`!
    let y_lo : Fin 3 → ℝ := fun idx =>
      if idx = s then lam else if idx = u then 0 else (T.a M : ℝ) + (T.c : ℝ) - lam
    have hylo0 : ∀ idx, 0 ≤ y_lo idx := fun idx => by
      dsimp only [y_lo]; split_ifs
      · exact hlam0
      · exact le_rfl
      · have haM : (1 : ℝ) ≤ (T.a M : ℝ) := by exact_mod_cast T.a_pos M
        have hc1 : (1 : ℝ) ≤ (T.c : ℝ) := by exact_mod_cast hc
        linarith
    have hylo_sum : ∑ idx : Fin 3, y_lo idx = (T.a M : ℝ) + (T.c : ℝ) * 1 := by
      rw [fin3_sum_three hsr hur hus.symm]; simp [y_lo, hsr.symm, hur.symm, hus]
    have hylo_cap : (2 : ℝ) ≤ (T.xLen M j₀ : ℝ) + (T.p j₀ : ℝ) * 1 + ∑ idx : Fin 3, (T.β j₀ idx : ℝ) * y_lo idx := by
      rw [hBM1, hp0, fin3_sum_three hsr hur hus.symm, hdr0]
      simp [y_lo, hus]
      have hmul : (T.β j₀ s : ℝ) * lam = 1 := mul_one_div_cancel (ne_of_gt hds_pos)
      linarith
    obtain ⟨pt_lo, hloM, hlo_x, hlo_t, hlo_y⟩ := hstrip 1 2 y_lo zero_le_one le_rfl hylo0 hylo_sum (by norm_num) hylo_cap
    have hlo_s : DR M (T.yRay s) pt_lo = lam := by rw [hlo_y s]; simp [y_lo]
    have hlo_u : DR M (T.yRay u) pt_lo = 0 := by rw [hlo_y u]; simp [y_lo, hus]
    have ht_hi_ge3 : (3 : ℝ) ≤ (C_M : ℝ) + 2 * (q : ℝ) := by exact_mod_cast (by omega : (3 : ℤ) ≤ C_M + 2 * q)
    have hden_pos : (0 : ℝ) < ((C_M : ℝ) + 2 * (q : ℝ)) - 1 := by linarith
    let μ : ℝ := 1 / (((C_M : ℝ) + 2 * (q : ℝ)) - 1)
    have hμ0 : 0 ≤ μ := div_nonneg zero_le_one (le_of_lt hden_pos)
    have hμ1 : 0 ≤ 1 - μ := by have : μ ≤ 1 := (div_le_one hden_pos).mpr (by linarith); linarith
    refine ⟨(1 - μ) • pt_lo + μ • pt_hi, M.convex_toSet hloM hhiM hμ1 hμ0 (by ring), ?_, ?_, ?_, fun v hvr hvs => ?_⟩
    · rw [DR_convex_comb M _ (by ring), hlo_x, hhi_x]; ring
    · rw [DR_convex_comb M _ (by ring), hlo_t, hhi_t]
      have hne : ((C_M : ℝ) + 2 * (q : ℝ)) - 1 ≠ 0 := ne_of_gt hden_pos
      dsimp only [μ]; field_simp [hne]; ring
    · rw [DR_convex_comb M _ (by ring), hlo_s, hhi_s]; linarith
    · have hvu : v = u := by omega
      subst hvu; rw [DR_convex_comb M _ (by ring), hlo_u, hhi_u]; ring

/-- **Section 11.3 Helper (`zeroMax1Other`):**
    When either `∃ s ≠ l, 1 ≤ T.β j₀ s` or no label fails on either side, `zeroMax1Other` places
    a valid unimodular 4D box at `T.baseCone l`. -/
private lemma zero_smallmax_other_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHx3 : 3 ≤ D (P.add Q) T.xRay z) (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    {j₀ : Fin 3} (hd_nn : ∀ r : Fin 3, 0 ≤ T.β j₀ r)
    (hBp_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → 1 ≤ T.xLen M j₀ + T.p j₀)
    (hq1 : 1 ≤ T.swap.p 0)
    (hfull_G : ∀ L : SmoothPolytopeD F, ∀ t x : ℝ, ∀ Y : Fin 3 → ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ t → t ≤ (T.swap.xLen L 0 : ℝ) + (T.swap.p 0 : ℝ) * x →
      (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = (T.swap.a L : ℝ) + (T.swap.b : ℝ) * t + (T.swap.c : ℝ) * x →
      ∃ pt ∈ L.toSet, DR L T.swap.xRay pt = t ∧ DR L T.swap.tRay pt = x ∧ ∀ r, DR L (T.swap.yRay r) pt = Y r)
    (hstrip : ∀ L : SmoothPolytopeD F, ∀ (t x : ℝ) (y : Fin 3 → ℝ),
      0 ≤ t → t ≤ 1 → (∀ r : Fin 3, 0 ≤ y r) →
      (∑ r : Fin 3, y r = (T.a L : ℝ) + (T.c : ℝ) * t) →
      0 ≤ x → x ≤ (T.xLen L j₀ : ℝ) + (T.p j₀ : ℝ) * t + ∑ r : Fin 3, (T.β j₀ r : ℝ) * y r →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧ ∀ r : Fin 3, DR L (T.yRay r) pt = y r)
    (h22 : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ r : Fin 3,
      (2 ≤ T.xLen M r + T.p r ∧ T.purePtR M r 2 2 ∈ M.toSet) ∨
      (T.xLen M j₀ = 1 ∧ T.p j₀ = 0 ∧ T.β j₀ r = 0 ∧
        (∃ s : Fin 3, 1 ≤ T.β j₀ s) ∧
        ∀ s : Fin 3, 1 ≤ T.β j₀ s →
          ∃ pt ∈ M.toSet, DR M T.xRay pt = 2 ∧ DR M T.tRay pt = 2 ∧
            DR M (T.yRay s) pt ≤ 1 ∧ ∀ u : Fin 3, u ≠ r → u ≠ s → DR M (T.yRay u) pt = 0))
    {l s : Fin 3} (hsl : s ≠ l)
    (hs_ok : 1 ≤ T.β j₀ s ∨ ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ r : Fin 3, 2 ≤ T.xLen M r + T.p r) :
    HasBoxAt P Q z (T.baseCone l) := by
  obtain ⟨m, hml, hms, _⟩ := fin3_third hsl
  let π := T.chartPerm l s m hsl hml hms.symm
  have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
      InP M (chartPt M (T.baseCone l) (fun idx => zeroMax1Other.pCorner S (π.symm idx))) := by
    intro M hM S
    have hzc := zeroMax1Other_corners S
    dsimp only at hzc
    change InP M (chartPt M (T.baseCone l) (fun idx => corner zeroMax1Other.p_sh zeroMax1Other.steps S (π.symm idx)))
    generalize corner zeroMax1Other.p_sh zeroMax1Other.steps S = c at hzc ⊢
    obtain ⟨hx0, hx2, ht0, ht2, hs01, hm01, hcx_lo, hcx_hi, hct_lo, hct_hi⟩ := hzc
    apply T.inP_baseCone_of_slice M l s m hsl hml hms.symm c
    let Y : Fin 3 → ℤ := fun r =>
      if r = s then c 2 else if r = m then c 3 else T.a M + T.c * c 1 - c 2 - c 3
    have hYs : Y s = c 2 := by simp [Y]
    have hYm : Y m = c 3 := by simp [Y, hms]
    have hYl : Y l = T.a M + T.c * c 1 - c 2 - c 3 := by simp [Y, hsl.symm, hml.symm]
    have haM := T.a_pos M
    have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 1 := by
      rw [fin3_sum_three hsl hml hms.symm, hYl, hYs, hYm]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = s ∨ r = m by omega) with rfl | rfl | rfl
      · rw [hYl]; have hc3 : c 3 ≤ 1 := by omega
        rcases hs01 with hs0 | hs1
        · rw [hs0]; nlinarith
        · have ht1 : 1 ≤ c 1 := by omega
          rw [hs1]; nlinarith
      · rw [hYs]; omega
      · rw [hYm]; omega
    by_cases hx_le1 : c 0 ≤ 1
    · -- `x ∈ {0, 1}` and `0 ≤ t ≤ 2 ≤ C_M + q * x` (note `x = 0 → t ≤ 1 ≤ C_M`!): covered by `hfull_G`!
      have ht_le_G : (c 1 : ℝ) ≤ (T.swap.xLen M 0 : ℝ) + (T.swap.p 0 : ℝ) * (c 0 : ℝ) := by
        have hC1 : 1 ≤ T.swap.xLen M 0 := T.swap.xLen_pos M 0
        have h1 : c 1 ≤ T.swap.xLen M 0 + T.swap.p 0 * c 0 := by
          rcases (show c 0 = 0 ∨ c 0 = 1 by omega) with h0 | h1
          · rw [h0]; nlinarith
          · rw [h1]; nlinarith
        have h1r : (c 1 : ℝ) ≤ ((T.swap.xLen M 0 + T.swap.p 0 * c 0 : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h1r; linarith
      obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hfull_G M (c 1 : ℝ) (c 0 : ℝ) (fun r => (Y r : ℝ))
        (by exact_mod_cast hx0) (by exact_mod_cast hx_le1) (by exact_mod_cast ht0) ht_le_G
        (fun r => by exact_mod_cast hY0 r) (by
          rw [T.a_swap]; change ∑ r : Fin 3, (Y r : ℝ) = (T.a M : ℝ) + (T.c : ℝ) * (c 1 : ℝ) + (T.b : ℝ) * (c 0 : ℝ)
          rw [hb0]; have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a M + T.c * c 1 : ℤ) : ℝ) := by exact_mod_cast hYsum
          push_cast at h ⊢; linarith)
      exact ⟨pt, hptM, hpx, hpt,
        by change DR M (T.swap.yRay s) pt = _; rw [hpy s, hYs],
        by change DR M (T.swap.yRay m) pt = _; rw [hpy m, hYm]⟩
    · -- `x = 2`, hence `c 2 = 1` (`Y s = 1`) and `c 1 ∈ {1, 2}`!
      have hx_eq2 : c 0 = 2 := by omega
      have hs_eq1 : c 2 = 1 := by omega
      rcases (show c 1 = 1 ∨ c 1 = 2 by omega) with ht1 | ht2'
      · -- `(x = 2, t = 1)` with `Y s = 1`: directly from `hstrip`!
        have hcap : (2 : ℝ) ≤ (T.xLen M j₀ : ℝ) + (T.p j₀ : ℝ) * 1 + ∑ r : Fin 3, (T.β j₀ r : ℝ) * (Y r : ℝ) := by
          have hsum_ge : (if 1 ≤ T.β j₀ s then (1 : ℤ) else 0) ≤ ∑ r : Fin 3, T.β j₀ r * Y r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hYs, hs_eq1, mul_one]
            have hrest : 0 ≤ ∑ r ∈ Finset.univ.erase s, T.β j₀ r * Y r :=
              Finset.sum_nonneg fun r _ => mul_nonneg (hd_nn r) (hY0 r)
            split_ifs <;> linarith [hd_nn s]
          have h2 : 2 ≤ T.xLen M j₀ + T.p j₀ + ∑ r : Fin 3, T.β j₀ r * Y r := by
            rcases hs_ok with hds | hall2
            · simp only [hds, ↓reduceIte] at hsum_ge; linarith [hBp_M M hM]
            · have hge2 := hall2 M hM j₀
              have hnn : 0 ≤ ∑ r : Fin 3, T.β j₀ r * Y r := Finset.sum_nonneg fun r _ => mul_nonneg (hd_nn r) (hY0 r)
              linarith
          have h2r : (2 : ℝ) ≤ ((T.xLen M j₀ + T.p j₀ + ∑ r : Fin 3, T.β j₀ r * Y r : ℤ) : ℝ) := by exact_mod_cast h2
          push_cast at h2r; linarith
        obtain ⟨pt, hptM, hpx, hpt, hpy⟩ := hstrip M 1 2 (fun r => (Y r : ℝ)) zero_le_one le_rfl
          (fun r => by exact_mod_cast hY0 r)
          (by have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a M + T.c * 1 : ℤ) : ℝ) := by rw [← ht1]; exact_mod_cast hYsum
              push_cast at h; linarith)
          (by norm_num) hcap
        exact ⟨pt, hptM, by rw [hx_eq2, hpx]; norm_num, by rw [ht1, hpt]; norm_num,
          by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
      · -- `(x = 2, t = 2)` with `Y s = 1`: `T.exists_int_of_transfer_test M 2 2 Y`!
        have hYsum22 : ∑ r : Fin 3, Y r = T.a M + T.b * 2 + T.c * 2 := by rw [hYsum, ht2', hb0]; ring
        obtain ⟨pt, hptM, hpx, hpt, hpy⟩ :=
          T.exists_int_of_transfer_test M 2 2 Y hY0 hYsum22 (by omega) fun r _ => by
            rcases h22 M hM r with ⟨_, hmem⟩ | ⟨hB1, hp0, hdr0, _, htr⟩
            · exact ⟨T.purePtR M r 2 2, hmem, T.DR_xRay_purePtR M r 2 2, T.DR_tRay_purePtR M r 2 2,
                fun u hur => by rw [T.DR_yRay_purePtR_ne M hur]; exact_mod_cast hY0 u⟩
            · have hds : 1 ≤ T.β j₀ s := by
                rcases hs_ok with h | hall2
                · exact h
                · exfalso
                  have hge2 := hall2 M hM r
                  have hx := (T.zero_incline_far_facet hb0 ha1 j₀).2.1 M r
                  have hp := (T.zero_incline_far_facet hb0 ha1 j₀).2.2.1 r
                  rw [hB1, hdr0] at hx; rw [hp0, hdr0] at hp; omega
              obtain ⟨pt, hptM, hpx, hpt, hpts, hpto⟩ := htr s hds
              refine ⟨pt, hptM, hpx, hpt, fun u hur => ?_⟩
              by_cases hus : u = s
              · subst hus; rw [hYs, hs_eq1]; simpa using hpts
              · rw [hpto u hur hus]; exact_mod_cast hY0 u
        exact ⟨pt, hptM, by rw [hx_eq2]; simpa using hpx, by rw [ht2']; simpa using hpt,
          by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
  refine ⟨zeroMax1Other, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z; rw [T.coneRays_xIdx]; omega
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z; rw [T.coneRays_tIdx]; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l s hsl)) z; rw [T.coneRays_yIdx]; exact hpos (T.yRay s)
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l m hml)) z; rw [T.coneRays_yIdx]; exact hpos (T.yRay m)

/-- **Section 11.3 Helper (`zeroMax1Self`):**
    When `l` is the unique label with `1 ≤ T.β j₀ l`, `zeroMax1Self` places a valid unimodular 4D box
    at `T.baseCone l`. -/
private lemma zero_smallmax_self_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHx3 : 3 ≤ D (P.add Q) T.xRay z) (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    {j₀ : Fin 3} (hd_nn : ∀ r : Fin 3, 0 ≤ T.β j₀ r)
    (hBp_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → 1 ≤ T.xLen M j₀ + T.p j₀)
    (hq1 : 1 ≤ T.swap.p 0)
    (hfull_G : ∀ L : SmoothPolytopeD F, ∀ t x : ℝ, ∀ Y : Fin 3 → ℝ,
      0 ≤ x → x ≤ 1 → 0 ≤ t → t ≤ (T.swap.xLen L 0 : ℝ) + (T.swap.p 0 : ℝ) * x →
      (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = (T.swap.a L : ℝ) + (T.swap.b : ℝ) * t + (T.swap.c : ℝ) * x →
      ∃ pt ∈ L.toSet, DR L T.swap.xRay pt = t ∧ DR L T.swap.tRay pt = x ∧ ∀ r, DR L (T.swap.yRay r) pt = Y r)
    (hstrip : ∀ L : SmoothPolytopeD F, ∀ (t x : ℝ) (y : Fin 3 → ℝ),
      0 ≤ t → t ≤ 1 → (∀ r : Fin 3, 0 ≤ y r) →
      (∑ r : Fin 3, y r = (T.a L : ℝ) + (T.c : ℝ) * t) →
      0 ≤ x → x ≤ (T.xLen L j₀ : ℝ) + (T.p j₀ : ℝ) * t + ∑ r : Fin 3, (T.β j₀ r : ℝ) * y r →
      ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧ ∀ r : Fin 3, DR L (T.yRay r) pt = y r)
    (h22 : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ r : Fin 3,
      (2 ≤ T.xLen M r + T.p r ∧ T.purePtR M r 2 2 ∈ M.toSet) ∨
      (T.xLen M j₀ = 1 ∧ T.p j₀ = 0 ∧ T.β j₀ r = 0 ∧
        (∃ s : Fin 3, 1 ≤ T.β j₀ s) ∧
        ∀ s : Fin 3, 1 ≤ T.β j₀ s →
          ∃ pt ∈ M.toSet, DR M T.xRay pt = 2 ∧ DR M T.tRay pt = 2 ∧
            DR M (T.yRay s) pt ≤ 1 ∧ ∀ u : Fin 3, u ≠ r → u ≠ s → DR M (T.yRay u) pt = 0))
    {l : Fin 3} (hdl_pos : 1 ≤ T.β j₀ l) :
    HasBoxAt P Q z (T.baseCone l) := by
  obtain ⟨k, m, hkl, hml, hkm, _⟩ := fin3_other_two l
  let π := T.chartPerm l k m hkl hml hkm
  have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
      InP M (chartPt M (T.baseCone l) (fun idx => zeroMax1Self.pCorner S (π.symm idx))) := by
    intro M hM S
    have hzc := zeroMax1Self_corners S
    dsimp only at hzc
    change InP M (chartPt M (T.baseCone l) (fun idx => corner zeroMax1Self.p_sh zeroMax1Self.steps S (π.symm idx)))
    generalize corner zeroMax1Self.p_sh zeroMax1Self.steps S = c at hzc ⊢
    obtain ⟨hx0, hx2, ht0, ht2, hk01, hm01, hck0, hck1⟩ := hzc
    apply T.inP_baseCone_of_slice M l k m hkl hml hkm c
    let Y : Fin 3 → ℤ := fun r =>
      if r = k then c 2 else if r = m then c 3 else T.a M + T.c * c 1 - c 2 - c 3
    have hYk : Y k = c 2 := by simp [Y]
    have hYm : Y m = c 3 := by simp [Y, hkm.symm]
    have hYl : Y l = T.a M + T.c * c 1 - c 2 - c 3 := by simp [Y, hkl.symm, hml.symm]
    have haM := T.a_pos M
    have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 1 := by
      rw [fin3_sum_three hkl hml hkm, hYl, hYk, hYm]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = k ∨ r = m by omega) with rfl | rfl | rfl
      · rw [hYl]; have hc3 : c 3 ≤ 1 := by omega
        rcases hk01 with hk0 | hk1
        · rw [hk0]; nlinarith
        · have ht1 : 1 ≤ c 1 := by rcases hck1 hk1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          rw [hk1]; nlinarith
      · rw [hYk]; omega
      · rw [hYm]; omega
    by_cases hx_le1 : c 0 ≤ 1
    · -- `x ∈ {0, 1}`: `(0,0),(0,1),(1,0),(1,1),(1,2)` all satisfy `0 ≤ t ≤ C_M + q * x` → `hfull_G`!
      have ht_le_G : (c 1 : ℝ) ≤ (T.swap.xLen M 0 : ℝ) + (T.swap.p 0 : ℝ) * (c 0 : ℝ) := by
        have hC1 : 1 ≤ T.swap.xLen M 0 := T.swap.xLen_pos M 0
        have ht_if0 : c 0 = 0 → c 1 ≤ 1 := fun h0 => by
          rcases hk01 with hk0 | hk1
          · rcases hck0 hk0 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
          · rcases hck1 hk1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have h1 : c 1 ≤ T.swap.xLen M 0 + T.swap.p 0 * c 0 := by
          rcases (show c 0 = 0 ∨ c 0 = 1 by omega) with h0 | h1
          · have := ht_if0 h0; rw [h0]; nlinarith
          · rw [h1]; nlinarith
        have h1r : (c 1 : ℝ) ≤ ((T.swap.xLen M 0 + T.swap.p 0 * c 0 : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h1r; linarith
      obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hfull_G M (c 1 : ℝ) (c 0 : ℝ) (fun r => (Y r : ℝ))
        (by exact_mod_cast hx0) (by exact_mod_cast hx_le1) (by exact_mod_cast ht0) ht_le_G
        (fun r => by exact_mod_cast hY0 r) (by
          rw [T.a_swap]; change ∑ r : Fin 3, (Y r : ℝ) = (T.a M : ℝ) + (T.c : ℝ) * (c 1 : ℝ) + (T.b : ℝ) * (c 0 : ℝ)
          rw [hb0]; have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a M + T.c * c 1 : ℤ) : ℝ) := by exact_mod_cast hYsum
          push_cast at h ⊢; linarith)
      exact ⟨pt, hptM, hpx, hpt,
        by change DR M (T.swap.yRay k) pt = _; rw [hpy k, hYk],
        by change DR M (T.swap.yRay m) pt = _; rw [hpy m, hYm]⟩
    · -- `x = 2`: either `(x = 2, t = 1, y_k = 0)` (`hstrip`) or `(x = 2, t = 2, y_k = 1)` (`exists_int_of_transfer_test`)!
      have hx_eq2 : c 0 = 2 := by omega
      have hc3 : c 3 ≤ 1 := by omega
      rcases hk01 with hk0 | hk1
      · have ht1 : c 1 = 1 := by rcases hck0 hk0 with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
        have hYl1 : 1 ≤ Y l := by rw [hYl, ht1, hk0]; omega
        have hcap : (2 : ℝ) ≤ (T.xLen M j₀ : ℝ) + (T.p j₀ : ℝ) * 1 + ∑ r : Fin 3, (T.β j₀ r : ℝ) * (Y r : ℝ) := by
          have hsum_ge : 1 ≤ ∑ r : Fin 3, T.β j₀ r * Y r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
            have hrest : 0 ≤ ∑ r ∈ Finset.univ.erase l, T.β j₀ r * Y r :=
              Finset.sum_nonneg fun r _ => mul_nonneg (hd_nn r) (hY0 r)
            nlinarith
          have h2 : 2 ≤ T.xLen M j₀ + T.p j₀ + ∑ r : Fin 3, T.β j₀ r * Y r := by linarith [hBp_M M hM]
          have h2r : (2 : ℝ) ≤ ((T.xLen M j₀ + T.p j₀ + ∑ r : Fin 3, T.β j₀ r * Y r : ℤ) : ℝ) := by exact_mod_cast h2
          push_cast at h2r; linarith
        obtain ⟨pt, hptM, hpx, hpt, hpy⟩ := hstrip M 1 2 (fun r => (Y r : ℝ)) zero_le_one le_rfl
          (fun r => by exact_mod_cast hY0 r)
          (by have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a M + T.c * 1 : ℤ) : ℝ) := by rw [← ht1]; exact_mod_cast hYsum
              push_cast at h; linarith)
          (by norm_num) hcap
        exact ⟨pt, hptM, by rw [hx_eq2, hpx]; norm_num, by rw [ht1, hpt]; norm_num,
          by rw [hpy k, hYk], by rw [hpy m, hYm]⟩
      · have ht2' : c 1 = 2 := by rcases hck1 hk1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
        have hYl1 : 1 ≤ Y l := by rw [hYl, ht2', hk1]; omega
        have hYsum22 : ∑ r : Fin 3, Y r = T.a M + T.b * 2 + T.c * 2 := by rw [hYsum, ht2', hb0]; ring
        obtain ⟨pt, hptM, hpx, hpt, hpy⟩ :=
          T.exists_int_of_transfer_test M 2 2 Y hY0 hYsum22 (by omega) fun r _ => by
            rcases h22 M hM r with ⟨_, hmem⟩ | ⟨_, _, _, _, htr⟩
            · exact ⟨T.purePtR M r 2 2, hmem, T.DR_xRay_purePtR M r 2 2, T.DR_tRay_purePtR M r 2 2,
                fun u hur => by rw [T.DR_yRay_purePtR_ne M hur]; exact_mod_cast hY0 u⟩
            · obtain ⟨pt, hptM, hpx, hpt, hptl, hpto⟩ := htr l hdl_pos
              refine ⟨pt, hptM, hpx, hpt, fun u hur => ?_⟩
              by_cases hul : u = l
              · subst hul; exact hptl.trans (by exact_mod_cast hYl1)
              · rw [hpto u hur hul]; exact_mod_cast hY0 u
        exact ⟨pt, hptM, by rw [hx_eq2]; simpa using hpx, by rw [ht2']; simpa using hpt,
          by rw [hpy k, hYk], by rw [hpy m, hYm]⟩
  refine ⟨zeroMax1Self, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.xIdx l)) z; rw [T.coneRays_xIdx]; omega
  · change 2 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.tIdx l)) z; rw [T.coneRays_tIdx]; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l k hkl)) z; rw [T.coneRays_yIdx]; exact hpos (T.yRay k)
  · change 1 ≤ D (P.add Q) (F.coneRays (T.baseCone l) (T.yIdx l m hml)) z; rw [T.coneRays_yIdx]; exact hpos (T.yRay m)

/-- **Section 11.3 Main Theorem (`zero_all_ord_smallmax_box_or_split`):**
    When `b = 0`, `c ≥ 1`, `a_P = 1 ∨ a_Q = 1`, all three labels are ordinary, `H_t ≥ 3`,
    and `max_{x = 0} t = 1` on `P` or `Q`, either `Split P Q z` (when `H_x ≤ 2`) or
    `HasBoxAt P Q z (T.baseCone l)` via `zeroMax1Other` or `zeroMax1Self`! -/
theorem zero_all_ord_smallmax_box_or_split (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hno2tP : ¬ TwoPlanes4D P T.tRay) (hno2tQ : ¬ TwoPlanes4D Q T.tRay)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    (hmax_t : T.swap.MaxXAtT0EqOne P ∨ T.swap.MaxXAtT0EqOne Q)
    (l : Fin 3) :
    Split P Q z ∨ HasBoxAt P Q z (T.baseCone l) := by
  have hmax_t' : (T.swap.MaxXAtT0EqOne P ∧ ¬ TwoPlanes4D P T.swap.xRay) ∨
      (T.swap.MaxXAtT0EqOne Q ∧ ¬ TwoPlanes4D Q T.swap.xRay) := by
    rcases hmax_t with hP | hQ
    · exact Or.inl ⟨hP, hno2tP⟩
    · exact Or.inr ⟨hQ, hno2tQ⟩
  by_cases hHx3 : 3 ≤ D (P.add Q) T.xRay z
  · right
    have hpr_t := match hmax_t' with
      | Or.inl ⟨hm, h2⟩ => T.swap.smallmax_prism P hc (by change 0 ≤ T.b; omega) hm h2
      | Or.inr ⟨hm, h2⟩ => T.swap.smallmax_prism Q hc (by change 0 ≤ T.b; omega) hm h2
    obtain ⟨j₀, hd_nn, hBpP, hBpQ⟩ := T.zero_all_ord_normalize hb0 ha1 hall
    have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j₀).1
    have h22 : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ r : Fin 3,
        (2 ≤ T.xLen M r + T.p r ∧ T.purePtR M r 2 2 ∈ M.toSet) ∨
        (T.xLen M j₀ = 1 ∧ T.p j₀ = 0 ∧ T.β j₀ r = 0 ∧
          (∃ s : Fin 3, 1 ≤ T.β j₀ s) ∧
          ∀ s : Fin 3, 1 ≤ T.β j₀ s →
            ∃ pt ∈ M.toSet, DR M T.xRay pt = 2 ∧ DR M T.tRay pt = 2 ∧
              DR M (T.yRay s) pt ≤ 1 ∧ ∀ u : Fin 3, u ≠ r → u ≠ s → DR M (T.yRay u) pt = 0) := fun M hM r =>
      T.zero_smallmax_22_transfer hb0 hc ha1 hall hM
        (by rcases hM with rfl | rfl; exact hno2xP; exact hno2xQ) hd_nn
        (by rcases hM with rfl | rfl; exact hBpP; exact hBpQ) hpr_t (hstrip M) r
    have hBp_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → 1 ≤ T.xLen M j₀ + T.p j₀ := by
      rintro M (rfl | rfl); exact hBpP; exact hBpQ
    have hfull_G := hpr_t.2.2.2.2.2.2.2.1
    have hq1 : 1 ≤ T.swap.p 0 := hpr_t.2.2.2.1
    by_cases hother : (∃ s : Fin 3, s ≠ l ∧ 1 ≤ T.β j₀ s) ∨
        (∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ r : Fin 3, 2 ≤ T.xLen M r + T.p r)
    · obtain ⟨s, hsl, hs_ok⟩ : ∃ s : Fin 3, s ≠ l ∧
          (1 ≤ T.β j₀ s ∨ ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ r : Fin 3, 2 ≤ T.xLen M r + T.p r) := by
        rcases hother with ⟨s, hsl, hds⟩ | hall2
        · exact ⟨s, hsl, Or.inl hds⟩
        · obtain ⟨s, _, hsl, _, _, _⟩ := fin3_other_two l
          exact ⟨s, hsl, Or.inr hall2⟩
      exact T.zero_smallmax_other_box P Q z hb0 hc ha1 hpos hHx3 hHt3 hd_nn hBp_M hq1 hfull_G hstrip h22 hsl hs_ok
    · push Not at hother
      obtain ⟨hno_other, M_f, hMf, r_f, hrf_lt⟩ := hother
      have hdl_pos : 1 ≤ T.β j₀ l := by
        rcases h22 M_f hMf r_f with ⟨hge2, _⟩ | ⟨_, _, _, ⟨s, hds⟩, _⟩
        · omega
        · by_cases hsl : s = l
          · rwa [← hsl]
          · exact absurd hds (by have := hno_other s hsl; omega)
      exact T.zero_smallmax_self_box P Q z hb0 hc hpos hHx3 hHt3 hd_nn hBp_M hq1 hfull_G hstrip h22 hdl_pos
  · left
    exact T.swap.smallmax_split_of_Ht_le_2 P Q z hc (by change 0 ≤ T.b; omega) hz hmax_t'
      (by change D (P.add Q) T.xRay z ≤ 2; omega)

end AllOrdSmallMax

/-! ### 4. Section 11.4 — No shared label: stops in the growing direction (`zero-grow`) -/

section AllOrdGrow

/-- **Section 11.4 — Eq. `(zero-sec)` (`zero_collapse_secRay_eq_W`):**
    When `b = 0`, `c ≥ 1`, `a_P = 1 ∨ a_Q = 1`, and all three labels are ordinary, at ANY
    collapsed level-1 stop in the growing direction `t` (`T.swap.IsStop1 L j ∧ T.swap.CollapsesAt L j i hij`),
    the secondary facet `T.swap.secRay j` is necessarily the far facet `W = T.primRay j`!
    Consequently, `T.p j = -T.swap.qSec j`, `T.β j r = T.swap.ηSec j r ≥ 0` for all `r`, and
    `T.xLen M j = M.edgeLength (T.swap.wCone j) (T.swap.wTIdx j) + T.swap.qSec j * T.swap.xLen M j`
    for every polytope `M` on the fan `F`. -/
private lemma zero_collapse_secRay_eq_W (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {L : SmoothPolytopeD F} (hL : L = P ∨ L = Q)
    {j i : Fin 3} (hij : i ≠ j)
    (hstop1 : T.swap.IsStop1 L j) (hcol : T.swap.CollapsesAt L j i hij) :
    T.swap.secRay j = T.primRay j ∧
    T.swap.xLen L j = 1 ∧
    T.swap.p j = 0 ∧
    1 ≤ T.swap.qSec j ∧
    T.p j = -T.swap.qSec j ∧
    (∀ r : Fin 3, T.β j r = T.swap.ηSec j r) ∧
    (∀ r : Fin 3, 0 ≤ T.β j r) ∧
    (∀ M : SmoothPolytopeD F,
      T.xLen M j = M.edgeLength (T.swap.wCone j) (T.swap.wTIdx j) + T.swap.qSec j * T.swap.xLen M j) := by
  have hj11 : InP L (T.swap.purePt L j 1 1) := by
    have h := (T.isOrdinary_swap P Q j).mpr (hall j)
    rcases hL with rfl | rfl; exact h.1; exact h.2
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  obtain ⟨hlt1, hr11, _, hxLen1, hp0, hq1, _, _, hβ_η⟩ :=
    T.swap.collapse_geometry L (by omega) hc0 hij hj11 hstop1 hcol
  have hβnn_sw : ∀ u : Fin 3, 0 ≤ T.swap.β j u :=
    T.swap.primary_beta_nonneg hb1 hc0 (fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r))
      hL ((T.isOrdinary_swap P Q j).mpr (hall j)) (Or.inr hstop1)
  have hηnn_sw : ∀ u : Fin 3, 0 ≤ T.swap.ηSec j u := (hβ_η hb1 hβnn_sw).2
  -- Step 1: Prove `T.xLen L j + T.p j = 1` by testing `T.swap.secRay j ≥ 0` on `T.wLift L j`.
  have hj11_orig : InP L (T.purePt L j 1 1) := by rcases hL with rfl | rfl; exact (hall j).1; exact (hall j).2
  have hxp_ge1 : 1 ≤ T.xLen L j + T.p j := T.pure_end1_ge_one L hj11_orig
  have hxp_le1 : T.xLen L j + T.p j ≤ 1 := by
    obtain ⟨hwl_eq, hwl_in⟩ := T.wLift_eq_purePt L j
    have hnn := hwl_in (T.swap.secRay j)
    rw [T.swap.D_secRay_eq, hlt1, T.swap.D_primRay_eq, hxLen1, hp0] at hnn
    have hwx : D L T.swap.tRay (T.wLift L j) = T.xLen L j + T.p j := by
      change D L T.xRay (T.wLift L j) = _; rw [hwl_eq, T.D_xRay_purePt]
    have hwt : D L T.swap.xRay (T.wLift L j) = 1 := by
      change D L T.tRay (T.wLift L j) = 1; rw [hwl_eq, T.D_tRay_purePt]
    have hwy : ∀ r : Fin 3, r ≠ j → D L (T.swap.yRay r) (T.wLift L j) = 0 := fun r hrj => by
      change D L (T.yRay r) (T.wLift L j) = 0; rw [hwl_eq, T.D_yRay_purePt_ne L hrj]
    have hsum1 : ∑ r : Fin 3, T.swap.β j r * D L (T.swap.yRay r) (T.wLift L j) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [hwy r hrj, mul_zero]
    have hsum2 : ∑ r : Fin 3, T.swap.cSec0 j r * D L (T.swap.yRay r) (T.wLift L j) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [hwy r hrj, mul_zero]
    rw [hwx, hwt, hsum1, hsum2] at hnn; omega
  have hxp1 : T.xLen L j + T.p j = 1 := le_antisymm hxp_le1 hxp_ge1
  -- Step 2: Show `T.primRay j = T.swap.secRay j` via `eq_oppRay_of_tight_adj` at `(T.swap.wCone j, T.swap.wTIdx j)`.
  have hW_w : D L (T.primRay j) (L.vertex (T.swap.wCone j)) = 1 := by
    rw [T.D_primRay_eq]
    have hwx : D L T.xRay (L.vertex (T.swap.wCone j)) = 0 := by
      change D L T.swap.tRay (L.vertex (T.swap.wCone j)) = 0
      rw [← T.swap.coneRays_wTIdx j, D_tight]
    have hwt : D L T.tRay (L.vertex (T.swap.wCone j)) = 1 := by
      rw [← hxLen1]
      change D L T.swap.xRay (L.vertex (T.swap.wCone j)) = T.swap.xLen L j
      unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.swap.coneRays_xIdx j]
    have hsum : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (L.vertex (T.swap.wCone j)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · have hy0 : D L (T.yRay r) (L.vertex (T.swap.wCone j)) = 0 := by
            change D L (T.swap.yRay r) (L.vertex (T.swap.wCone j)) = 0
            rw [← T.swap.coneRays_wYIdx j r hrj, D_tight]
          rw [hy0, mul_zero]
    rw [hwx, hwt, hsum]; omega
  have hW_r : D L (T.primRay j) (L.vertex (T.swap.rCone j)) = 0 := by
    rw [hr11, T.D_primRay_eq]
    have hrx : D L T.xRay (T.swap.purePt L j 1 1) = 1 := by
      change D L T.swap.tRay _ = 1; exact T.swap.D_tRay_purePt L j 1 1
    have hrt : D L T.tRay (T.swap.purePt L j 1 1) = 1 := by
      change D L T.swap.xRay _ = 1; exact T.swap.D_xRay_purePt L j 1 1
    have hsum : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.swap.purePt L j 1 1) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · have hy0 : D L (T.yRay r) (T.swap.purePt L j 1 1) = 0 := by
            change D L (T.swap.yRay r) _ = 0; exact T.swap.D_yRay_purePt_ne L hrj 1 1
          rw [hy0, mul_zero]
    rw [hrx, hrt, hsum]; omega
  have hsec_eq : T.swap.secRay j = T.primRay j :=
    (eq_oppRay_of_tight_adj (by omega) hW_r).symm
  -- Step 3: Compare `D M (T.swap.secRay j)` and `D M (T.primRay j)` on any `M`.
  have hsec_expand : ∀ (M : SmoothPolytopeD F) (p : Fin 4 → ℤ),
      D M (T.primRay j) p =
        (M.edgeLength (T.swap.wCone j) (T.swap.wTIdx j) + T.swap.qSec j * T.swap.xLen M j) -
        D M T.xRay p - T.swap.qSec j * D M T.tRay p +
        ∑ r : Fin 3, T.swap.ηSec j r * D M (T.yRay r) p := fun M p => by
    rw [← hsec_eq, T.swap.D_secRay_eq, T.swap.D_primRay_eq, hp0]
    have hcomb : T.swap.qSec j * (∑ r : Fin 3, T.swap.β j r * D M (T.swap.yRay r) p) +
        ∑ r : Fin 3, T.swap.cSec0 j r * D M (T.swap.yRay r) p =
        ∑ r : Fin 3, T.swap.ηSec j r * D M (T.yRay r) p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      change T.swap.qSec j * (T.swap.β j r * D M (T.yRay r) p) + T.swap.cSec0 j r * D M (T.yRay r) p =
        (T.swap.qSec j * T.swap.β j r + T.swap.cSec0 j r) * D M (T.yRay r) p
      ring
    change _ = _
    have hx' : D M T.swap.tRay p = D M T.xRay p := rfl
    have ht' : D M T.swap.xRay p = D M T.tRay p := rfl
    rw [hx', ht']
    linarith
  have hxLen_M : ∀ M : SmoothPolytopeD F,
      T.xLen M j = M.edgeLength (T.swap.wCone j) (T.swap.wTIdx j) + T.swap.qSec j * T.swap.xLen M j := fun M => by
    have h1 := hsec_expand M (M.vertex (T.baseCone j))
    rw [T.D_primRay_eq] at h1
    have hbx : D M T.xRay (M.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_xIdx j, D_tight]
    have hbt : D M T.tRay (M.vertex (T.baseCone j)) = 0 := by rw [← T.coneRays_tIdx j, D_tight]
    have hsum1 : ∑ r : Fin 3, T.β j r * D M (T.yRay r) (M.vertex (T.baseCone j)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [← T.coneRays_yIdx j r hrj, D_tight, mul_zero]
    have hsum2 : ∑ r : Fin 3, T.swap.ηSec j r * D M (T.yRay r) (M.vertex (T.baseCone j)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [← T.coneRays_yIdx j r hrj, D_tight, mul_zero]
    rw [hbx, hbt, hsum1, hsum2] at h1; omega
  have hp_eq : T.p j = -T.swap.qSec j := by
    have h1 := hsec_expand L (T.purePt L j 0 1)
    rw [T.D_primRay_eq, hxLen_M L, T.D_xRay_purePt, T.D_tRay_purePt] at h1
    have hsum1 : ∑ r : Fin 3, T.β j r * D L (T.yRay r) (T.purePt L j 0 1) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [T.D_yRay_purePt_ne L hrj, mul_zero]
    have hsum2 : ∑ r : Fin 3, T.swap.ηSec j r * D L (T.yRay r) (T.purePt L j 0 1) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrj : r = j
        · subst hrj; simp
        · rw [T.D_yRay_purePt_ne L hrj, mul_zero]
    rw [hsum1, hsum2] at h1; omega
  have hβ_eq : ∀ r : Fin 3, T.β j r = T.swap.ηSec j r := fun r => by
    by_cases hrj : r = j
    · subst hrj; simp
    · let p := L.vertex (T.baseCone j) + F.edgeStep (T.baseCone j) (T.yIdx j r hrj)
      have hsl : ∀ m : Fin 4, D L (F.coneRays (T.baseCone j) m) p = if m = T.yIdx j r hrj then 1 else 0 := by
        intro m; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      have hpx : D L T.xRay p = 0 := by rw [← T.coneRays_xIdx j, hsl]; simp [T.xIdx_ne_yIdx hrj]
      have hpt : D L T.tRay p = 0 := by rw [← T.coneRays_tIdx j, hsl]; simp [T.tIdx_ne_yIdx hrj]
      have hpy : ∀ u : Fin 3, u ≠ j → D L (T.yRay u) p = if u = r then 1 else 0 := fun u huj => by
        rw [← T.coneRays_yIdx j u huj, hsl]
        by_cases hur : u = r
        · subst hur; simp
        · simp [hur, T.yIdx_ne_yIdx huj hrj hur]
      have h1 := hsec_expand L p
      rw [T.D_primRay_eq, hxLen_M L, hpx, hpt] at h1
      have hsum1 : ∑ u : Fin 3, T.β j u * D L (T.yRay u) p = T.β j r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hpy r hrj]
        simp only [↓reduceIte, mul_one]
        have hrest : ∑ u ∈ Finset.univ.erase r, T.β j u * D L (T.yRay u) p = 0 :=
          Finset.sum_eq_zero fun u hu => by
            by_cases huj : u = j
            · subst huj; simp
            · rw [hpy u huj]; simp [(Finset.mem_erase.mp hu).1]
        linarith
      have hsum2 : ∑ u : Fin 3, T.swap.ηSec j u * D L (T.yRay u) p = T.swap.ηSec j r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hpy r hrj]
        simp only [↓reduceIte, mul_one]
        have hrest : ∑ u ∈ Finset.univ.erase r, T.swap.ηSec j u * D L (T.yRay u) p = 0 :=
          Finset.sum_eq_zero fun u hu => by
            by_cases huj : u = j
            · subst huj; simp
            · rw [hpy u huj]; simp [(Finset.mem_erase.mp hu).1]
        linarith
      rw [hsum1, hsum2] at h1; omega
  exact ⟨hsec_eq, hxLen1, hp0, hq1, hp_eq, hβ_eq, fun r => by rw [hβ_eq r]; exact hηnn_sw r, hxLen_M⟩

/-- **Section 11.4 Corollary (`zero_no_collapse_of_beta_pos`):**
    If `T.β j u ≥ 1` (relative to a normalized label `j` with `∀ r, 0 ≤ T.β j r`), then `u`
    cannot collapse in the growing direction `t` on either `P` or `Q`. -/
private lemma zero_no_collapse_of_beta_pos (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j u : Fin 3} (hβju : 1 ≤ T.β j u)
    {M : SmoothPolytopeD F} (hM : M = P ∨ M = Q)
    {r : Fin 3} (hru : r ≠ u) :
    ¬ (T.swap.IsStop1 M u ∧ T.swap.CollapsesAt M u r hru) := by
  rintro ⟨hstop, hcol⟩
  have hβu_nn := (T.zero_collapse_secRay_eq_W hb0 hc hall hM hru hstop hcol).2.2.2.2.2.2.1 j
  have hshift := (T.zero_incline_far_facet hb0 ha1 j).2.2.2 u j
  rw [T.β_self] at hshift
  omega

/-- **Section 11.4 Helper (`zero_cus_secRay_k_eq_W`):**
    At a collapsed unit singleton `T.swap.IsCollapsedUnitSingleton P j i hij` (with `k` the third
    label), the secondary facet at `k` is ALSO the far facet `W = T.primRay j` (`T.swap.secRay k = T.primRay j`). -/
private lemma zero_cus_secRay_k_eq_W (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij) :
    T.swap.secRay k = T.primRay j ∧
    0 ≤ T.swap.cSec0 j k ∧
    T.β j i = T.swap.qSec j - 1 ∧
    T.β j k = T.swap.cSec0 j k := by
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  have hj11 : InP P (T.swap.purePt P j 1 1) := ((T.isOrdinary_swap P Q j).mpr (hall j)).1
  obtain ⟨hlt1, _, _, hxLen1, hp0, hq1, hc_col, hc_nc, hβ_η⟩ :=
    T.swap.collapse_geometry P (by omega) hc0 hij hj11 hcus.2.1 hcus.2.2.1
  obtain ⟨_, _, _, _, hpj_eq, hβj_eq, _, hxLen_M⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  have hβnn_sw : ∀ u : Fin 3, 0 ≤ T.swap.β j u :=
    T.swap.primary_beta_nonneg hb1 hc0 (fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r))
      (Or.inl rfl) ((T.isOrdinary_swap P Q j).mpr (hall j)) (Or.inr hcus.2.1)
  have hβjk0 : T.swap.β j k = 0 := hcus.1.1.2.2.2 k hkj hik.symm
  have hk_nc : ¬ T.swap.CollapsesAt P j k hkj := fun hcol_k => by
    have := (hβ_η hb1 hβnn_sw).1 k hkj hcol_k; omega
  have hh_nn : 0 ≤ T.swap.cSec0 j k := hc_nc k hkj hk_nc
  have hci_m1 : T.swap.cSec0 j i = -1 := hc_col i hij hcus.2.2.1
  have hβji_eq : T.β j i = T.swap.qSec j - 1 := by
    rw [hβj_eq i]; unfold ηSec; rw [hcus.2.2.2, hci_m1]; ring
  have hβjk_eq : T.β j k = T.swap.cSec0 j k := by
    rw [hβj_eq k]; unfold ηSec; rw [hβjk0]; ring
  obtain ⟨_, hprim_k, hpk_eq, hβk_eq, hAx_k⟩ :=
    T.swap.match_receivers_1 hb1 hc0 (Or.inl rfl) ((T.isOrdinary_swap P Q j).mpr (hall j))
      hkj hik.symm hcus.1
  obtain ⟨_, hxShift, hpShift, _⟩ := T.zero_incline_far_facet hb0 ha1 j
  set q := T.swap.qSec j
  set h := T.swap.cSec0 j k
  have hBP : T.xLen P j = 1 + q := by have := hxLen_M P; rw [hlt1, hxLen1] at this; omega
  -- Evaluate `W = T.primRay j` on `P.vertex (T.swap.wCone k)` and `P.vertex (T.swap.rCone k)`.
  have hwk_slacks : D P T.xRay (P.vertex (T.swap.wCone k)) = 0 ∧
      D P T.tRay (P.vertex (T.swap.wCone k)) = 1 ∧
      D P (T.yRay i) (P.vertex (T.swap.wCone k)) = 0 ∧
      D P (T.yRay j) (P.vertex (T.swap.wCone k)) = 0 ∧
      D P (T.yRay k) (P.vertex (T.swap.wCone k)) = T.a P + T.c := by
    have hx0 : D P T.xRay (P.vertex (T.swap.wCone k)) = 0 := by
      change D P T.swap.tRay _ = 0; rw [← T.swap.coneRays_wTIdx k, D_tight]
    have ht1 : D P T.tRay (P.vertex (T.swap.wCone k)) = 1 := by
      have : T.swap.xLen P k = 1 := by rw [hAx_k P, hxLen1]
      rw [← this]; change D P T.swap.xRay _ = T.swap.xLen P k
      unfold wCone xLen SmoothPolytopeD.edgeLength D; rw [T.swap.coneRays_xIdx k]
    have hi0 : D P (T.yRay i) (P.vertex (T.swap.wCone k)) = 0 := by
      change D P (T.swap.yRay i) _ = 0; rw [← T.swap.coneRays_wYIdx k i hik, D_tight]
    have hj0 : D P (T.yRay j) (P.vertex (T.swap.wCone k)) = 0 := by
      change D P (T.swap.yRay j) _ = 0; rw [← T.swap.coneRays_wYIdx k j hkj.symm, D_tight]
    have hk_eq : D P (T.yRay k) (P.vertex (T.swap.wCone k)) = T.a P + T.c := by
      have hm := T.mass_sum P (P.vertex (T.swap.wCone k))
      rw [fin3_sum_three hij hkj hik, hb0, hx0, ht1, hi0, hj0] at hm; omega
    exact ⟨hx0, ht1, hi0, hj0, hk_eq⟩
  have hW_wk : D P (T.primRay j) (P.vertex (T.swap.wCone k)) = 1 + h * (T.a P + T.c) := by
    rw [T.D_primRay_eq, hBP, hpj_eq, hwk_slacks.1, hwk_slacks.2.1,
      fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_eq,
      hwk_slacks.2.2.1, hwk_slacks.2.2.2.1, hwk_slacks.2.2.2.2]
    ring
  have hrk_slacks : D P T.xRay (P.vertex (T.swap.rCone k)) = P.edgeLength (T.swap.wCone k) (T.swap.wTIdx k) ∧
      D P T.tRay (P.vertex (T.swap.rCone k)) = 1 ∧
      D P (T.yRay i) (P.vertex (T.swap.rCone k)) = 0 ∧
      D P (T.yRay j) (P.vertex (T.swap.rCone k)) = 0 ∧
      D P (T.yRay k) (P.vertex (T.swap.rCone k)) = T.a P + T.c := by
    have hxE : D P T.xRay (P.vertex (T.swap.rCone k)) = P.edgeLength (T.swap.wCone k) (T.swap.wTIdx k) := by
      change D P T.swap.tRay (P.vertex (F.adj (T.swap.wCone k) (T.swap.wTIdx k))) = _
      unfold SmoothPolytopeD.edgeLength D; rw [T.swap.coneRays_wTIdx k]
    have hT0 : D P (T.swap.primRay j) (P.vertex (T.swap.rCone k)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone k) (T.swap.wTIdx k) (T.swap.wXIdx k) (T.swap.wXIdx_ne_wTIdx k)
      rw [T.swap.coneRays_wXIdx k, hprim_k] at hm
      rw [← hm]; exact D_tight P (T.swap.rCone k) m
    have hi0 : D P (T.yRay i) (P.vertex (T.swap.rCone k)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone k) (T.swap.wTIdx k)
        (T.swap.wYIdx k i hik) (T.swap.wTIdx_ne_wYIdx hik).symm
      rw [T.swap.coneRays_wYIdx k i hik] at hm
      change D P (T.swap.yRay i) _ = 0; rw [← hm]; exact D_tight P (T.swap.rCone k) m
    have hj0 : D P (T.yRay j) (P.vertex (T.swap.rCone k)) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.swap.wCone k) (T.swap.wTIdx k)
        (T.swap.wYIdx k j hkj.symm) (T.swap.wTIdx_ne_wYIdx hkj.symm).symm
      rw [T.swap.coneRays_wYIdx k j hkj.symm] at hm
      change D P (T.swap.yRay j) _ = 0; rw [← hm]; exact D_tight P (T.swap.rCone k) m
    have ht1 : D P T.tRay (P.vertex (T.swap.rCone k)) = 1 := by
      rw [T.swap.D_primRay_eq, hxLen1, hp0, fin3_sum_three hij hkj hik, T.swap.β_self, hcus.2.2.2, hβjk0] at hT0
      have htx : D P T.swap.xRay (P.vertex (T.swap.rCone k)) = D P T.tRay (P.vertex (T.swap.rCone k)) := rfl
      have hi0' : D P (T.swap.yRay i) (P.vertex (T.swap.rCone k)) = 0 := hi0
      rw [htx, hi0'] at hT0; omega
    have hk_eq : D P (T.yRay k) (P.vertex (T.swap.rCone k)) = T.a P + T.c := by
      have hm := T.mass_sum P (P.vertex (T.swap.rCone k))
      rw [fin3_sum_three hij hkj hik, hb0, ht1, hi0, hj0] at hm; omega
    exact ⟨hxE, ht1, hi0, hj0, hk_eq⟩
  have hW_rk : D P (T.primRay j) (P.vertex (T.swap.rCone k)) =
      1 + h * (T.a P + T.c) - P.edgeLength (T.swap.wCone k) (T.swap.wTIdx k) := by
    rw [T.D_primRay_eq, hBP, hpj_eq, hrk_slacks.1, hrk_slacks.2.1,
      fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_eq,
      hrk_slacks.2.2.1, hrk_slacks.2.2.2.1, hrk_slacks.2.2.2.2]
    ring
  have hEk_le : P.edgeLength (T.swap.wCone k) (T.swap.wTIdx k) ≤ 1 + h * (T.a P + T.c) := by
    have hnn := InP.vert P (T.swap.rCone k) (T.primRay j); rw [hW_rk] at hnn; omega
  have hEk_ge : 1 + h * (T.a P + T.c) ≤ P.edgeLength (T.swap.wCone k) (T.swap.wTIdx k) := by
    obtain ⟨hwk_eq, hwk_in⟩ := T.wLift_eq_purePt P k
    have hnn := hwk_in (T.swap.secRay k)
    rw [T.swap.D_secRay_eq, T.swap.D_primRay_eq, hAx_k P, hxLen1, hpk_eq, hp0] at hnn
    have hx_val : D P T.swap.tRay (T.wLift P k) = 1 + h * (T.a P + T.c) := by
      change D P T.xRay (T.wLift P k) = _; rw [hwk_eq, T.D_xRay_purePt, hxShift P k, hpShift k, hBP, hpj_eq, hβjk_eq]
      ring
    have ht_val : D P T.swap.xRay (T.wLift P k) = 1 := by
      change D P T.tRay (T.wLift P k) = 1; rw [hwk_eq, T.D_tRay_purePt]
    have hsum1 : ∑ r : Fin 3, T.swap.β k r * D P (T.swap.yRay r) (T.wLift P k) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrk : r = k
        · subst hrk; simp
        · change _ * D P (T.yRay r) (T.wLift P k) = 0; rw [hwk_eq, T.D_yRay_purePt_ne P hrk, mul_zero]
    have hsum2 : ∑ r : Fin 3, T.swap.cSec0 k r * D P (T.swap.yRay r) (T.wLift P k) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        by_cases hrk : r = k
        · subst hrk; simp
        · change _ * D P (T.yRay r) (T.wLift P k) = 0; rw [hwk_eq, T.D_yRay_purePt_ne P hrk, mul_zero]
    rw [hx_val, ht_val, hsum1, hsum2] at hnn; omega
  have hEk_eq : P.edgeLength (T.swap.wCone k) (T.swap.wTIdx k) = 1 + h * (T.a P + T.c) :=
    le_antisymm hEk_le hEk_ge
  have hW_wk_pos : 0 < D P (T.primRay j) (P.vertex (T.swap.wCone k)) := by
    rw [hW_wk]; have := T.a_pos P; nlinarith
  have hW_rk_zero : D P (T.primRay j) (P.vertex (T.swap.rCone k)) = 0 := by
    rw [hW_rk, hEk_eq]; ring
  have hsec_k_eq : T.swap.secRay k = T.primRay j :=
    (eq_oppRay_of_tight_adj hW_wk_pos hW_rk_zero).symm
  exact ⟨hsec_k_eq, hh_nn, hβji_eq, hβjk_eq⟩

/-- **Section 11.4 Helper (`zero_cus_lifted_j`):**
    At a collapsed unit singleton `T = A_L - t + y_i` (`A_P = 1`), extracts the 4 lifted cube
    vertices on `y_i = yi ∈ {0, 1}` with `y_k = 0` from `{baseCone j, wCone j, swap.wCone j, swap.rCone j}`. -/
private lemma zero_cus_lifted_j (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (M : SmoothPolytopeD F) (yi : ℤ) (hyi : yi = 0 ∨ yi = 1) :
    (∃ pt ∈ M.toSet, DR M T.xRay pt = 0 ∧ DR M T.tRay pt = 0 ∧
      DR M (T.yRay i) pt = (yi : ℝ) ∧ DR M (T.yRay k) pt = 0) ∧
    (∃ pt ∈ M.toSet, DR M T.xRay pt = (T.xLen M j : ℝ) + ((T.swap.qSec j : ℝ) - 1) * (yi : ℝ) ∧
      DR M T.tRay pt = 0 ∧ DR M (T.yRay i) pt = (yi : ℝ) ∧ DR M (T.yRay k) pt = 0) ∧
    (∃ pt ∈ M.toSet, DR M T.xRay pt = 0 ∧ DR M T.tRay pt = (T.swap.xLen M j : ℝ) + (yi : ℝ) ∧
      DR M (T.yRay i) pt = (yi : ℝ) ∧ DR M (T.yRay k) pt = 0) ∧
    (∃ pt ∈ M.toSet,
      DR M T.xRay pt = (T.xLen M j : ℝ) - (T.swap.qSec j : ℝ) * ((T.swap.xLen M j : ℝ) + (yi : ℝ)) +
        ((T.swap.qSec j : ℝ) - 1) * (yi : ℝ) ∧
      DR M T.tRay pt = (T.swap.xLen M j : ℝ) + (yi : ℝ) ∧
      DR M (T.yRay i) pt = (yi : ℝ) ∧ DR M (T.yRay k) pt = 0) := by
  obtain ⟨hsec_j, _, hpj_sw0, _, hpj_eq, _, _, _⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  obtain ⟨_, _, hβji_eq, hβjk_eq⟩ :=
    T.zero_cus_secRay_k_eq_W hb0 hc ha1 hall hij hkj hik hcus
  have hβji_sw1 : T.swap.β j i = 1 := hcus.2.2.2
  have hβjk_sw0 : T.swap.β j k = 0 := hcus.1.1.2.2.2 k hkj hik.symm
  have hyi_ne_W : T.yRay i ≠ T.primRay j := fun e =>
    oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j i hij)
      (by rw [T.coneRays_yIdx j i hij, e]; rfl)
  have hyi_ne_T : T.yRay i ≠ T.swap.primRay j := fun e =>
    oppRay_ne_coneRays F (T.swap.baseCone j) (T.swap.xIdx j) (T.swap.yIdx j i hij)
      (by rw [T.swap.coneRays_yIdx j i hij]; exact e)
  have hW_DR : ∀ pt : Fin 4 → ℝ,
      DR M (T.primRay j) pt = (T.xLen M j : ℝ) - DR M T.xRay pt - (T.swap.qSec j : ℝ) * DR M T.tRay pt +
        ((T.swap.qSec j : ℝ) - 1) * DR M (T.yRay i) pt + (T.swap.cSec0 j k : ℝ) * DR M (T.yRay k) pt := fun pt => by
    rw [T.DR_primRay_eq, hpj_eq, fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_eq]
    push_cast; ring
  have hT_DR : ∀ pt : Fin 4 → ℝ,
      DR M (T.swap.primRay j) pt = (T.swap.xLen M j : ℝ) - DR M T.tRay pt + DR M (T.yRay i) pt := fun pt => by
    rw [T.swap.DR_primRay_eq, hpj_sw0, fin3_sum_three hij hkj hik,
      T.swap.β_self, hcus.2.2.2, hβjk_sw0]
    change _ = (T.swap.xLen M j : ℝ) - DR M T.swap.xRay pt + DR M (T.swap.yRay i) pt
    push_cast; ring
  have hlift : ∀ (σ : F.ConeIdx) (m_i : Fin 4), F.coneRays σ m_i = T.yRay i →
      ∃ pt ∈ M.toSet, DR M (T.yRay i) pt = (yi : ℝ) ∧
        ∀ m : Fin 4, m ≠ m_i → DR M (F.coneRays σ m) pt = 0 := by
    intro σ m_i hmi
    rcases hyi with h0 | h1
    · refine ⟨toReal (M.vertex σ), inP_iff.mp (InP.vert M σ), ?_, fun m _ => DR_tight M σ m⟩
      rw [h0, ← hmi]; simp
    · let p := M.vertex σ + F.edgeStep σ m_i
      have hsl : ∀ m : Fin 4, DR M (F.coneRays σ m) (toReal p) = if m = m_i then 1 else 0 := fun m => by
        rw [DR_toReal]; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      refine ⟨toReal p, M.first_step_mem σ m_i, ?_, fun m hm => by rw [hsl m]; simp [hm]⟩
      rw [h1, ← hmi, hsl m_i]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨pt, hM, hi, hrest⟩ := hlift (T.baseCone j) (T.yIdx j i hij) (T.coneRays_yIdx j i hij)
    exact ⟨pt, hM, by rw [← T.coneRays_xIdx j]; exact hrest _ (T.xIdx_ne_yIdx hij),
      by rw [← T.coneRays_tIdx j]; exact hrest _ (T.tIdx_ne_yIdx hij), hi,
      by rw [← T.coneRays_yIdx j k hkj]; exact hrest _ (T.yIdx_ne_yIdx hkj hij hik.symm)⟩
  · obtain ⟨pt, hM, hi, hrest⟩ := hlift (T.wCone j) (T.wYIdx j i hij) (T.coneRays_wYIdx j i hij)
    have hW0 : DR M (T.primRay j) pt = 0 := by rw [← T.coneRays_wXIdx j]; exact hrest _ (T.wXIdx_ne_wYIdx hij)
    have ht0' : DR M T.tRay pt = 0 := by rw [← T.coneRays_wTIdx j]; exact hrest _ (T.wTIdx_ne_wYIdx hij)
    have hk0' : DR M (T.yRay k) pt = 0 := by
      rw [← T.coneRays_wYIdx j k hkj]; exact hrest _ (T.wYIdx_ne_wYIdx hkj hij hik.symm)
    exact ⟨pt, hM, by have := hW_DR pt; rw [hW0, ht0', hi, hk0'] at this; linarith, ht0', hi, hk0'⟩
  · obtain ⟨pt, hM, hi, hrest⟩ :=
      hlift (T.swap.wCone j) (T.swap.wYIdx j i hij) (T.swap.coneRays_wYIdx j i hij)
    have hx0' : DR M T.xRay pt = 0 := by
      change DR M T.swap.tRay pt = 0; rw [← T.swap.coneRays_wTIdx j]; exact hrest _ (T.swap.wTIdx_ne_wYIdx hij)
    have hT0 : DR M (T.swap.primRay j) pt = 0 := by
      rw [← T.swap.coneRays_wXIdx j]; exact hrest _ (T.swap.wXIdx_ne_wYIdx hij)
    have hk0' : DR M (T.yRay k) pt = 0 := by
      change DR M (T.swap.yRay k) pt = 0; rw [← T.swap.coneRays_wYIdx j k hkj]
      exact hrest _ (T.swap.wYIdx_ne_wYIdx hkj hij hik.symm)
    exact ⟨pt, hM, hx0', by have := hT_DR pt; rw [hT0, hi] at this; linarith, hi, hk0'⟩
  · obtain ⟨mi, hmi⟩ := F.adj_shares (T.swap.wCone j) (T.swap.wTIdx j)
      (T.swap.wYIdx j i hij) (T.swap.wTIdx_ne_wYIdx hij).symm
    rw [T.swap.coneRays_wYIdx j i hij] at hmi
    obtain ⟨mT, hmT⟩ := F.adj_shares (T.swap.wCone j) (T.swap.wTIdx j)
      (T.swap.wXIdx j) (T.swap.wXIdx_ne_wTIdx j)
    rw [T.swap.coneRays_wXIdx j] at hmT
    obtain ⟨mk, hmk⟩ := F.adj_shares (T.swap.wCone j) (T.swap.wTIdx j)
      (T.swap.wYIdx j k hkj) (T.swap.wTIdx_ne_wYIdx hkj).symm
    rw [T.swap.coneRays_wYIdx j k hkj] at hmk
    obtain ⟨pt, hM, hi, hrest⟩ := hlift (T.swap.rCone j) mi hmi
    have hT0 : DR M (T.swap.primRay j) pt = 0 := by
      rw [← hmT]; exact hrest mT fun e => hyi_ne_T (hmi.symm.trans (e ▸ hmT))
    have hW0 : DR M (T.primRay j) pt = 0 := by
      rw [← hsec_j]
      change DR M (F.coneRays (T.swap.rCone j) (oppIdx F (T.swap.wCone j) (T.swap.wTIdx j))) pt = 0
      exact hrest _ fun e => hyi_ne_W (hmi.symm.trans (by rw [← e]; exact hsec_j))
    have hk0' : DR M (T.yRay k) pt = 0 := by
      change DR M (T.swap.yRay k) pt = 0
      rw [← hmk]; exact hrest mk fun e => hik (T.yRay_injective (hmi.symm.trans (e ▸ hmk)))
    have ht' : DR M T.tRay pt = (T.swap.xLen M j : ℝ) + (yi : ℝ) := by
      have := hT_DR pt; rw [hT0, hi] at this; linarith
    exact ⟨pt, hM, by have := hW_DR pt; rw [hW0, ht', hi, hk0'] at this; linarith, ht', hi, hk0'⟩

/-- **Section 11.4 Helper (`zero_cus_lifted_k`):**
    At a collapsed unit singleton `T = A_L - t + y_i` (`A_P = 1`), extracts the 4 lifted cube
    vertices on `y_i = yi ∈ {0, 1}` with `y_j = 0` from `{baseCone k, wCone k, swap.wCone k, swap.rCone k}`. -/
private lemma zero_cus_lifted_k (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (M : SmoothPolytopeD F) (yi : ℤ) (hyi : yi = 0 ∨ yi = 1) :
    (∃ pt ∈ M.toSet, DR M T.xRay pt = 0 ∧ DR M T.tRay pt = 0 ∧
      DR M (T.yRay i) pt = (yi : ℝ) ∧ DR M (T.yRay k) pt = (T.a M : ℝ) - (yi : ℝ)) ∧
    (∃ pt ∈ M.toSet,
      DR M T.xRay pt = (T.xLen M j : ℝ) + ((T.swap.qSec j : ℝ) - 1) * (yi : ℝ) +
        (T.swap.cSec0 j k : ℝ) * ((T.a M : ℝ) - (yi : ℝ)) ∧
      DR M T.tRay pt = 0 ∧ DR M (T.yRay i) pt = (yi : ℝ) ∧
      DR M (T.yRay k) pt = (T.a M : ℝ) - (yi : ℝ)) ∧
    (∃ pt ∈ M.toSet, DR M T.xRay pt = 0 ∧ DR M T.tRay pt = (T.swap.xLen M j : ℝ) + (yi : ℝ) ∧
      DR M (T.yRay i) pt = (yi : ℝ) ∧
      DR M (T.yRay k) pt = (T.a M : ℝ) + (T.c : ℝ) * ((T.swap.xLen M j : ℝ) + (yi : ℝ)) - (yi : ℝ)) ∧
    (∃ pt ∈ M.toSet,
      DR M T.xRay pt = (T.xLen M j : ℝ) - (T.swap.qSec j : ℝ) * ((T.swap.xLen M j : ℝ) + (yi : ℝ)) +
        ((T.swap.qSec j : ℝ) - 1) * (yi : ℝ) +
        (T.swap.cSec0 j k : ℝ) * ((T.a M : ℝ) + (T.c : ℝ) * ((T.swap.xLen M j : ℝ) + (yi : ℝ)) - (yi : ℝ)) ∧
      DR M T.tRay pt = (T.swap.xLen M j : ℝ) + (yi : ℝ) ∧ DR M (T.yRay i) pt = (yi : ℝ) ∧
      DR M (T.yRay k) pt = (T.a M : ℝ) + (T.c : ℝ) * ((T.swap.xLen M j : ℝ) + (yi : ℝ)) - (yi : ℝ)) := by
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  obtain ⟨_, _, hpj_sw0, _, hpj_eq, _, _, _⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  obtain ⟨hsec_k, _, hβji_eq, hβjk_eq⟩ :=
    T.zero_cus_secRay_k_eq_W hb0 hc ha1 hall hij hkj hik hcus
  obtain ⟨_, hprim_k, _, _, _⟩ :=
    T.swap.match_receivers_1 hb1 hc0 (Or.inl rfl) ((T.isOrdinary_swap P Q j).mpr (hall j))
      hkj hik.symm hcus.1
  have hprim_orig_k : T.primRay k = T.primRay j := (T.zero_incline_far_facet hb0 ha1 j).1 k
  have hβji_sw1 : T.swap.β j i = 1 := hcus.2.2.2
  have hβjk_sw0 : T.swap.β j k = 0 := hcus.1.1.2.2.2 k hkj hik.symm
  have hyi_ne_W : T.yRay i ≠ T.primRay j := fun e =>
    oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j i hij)
      (by rw [T.coneRays_yIdx j i hij, e]; rfl)
  have hyi_ne_T : T.yRay i ≠ T.swap.primRay j := fun e =>
    oppRay_ne_coneRays F (T.swap.baseCone j) (T.swap.xIdx j) (T.swap.yIdx j i hij)
      (by rw [T.swap.coneRays_yIdx j i hij]; exact e)
  have hW_DR : ∀ pt : Fin 4 → ℝ,
      DR M (T.primRay j) pt = (T.xLen M j : ℝ) - DR M T.xRay pt - (T.swap.qSec j : ℝ) * DR M T.tRay pt +
        ((T.swap.qSec j : ℝ) - 1) * DR M (T.yRay i) pt + (T.swap.cSec0 j k : ℝ) * DR M (T.yRay k) pt := fun pt => by
    rw [T.DR_primRay_eq, hpj_eq, fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_eq]
    push_cast; ring
  have hT_DR : ∀ pt : Fin 4 → ℝ,
      DR M (T.swap.primRay j) pt = (T.swap.xLen M j : ℝ) - DR M T.tRay pt + DR M (T.yRay i) pt := fun pt => by
    rw [T.swap.DR_primRay_eq, hpj_sw0, fin3_sum_three hij hkj hik,
      T.swap.β_self, hcus.2.2.2, hβjk_sw0]
    change _ = (T.swap.xLen M j : ℝ) - DR M T.swap.xRay pt + DR M (T.swap.yRay i) pt
    push_cast; ring
  have hmass_DR : ∀ pt : Fin 4 → ℝ,
      DR M (T.yRay j) pt + DR M (T.yRay i) pt + DR M (T.yRay k) pt =
        (T.a M : ℝ) + (T.c : ℝ) * DR M T.tRay pt := fun pt => by
    have hm := T.mass_sum_real M pt
    rw [fin3_sum_three hij hkj hik, hb0] at hm; push_cast at hm; linarith
  have hlift : ∀ (σ : F.ConeIdx) (m_i : Fin 4), F.coneRays σ m_i = T.yRay i →
      ∃ pt ∈ M.toSet, DR M (T.yRay i) pt = (yi : ℝ) ∧
        ∀ m : Fin 4, m ≠ m_i → DR M (F.coneRays σ m) pt = 0 := by
    intro σ m_i hmi
    rcases hyi with h0 | h1
    · refine ⟨toReal (M.vertex σ), inP_iff.mp (InP.vert M σ), ?_, fun m _ => DR_tight M σ m⟩
      rw [h0, ← hmi]; simp
    · let p := M.vertex σ + F.edgeStep σ m_i
      have hsl : ∀ m : Fin 4, DR M (F.coneRays σ m) (toReal p) = if m = m_i then 1 else 0 := fun m => by
        rw [DR_toReal]; dsimp only [p]; rw [D_add, D_tight]; dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> simp
      refine ⟨toReal p, M.first_step_mem σ m_i, ?_, fun m hm => by rw [hsl m]; simp [hm]⟩
      rw [h1, ← hmi, hsl m_i]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨pt, hM, hi, hrest⟩ := hlift (T.baseCone k) (T.yIdx k i hik) (T.coneRays_yIdx k i hik)
    have hx0' : DR M T.xRay pt = 0 := by rw [← T.coneRays_xIdx k]; exact hrest _ (T.xIdx_ne_yIdx hik)
    have ht0' : DR M T.tRay pt = 0 := by rw [← T.coneRays_tIdx k]; exact hrest _ (T.tIdx_ne_yIdx hik)
    have hj0' : DR M (T.yRay j) pt = 0 := by
      rw [← T.coneRays_yIdx k j hkj.symm]; exact hrest _ (T.yIdx_ne_yIdx hkj.symm hik hij.symm)
    exact ⟨pt, hM, hx0', ht0', hi, by have := hmass_DR pt; rw [hj0', hi, ht0'] at this; linarith⟩
  · obtain ⟨pt, hM, hi, hrest⟩ := hlift (T.wCone k) (T.wYIdx k i hik) (T.coneRays_wYIdx k i hik)
    have hW0 : DR M (T.primRay j) pt = 0 := by
      rw [← hprim_orig_k, ← T.coneRays_wXIdx k]; exact hrest _ (T.wXIdx_ne_wYIdx hik)
    have ht0' : DR M T.tRay pt = 0 := by rw [← T.coneRays_wTIdx k]; exact hrest _ (T.wTIdx_ne_wYIdx hik)
    have hj0' : DR M (T.yRay j) pt = 0 := by
      rw [← T.coneRays_wYIdx k j hkj.symm]; exact hrest _ (T.wYIdx_ne_wYIdx hkj.symm hik hij.symm)
    have hk' : DR M (T.yRay k) pt = (T.a M : ℝ) - (yi : ℝ) := by
      have := hmass_DR pt; rw [hj0', hi, ht0'] at this; linarith
    exact ⟨pt, hM, by have := hW_DR pt; rw [hW0, ht0', hi, hk'] at this; linarith, ht0', hi, hk'⟩
  · obtain ⟨pt, hM, hi, hrest⟩ :=
      hlift (T.swap.wCone k) (T.swap.wYIdx k i hik) (T.swap.coneRays_wYIdx k i hik)
    have hx0' : DR M T.xRay pt = 0 := by
      change DR M T.swap.tRay pt = 0; rw [← T.swap.coneRays_wTIdx k]; exact hrest _ (T.swap.wTIdx_ne_wYIdx hik)
    have hT0 : DR M (T.swap.primRay j) pt = 0 := by
      rw [← hprim_k, ← T.swap.coneRays_wXIdx k]; exact hrest _ (T.swap.wXIdx_ne_wYIdx hik)
    have hj0' : DR M (T.yRay j) pt = 0 := by
      change DR M (T.swap.yRay j) pt = 0; rw [← T.swap.coneRays_wYIdx k j hkj.symm]
      exact hrest _ (T.swap.wYIdx_ne_wYIdx hkj.symm hik hij.symm)
    have ht' : DR M T.tRay pt = (T.swap.xLen M j : ℝ) + (yi : ℝ) := by
      have := hT_DR pt; rw [hT0, hi] at this; linarith
    exact ⟨pt, hM, hx0', ht', hi, by have := hmass_DR pt; rw [hj0', hi, ht'] at this; linarith⟩
  · obtain ⟨mi, hmi⟩ := F.adj_shares (T.swap.wCone k) (T.swap.wTIdx k)
      (T.swap.wYIdx k i hik) (T.swap.wTIdx_ne_wYIdx hik).symm
    rw [T.swap.coneRays_wYIdx k i hik] at hmi
    obtain ⟨mT, hmT⟩ := F.adj_shares (T.swap.wCone k) (T.swap.wTIdx k)
      (T.swap.wXIdx k) (T.swap.wXIdx_ne_wTIdx k)
    rw [T.swap.coneRays_wXIdx k, hprim_k] at hmT
    obtain ⟨mj, hmj⟩ := F.adj_shares (T.swap.wCone k) (T.swap.wTIdx k)
      (T.swap.wYIdx k j hkj.symm) (T.swap.wTIdx_ne_wYIdx hkj.symm).symm
    rw [T.swap.coneRays_wYIdx k j hkj.symm] at hmj
    obtain ⟨pt, hM, hi, hrest⟩ := hlift (T.swap.rCone k) mi hmi
    have hT0 : DR M (T.swap.primRay j) pt = 0 := by
      rw [← hmT]; exact hrest mT fun e => hyi_ne_T (hmi.symm.trans (e ▸ hmT))
    have hW0 : DR M (T.primRay j) pt = 0 := by
      rw [← hsec_k]
      change DR M (F.coneRays (T.swap.rCone k) (oppIdx F (T.swap.wCone k) (T.swap.wTIdx k))) pt = 0
      exact hrest _ fun e => hyi_ne_W (hmi.symm.trans (by rw [← e]; exact hsec_k))
    have hj0' : DR M (T.yRay j) pt = 0 := by
      change DR M (T.swap.yRay j) pt = 0
      rw [← hmj]; exact hrest mj fun e => hij (T.yRay_injective (hmi.symm.trans (e ▸ hmj)))
    have ht' : DR M T.tRay pt = (T.swap.xLen M j : ℝ) + (yi : ℝ) := by
      have := hT_DR pt; rw [hT0, hi] at this; linarith
    have hk' : DR M (T.yRay k) pt = (T.a M : ℝ) + (T.c : ℝ) * ((T.swap.xLen M j : ℝ) + (yi : ℝ)) - (yi : ℝ) := by
      have := hmass_DR pt; rw [hj0', hi, ht'] at this; linarith
    exact ⟨pt, hM, by have := hW_DR pt; rw [hW0, ht', hi, hk'] at this; linarith, ht', hi, hk'⟩

/-- **Section 11.4 Helper (`zero_cus_cube_slab`):**
    Interpolates the 8 lifted cube vertices from `zero_cus_lifted_j` and `zero_cus_lifted_k` in
    `(t, y_k, x)` to obtain the full combinatorial-cube description of `M ∩ {y_i ∈ {0, 1}}`. -/
private lemma zero_cus_cube_slab (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (M : SmoothPolytopeD F) (yi t yk x : ℤ)
    (hyi : yi = 0 ∨ yi = 1)
    (ht0 : 0 ≤ t) (ht_le : t ≤ T.swap.xLen M j + yi)
    (hyk0 : 0 ≤ yk) (hyk_le : yk ≤ T.a M + T.c * t - yi)
    (hx0 : 0 ≤ x)
    (hx_le : x ≤ T.xLen M j - T.swap.qSec j * t + (T.swap.qSec j - 1) * yi + T.swap.cSec0 j k * yk) :
    ∃ pt ∈ M.toSet, DR M T.xRay pt = (x : ℝ) ∧ DR M T.tRay pt = (t : ℝ) ∧
      DR M (T.yRay i) pt = (yi : ℝ) ∧ DR M (T.yRay k) pt = (yk : ℝ) := by
  set q := T.swap.qSec j
  set h := T.swap.cSec0 j k
  set A_M := T.swap.xLen M j
  set B_M := T.xLen M j
  have hAM1 : 1 ≤ A_M := T.swap.xLen_pos M j
  obtain ⟨⟨p00, hp00M, hp00x, hp00t, hp00i, hp00k⟩,
          ⟨p01, hp01M, hp01x, hp01t, hp01i, hp01k⟩,
          ⟨p10, hp10M, hp10x, hp10t, hp10i, hp10k⟩,
          ⟨p11, hp11M, hp11x, hp11t, hp11i, hp11k⟩⟩ :=
    T.zero_cus_lifted_j hb0 hc ha1 hall hij hkj hik hcus M yi hyi
  obtain ⟨⟨p20, hp20M, hp20x, hp20t, hp20i, hp20k⟩,
          ⟨p21, hp21M, hp21x, hp21t, hp21i, hp21k⟩,
          ⟨p30, hp30M, hp30x, hp30t, hp30i, hp30k⟩,
          ⟨p31, hp31M, hp31x, hp31t, hp31i, hp31k⟩⟩ :=
    T.zero_cus_lifted_k hb0 hc ha1 hall hij hkj hik hcus M yi hyi
  -- Step 1: Interpolate in `t`.
  have hAt_pos : (0 : ℝ) < (A_M : ℝ) + (yi : ℝ) := by
    have : (0 : ℤ) < A_M + yi := by omega
    have h1 : (0 : ℝ) < ((A_M + yi : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h1; exact h1
  let α : ℝ := (t : ℝ) / ((A_M : ℝ) + (yi : ℝ))
  have hα0 : 0 ≤ α := div_nonneg (by exact_mod_cast ht0) (le_of_lt hAt_pos)
  have hα1 : 0 ≤ 1 - α := by
    have hle : (t : ℝ) ≤ (A_M : ℝ) + (yi : ℝ) := by
      have h1 : (t : ℝ) ≤ ((A_M + yi : ℤ) : ℝ) := by exact_mod_cast ht_le
      push_cast at h1; exact h1
    have : α ≤ 1 := (div_le_one hAt_pos).mpr hle
    linarith
  have hα_mul : α * ((A_M : ℝ) + (yi : ℝ)) = (t : ℝ) := div_mul_cancel₀ _ (ne_of_gt hAt_pos)
  let q00 := (1 - α) • p00 + α • p10
  let q01 := (1 - α) • p01 + α • p11
  let q10 := (1 - α) • p20 + α • p30
  let q11 := (1 - α) • p21 + α • p31
  have hq00M : q00 ∈ M.toSet := M.convex_toSet hp00M hp10M hα1 hα0 (by ring)
  have hq01M : q01 ∈ M.toSet := M.convex_toSet hp01M hp11M hα1 hα0 (by ring)
  have hq10M : q10 ∈ M.toSet := M.convex_toSet hp20M hp30M hα1 hα0 (by ring)
  have hq11M : q11 ∈ M.toSet := M.convex_toSet hp21M hp31M hα1 hα0 (by ring)
  set Ymax : ℝ := (T.a M : ℝ) + (T.c : ℝ) * (t : ℝ) - (yi : ℝ)
  have hq00 : DR M T.xRay q00 = 0 ∧ DR M T.tRay q00 = (t : ℝ) ∧
      DR M (T.yRay i) q00 = (yi : ℝ) ∧ DR M (T.yRay k) q00 = 0 :=
    ⟨by rw [DR_convex_comb M _ (by ring), hp00x, hp10x]; ring,
     by rw [DR_convex_comb M _ (by ring), hp00t, hp10t]; linear_combination hα_mul,
     by rw [DR_convex_comb M _ (by ring), hp00i, hp10i]; ring,
     by rw [DR_convex_comb M _ (by ring), hp00k, hp10k]; ring⟩
  have hq01 : DR M T.xRay q01 = (B_M : ℝ) - (q : ℝ) * (t : ℝ) + ((q : ℝ) - 1) * (yi : ℝ) ∧
      DR M T.tRay q01 = (t : ℝ) ∧ DR M (T.yRay i) q01 = (yi : ℝ) ∧ DR M (T.yRay k) q01 = 0 :=
    ⟨by rw [DR_convex_comb M _ (by ring), hp01x, hp11x]; linear_combination -(q : ℝ) * hα_mul,
     by rw [DR_convex_comb M _ (by ring), hp01t, hp11t]; linear_combination hα_mul,
     by rw [DR_convex_comb M _ (by ring), hp01i, hp11i]; ring,
     by rw [DR_convex_comb M _ (by ring), hp01k, hp11k]; ring⟩
  have hq10 : DR M T.xRay q10 = 0 ∧ DR M T.tRay q10 = (t : ℝ) ∧
      DR M (T.yRay i) q10 = (yi : ℝ) ∧ DR M (T.yRay k) q10 = Ymax :=
    ⟨by rw [DR_convex_comb M _ (by ring), hp20x, hp30x]; ring,
     by rw [DR_convex_comb M _ (by ring), hp20t, hp30t]; linear_combination hα_mul,
     by rw [DR_convex_comb M _ (by ring), hp20i, hp30i]; ring,
     by rw [DR_convex_comb M _ (by ring), hp20k, hp30k]; dsimp only [Ymax]; linear_combination (T.c : ℝ) * hα_mul⟩
  have hq11 : DR M T.xRay q11 = (B_M : ℝ) - (q : ℝ) * (t : ℝ) + ((q : ℝ) - 1) * (yi : ℝ) + (h : ℝ) * Ymax ∧
      DR M T.tRay q11 = (t : ℝ) ∧ DR M (T.yRay i) q11 = (yi : ℝ) ∧ DR M (T.yRay k) q11 = Ymax :=
    ⟨by rw [DR_convex_comb M _ (by ring), hp21x, hp31x]; dsimp only [Ymax]
        linear_combination (-(q : ℝ) + (h : ℝ) * (T.c : ℝ)) * hα_mul,
     by rw [DR_convex_comb M _ (by ring), hp21t, hp31t]; linear_combination hα_mul,
     by rw [DR_convex_comb M _ (by ring), hp21i, hp31i]; ring,
     by rw [DR_convex_comb M _ (by ring), hp21k, hp31k]; dsimp only [Ymax]; linear_combination (T.c : ℝ) * hα_mul⟩
  -- Step 2: Interpolate in `y_k`.
  obtain ⟨r0, r1, hr0M, hr1M, hr0x, hr0t, hr0i, hr0k, hr1x, hr1t, hr1i, hr1k⟩ :
      ∃ r0 r1 : Fin 4 → ℝ, r0 ∈ M.toSet ∧ r1 ∈ M.toSet ∧
        DR M T.xRay r0 = 0 ∧ DR M T.tRay r0 = (t : ℝ) ∧
        DR M (T.yRay i) r0 = (yi : ℝ) ∧ DR M (T.yRay k) r0 = (yk : ℝ) ∧
        DR M T.xRay r1 = (B_M : ℝ) - (q : ℝ) * (t : ℝ) + ((q : ℝ) - 1) * (yi : ℝ) + (h : ℝ) * (yk : ℝ) ∧
        DR M T.tRay r1 = (t : ℝ) ∧ DR M (T.yRay i) r1 = (yi : ℝ) ∧ DR M (T.yRay k) r1 = (yk : ℝ) := by
    by_cases hY0 : T.a M + T.c * t - yi = 0
    · have hyk_eq0 : yk = 0 := by omega
      exact ⟨q00, q01, hq00M, hq01M, hq00.1, hq00.2.1, hq00.2.2.1,
        by rw [hq00.2.2.2, hyk_eq0]; simp, by rw [hq01.1, hyk_eq0]; simp, hq01.2.1, hq01.2.2.1,
        by rw [hq01.2.2.2, hyk_eq0]; simp⟩
    · have hY_pos : 0 < Ymax := by
        have : (0 : ℤ) < T.a M + T.c * t - yi := by omega
        have h1 : (0 : ℝ) < ((T.a M + T.c * t - yi : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at h1; exact h1
      let β : ℝ := (yk : ℝ) / Ymax
      have hβ0 : 0 ≤ β := div_nonneg (by exact_mod_cast hyk0) (le_of_lt hY_pos)
      have hβ1 : 0 ≤ 1 - β := by
        have hle : (yk : ℝ) ≤ Ymax := by
          have h1 : (yk : ℝ) ≤ ((T.a M + T.c * t - yi : ℤ) : ℝ) := by exact_mod_cast hyk_le
          push_cast at h1; exact h1
        have : β ≤ 1 := (div_le_one hY_pos).mpr hle
        linarith
      have hβ_mul : β * Ymax = (yk : ℝ) := div_mul_cancel₀ _ (ne_of_gt hY_pos)
      exact ⟨(1 - β) • q00 + β • q10, (1 - β) • q01 + β • q11,
        M.convex_toSet hq00M hq10M hβ1 hβ0 (by ring),
        M.convex_toSet hq01M hq11M hβ1 hβ0 (by ring),
        by rw [DR_convex_comb M _ (by ring), hq00.1, hq10.1]; ring,
        by rw [DR_convex_comb M _ (by ring), hq00.2.1, hq10.2.1]; ring,
        by rw [DR_convex_comb M _ (by ring), hq00.2.2.1, hq10.2.2.1]; ring,
        by rw [DR_convex_comb M _ (by ring), hq00.2.2.2, hq10.2.2.2]; linear_combination hβ_mul,
        by rw [DR_convex_comb M _ (by ring), hq01.1, hq11.1]; linear_combination (h : ℝ) * hβ_mul,
        by rw [DR_convex_comb M _ (by ring), hq01.2.1, hq11.2.1]; ring,
        by rw [DR_convex_comb M _ (by ring), hq01.2.2.1, hq11.2.2.1]; ring,
        by rw [DR_convex_comb M _ (by ring), hq01.2.2.2, hq11.2.2.2]; linear_combination hβ_mul⟩
  -- Step 3: Interpolate in `x`.
  set U : ℝ := (B_M : ℝ) - (q : ℝ) * (t : ℝ) + ((q : ℝ) - 1) * (yi : ℝ) + (h : ℝ) * (yk : ℝ)
  by_cases hU0 : T.xLen M j - q * t + (q - 1) * yi + h * yk = 0
  · have hx_eq0 : x = 0 := by omega
    exact ⟨r0, hr0M, by rw [hr0x, hx_eq0]; simp, hr0t, hr0i, hr0k⟩
  · have hU_pos : 0 < U := by
      have : (0 : ℤ) < T.xLen M j - q * t + (q - 1) * yi + h * yk := by omega
      have h1 : (0 : ℝ) < ((T.xLen M j - q * t + (q - 1) * yi + h * yk : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h1; exact h1
    let γ : ℝ := (x : ℝ) / U
    have hγ0 : 0 ≤ γ := div_nonneg (by exact_mod_cast hx0) (le_of_lt hU_pos)
    have hγ1 : 0 ≤ 1 - γ := by
      have hle : (x : ℝ) ≤ U := by
        have h1 : (x : ℝ) ≤ ((T.xLen M j - q * t + (q - 1) * yi + h * yk : ℤ) : ℝ) := by exact_mod_cast hx_le
        push_cast at h1; exact h1
      have : γ ≤ 1 := (div_le_one hU_pos).mpr hle
      linarith
    have hγ_mul : γ * U = (x : ℝ) := div_mul_cancel₀ _ (ne_of_gt hU_pos)
    exact ⟨(1 - γ) • r0 + γ • r1, M.convex_toSet hr0M hr1M hγ1 hγ0 (by ring),
      by rw [DR_convex_comb M _ (by ring), hr0x, hr1x]; dsimp only [U] at hγ_mul; linear_combination hγ_mul,
      by rw [DR_convex_comb M _ (by ring), hr0t, hr1t]; ring,
      by rw [DR_convex_comb M _ (by ring), hr0i, hr1i]; ring,
      by rw [DR_convex_comb M _ (by ring), hr0k, hr1k]; ring⟩

/-- **Section 11.4 — Small target slack at a collapsed singleton (`zero_collapsed_singleton_small_Hi_split`):**
    If a collapsed unit singleton `T = A_L - t + y_i` (`A_P = 1`) has `H_i ≤ 2`, applying
    `zero_cus_cube_slab` on `P` and `Q` gives a direct greedy split of `z`. -/
private lemma zero_collapsed_singleton_small_Hi_split (T : TriConfig F) (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (hHi2 : D (P.add Q) (T.yRay i) z ≤ 2) :
    Split P Q z := by
  obtain ⟨_, _, hpj_sw0, hq1, hpj_eq, _, _, hxLen_M⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  obtain ⟨_, hh_nn, hβji_eq, hβjk_eq⟩ :=
    T.zero_cus_secRay_k_eq_W hb0 hc ha1 hall hij hkj hik hcus
  have hβji_sw1 : T.swap.β j i = 1 := hcus.2.2.2
  have hβjk_sw0 : T.swap.β j k = 0 := hcus.1.1.2.2.2 k hkj hik.symm
  set q := T.swap.qSec j
  set h := T.swap.cSec0 j k
  set Hi : ℤ := D (P.add Q) (T.yRay i) z
  set Ht : ℤ := D (P.add Q) T.tRay z
  set Hk : ℤ := D (P.add Q) (T.yRay k) z
  set Hx : ℤ := D (P.add Q) T.xRay z
  have hHi0 : 0 ≤ Hi := hz (T.yRay i)
  have hHt0 : 0 ≤ Ht := hz T.tRay
  have hHk0 : 0 ≤ Hk := hz (T.yRay k)
  have hHx0 : 0 ≤ Hx := hz T.xRay
  have hA_add : T.swap.xLen (P.add Q) j = T.swap.xLen P j + T.swap.xLen Q j := by
    simp only [TriConfig.xLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
  have hB_add : T.xLen (P.add Q) j = T.xLen P j + T.xLen Q j := by
    simp only [TriConfig.xLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
  have ha_add : T.a (P.add Q) = T.a P + T.a Q := by
    simp only [TriConfig.a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring
  have hHt_le : Ht ≤ T.swap.xLen P j + T.swap.xLen Q j + Hi := by
    have hnn := hz (T.swap.primRay j)
    rw [T.swap.D_primRay_eq, hA_add, hpj_sw0, fin3_sum_three hij hkj hik,
      T.swap.β_self, hcus.2.2.2, hβjk_sw0] at hnn
    have htx : D (P.add Q) T.swap.xRay z = Ht := rfl
    have hti : D (P.add Q) (T.swap.yRay i) z = Hi := rfl
    rw [htx, hti] at hnn; omega
  have hHk_le : Hk ≤ T.a P + T.a Q + T.c * Ht - Hi := by
    have hm := T.mass_sum (P.add Q) z
    rw [fin3_sum_three hij hkj hik, ha_add, hb0] at hm
    have hHj0 : 0 ≤ D (P.add Q) (T.yRay j) z := hz (T.yRay j)
    dsimp only [Hi, Hk, Ht] at *; omega
  have hHx_le : Hx ≤ (T.xLen P j + T.xLen Q j) - q * Ht + (q - 1) * Hi + h * Hk := by
    have hnn := hz (T.primRay j)
    rw [T.D_primRay_eq, hB_add, hpj_eq, fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_eq] at hnn
    nlinarith
  let iP : ℤ := min Hi 1
  let iQ : ℤ := Hi - iP
  have hiP01 : iP = 0 ∨ iP = 1 := by dsimp only [iP]; omega
  have hiQ01 : iQ = 0 ∨ iQ = 1 := by dsimp only [iP, iQ]; omega
  have hiP_le1 : iP ≤ 1 := by omega
  have hiQ_le1 : iQ ≤ 1 := by omega
  let tP : ℤ := min Ht (T.swap.xLen P j + iP)
  let tQ : ℤ := Ht - tP
  have htP0 : 0 ≤ tP := by have := T.swap.xLen_pos P j; dsimp only [tP]; omega
  have htP_le : tP ≤ T.swap.xLen P j + iP := min_le_right _ _
  have htQ0 : 0 ≤ tQ := by dsimp only [tP, tQ]; omega
  have htQ_le : tQ ≤ T.swap.xLen Q j + iQ := by
    have := T.swap.xLen_pos Q j; dsimp only [iP, iQ, tP, tQ] at *; omega
  let kP : ℤ := min Hk (T.a P + T.c * tP - iP)
  let kQ : ℤ := Hk - kP
  have hkP0 : 0 ≤ kP := by
    have h1 : 0 ≤ T.a P + T.c * tP - iP := by have h := T.a_pos P; nlinarith only [h, hc, htP0, hiP_le1]
    exact le_min hHk0 h1
  have hkP_le : kP ≤ T.a P + T.c * tP - iP := min_le_right _ _
  have hkQ0 : 0 ≤ kQ := by dsimp only [kP, kQ]; omega
  have hkQ_le : kQ ≤ T.a Q + T.c * tQ - iQ := by
    have h1 : T.c * Ht = T.c * tP + T.c * tQ := by dsimp only [tQ]; ring
    have h2 : 0 ≤ T.a Q + T.c * tQ - iQ := by have h := T.a_pos Q; nlinarith only [h, hc, htQ0, hiQ_le1]
    dsimp only [iP, iQ, kP, kQ] at *; omega
  set UP : ℤ := T.xLen P j - q * tP + (q - 1) * iP + h * kP
  set UQ : ℤ := T.xLen Q j - q * tQ + (q - 1) * iQ + h * kQ
  have hUP0 : 0 ≤ UP := by
    have hE := P.edgeLength_pos (T.swap.wCone j) (T.swap.wTIdx j)
    have hB := hxLen_M P; dsimp only [UP]; nlinarith only [hE, hB, hq1, hh_nn, htP_le, hiP_le1, hkP0]
  have hUQ0 : 0 ≤ UQ := by
    have hE := Q.edgeLength_pos (T.swap.wCone j) (T.swap.wTIdx j)
    have hB := hxLen_M Q; dsimp only [UQ]; nlinarith only [hE, hB, hq1, hh_nn, htQ_le, hiQ_le1, hkQ0]
  have hU_sum : Hx ≤ UP + UQ := by
    have h1 : UP + UQ = (T.xLen P j + T.xLen Q j) - q * Ht + (q - 1) * Hi + h * Hk := by
      dsimp only [UP, UQ, iQ, tQ, kQ]; ring
    linarith only [hHx_le, h1]
  let xP : ℤ := min Hx UP
  let xQ : ℤ := Hx - xP
  have hxP0 : 0 ≤ xP := by dsimp only [xP]; omega
  have hxP_le : xP ≤ UP := min_le_right _ _
  have hxQ0 : 0 ≤ xQ := by dsimp only [xP, xQ]; omega
  have hxQ_le : xQ ≤ UQ := by dsimp only [xP, xQ]; omega
  have hr_ik_all : ∀ r : Fin 3, r ≠ j → r = i ∨ r = k := fun r hrj => by omega
  let π := T.chartPerm j i k hij hkj hik
  have hπ0 : π 0 = T.xIdx j := rfl
  have hπ1 : π 1 = T.tIdx j := rfl
  have hπ2 : π 2 = T.yIdx j i hij := rfl
  have hπ3 : π 3 = T.yIdx j k hkj := rfl
  let cP : Fin 4 → ℤ := ![xP, tP, iP, kP]
  let cQ : Fin 4 → ℤ := ![xQ, tQ, iQ, kQ]
  let p := chartPt P (T.baseCone j) (fun idx => cP (π.symm idx))
  let q_pt := chartPt Q (T.baseCone j) (fun idx => cQ (π.symm idx))
  have hp_in : InP P p :=
    T.inP_baseCone_of_slice P j i k hij hkj hik cP
      (T.zero_cus_cube_slab hb0 hc ha1 hall hij hkj hik hcus P iP tP kP xP hiP01 htP0 htP_le hkP0 hkP_le hxP0 hxP_le)
  have hq_in : InP Q q_pt :=
    T.inP_baseCone_of_slice Q j i k hij hkj hik cQ
      (T.zero_cus_cube_slab hb0 hc ha1 hall hij hkj hik hcus Q iQ tQ kQ xQ hiQ01 htQ0 htQ_le hkQ0 hkQ_le hxQ0 hxQ_le)
  have hp_eval : ∀ idx : Fin 4, D P (F.coneRays (T.baseCone j) (π idx)) p = cP idx := fun idx => by
    dsimp only [p]; rw [D_chartPt_coneRay, Equiv.symm_apply_apply]
  have hq_eval : ∀ idx : Fin 4, D Q (F.coneRays (T.baseCone j) (π idx)) q_pt = cQ idx := fun idx => by
    dsimp only [q_pt]; rw [D_chartPt_coneRay, Equiv.symm_apply_apply]
  have hpq_eq : p + q_pt = z := by
    refine T.eq_of_D_tri_eq (P.add Q) j ?_ ?_ ?_
    · rw [D_add_pt_tri, ← T.coneRays_xIdx j, ← hπ0, hp_eval 0, hq_eval 0, hπ0, T.coneRays_xIdx j]
      change xP + xQ = Hx; dsimp only [xQ]; ring
    · rw [D_add_pt_tri, ← T.coneRays_tIdx j, ← hπ1, hp_eval 1, hq_eval 1, hπ1, T.coneRays_tIdx j]
      change tP + tQ = Ht; dsimp only [tQ]; ring
    · intro r hrj
      rw [D_add_pt_tri]
      rcases hr_ik_all r hrj with hri | hrk
      · subst r
        rw [← T.coneRays_yIdx j i hij, ← hπ2, hp_eval 2, hq_eval 2, hπ2, T.coneRays_yIdx j i hij]
        change iP + iQ = Hi; dsimp only [iQ]; ring
      · subst r
        rw [← T.coneRays_yIdx j k hkj, ← hπ3, hp_eval 3, hq_eval 3, hπ3, T.coneRays_yIdx j k hkj]
        change kP + kQ = Hk; dsimp only [kQ]; ring
  exact ⟨p, q_pt, hp_in, hq_in, hpq_eq⟩

/-- **Section 11.4, Case 1 Helper (`zero_grow_case1_all1_transfer`):**
    Under the Case 1 hypothesis (no collapsed unit singleton for any label on `P` or `Q`), at
    `(t = 2, x = 1)` for ANY label `u : Fin 3` on `M ∈ {P, Q}`, if BOTH receivers `r ≠ u` have
    `1 ≤ Y r`, then a real transfer exists! -/
private lemma zero_grow_case1_all1_transfer (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hmaxP : T.swap.MaxXAtT0GeTwo P) (hmaxQ : T.swap.MaxXAtT0GeTwo Q)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    (hno_cus_all : ∀ (r j : Fin 3) (hrj : r ≠ j),
      ¬ T.swap.IsCollapsedUnitSingleton P j r hrj ∧ ¬ T.swap.IsCollapsedUnitSingleton Q j r hrj)
    {M : SmoothPolytopeD F} (hM : M = P ∨ M = Q) (u : Fin 3) (Y : Fin 3 → ℤ)
    (hY0 : ∀ r : Fin 3, 0 ≤ Y r) (hY1 : ∀ r : Fin 3, r ≠ u → 1 ≤ Y r) :
    ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = 1 ∧
      ∀ r : Fin 3, r ≠ u → DR M (T.swap.yRay r) pt ≤ (Y r : ℝ) := by
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hzero_sw : T.swap.c = 0 → ∀ r : Fin 3, T.swap.IsOrdinary P Q r :=
    fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r)
  have hu11 : InP M (T.swap.purePt M u 1 1) := by
    have h := (T.isOrdinary_swap P Q u).mpr (hall u)
    rcases hM with rfl | rfl; exact h.1; exact h.2
  have hNM : ¬ SumTwoNarrow M := by rcases hM with rfl | rfl; exact hNP; exact hNQ
  have hmaxM : T.swap.MaxXAtT0GeTwo M := by rcases hM with rfl | rfl; exact hmaxP; exact hmaxQ
  have hno2M : ¬ TwoPlanes4D M T.swap.tRay := by rcases hM with rfl | rfl; exact hno2xP; exact hno2xQ
  by_cases hstop : T.swap.IsStop1 M u
  · have hβnn := T.swap.primary_beta_nonneg hb1 hc0 hzero_sw hM
      ((T.isOrdinary_swap P Q u).mpr (hall u)) (Or.inr hstop)
    obtain ⟨r₀, hr₀u, hβr₀_ne⟩ := T.swap.primary_beta_not_both_zero M hmaxM hno2M hNM (Or.inr hstop)
    have hβr₀ : 1 ≤ T.swap.β u r₀ := by have := hβnn r₀; omega
    obtain ⟨r₁, hr₁u, hr₁₀, _⟩ := fin3_third hr₀u
    by_cases hnc₀ : ¬ T.swap.CollapsesAt M u r₀ hr₀u
    · obtain ⟨pt, hptM, hptx, hptt, hptr₀, hpt_o⟩ :=
        T.swap.transfer_21_of_noncollapsed M hr₀u hstop hβr₀ hnc₀
      refine ⟨pt, hptM, hptx, hptt, fun r hru => ?_⟩
      by_cases hrr₀ : r = r₀
      · subst r; exact hptr₀.trans (by exact_mod_cast hY1 r₀ hr₀u)
      · rw [hpt_o r hru hrr₀]; exact_mod_cast hY0 r
    · push Not at hnc₀
      by_cases hnc₁ : 1 ≤ T.swap.β u r₁ ∧ ¬ T.swap.CollapsesAt M u r₁ hr₁u
      · obtain ⟨pt, hptM, hptx, hptt, hptr₁, hpt_o⟩ :=
          T.swap.transfer_21_of_noncollapsed M hr₁u hstop hnc₁.1 hnc₁.2
        refine ⟨pt, hptM, hptx, hptt, fun r hru => ?_⟩
        by_cases hrr₁ : r = r₁
        · subst r; exact hptr₁.trans (by exact_mod_cast hY1 r₁ hr₁u)
        · rw [hpt_o r hru hrr₁]; exact_mod_cast hY0 r
      · obtain ⟨_, _, _, _, hpu0, hq1, hc_col, _, hβ_η⟩ :=
          T.swap.collapse_geometry M (by omega) hc0 hr₀u hu11 hstop hnc₀
        have hηnn := (hβ_η hb1 hβnn).2
        have herase : Finset.univ.erase u = {r₀, r₁} := by
          ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hru; omega
          · rintro (rfl | rfl)
            · exact hr₀u
            · exact hr₁u
        refine (T.swap.collapse_capacity M hb1 hc0 hr₀u hu11 hstop hnc₀ hβnn Y
          (fun r _ => hY0 r)).mpr ⟨?_, ?_⟩
        · rw [herase, Finset.sum_pair hr₁₀.symm]
          have h1 : 0 ≤ T.swap.β u r₁ * Y r₁ := mul_nonneg (hβnn r₁) (hY0 r₁)
          have h2 : 1 ≤ T.swap.β u r₀ * Y r₀ := by nlinarith [hβr₀, hY1 r₀ hr₀u]
          omega
        · rw [herase, Finset.sum_pair hr₁₀.symm]
          have hYr₀ := hY1 r₀ hr₀u; have hYr₁ := hY1 r₁ hr₁u
          have hηr₀_nn := hηnn r₀; have hηr₁_nn := hηnn r₁
          have hsum_ge : T.swap.qSec u ≤ T.swap.ηSec u r₀ + T.swap.ηSec u r₁ := by
            by_cases hβ₁0 : T.swap.β u r₁ = 0
            · have hβ₀_ge2 : 2 ≤ T.swap.β u r₀ := by
                by_contra hlt
                have hβ₀1 : T.swap.β u r₀ = 1 := by omega
                have hcus : T.swap.IsCollapsedUnitSingleton M u r₀ hr₀u :=
                  ⟨⟨⟨hr₀u, Or.inr hstop, hβr₀, fun v hvu hvr₀ => by
                    have hvr₁ : v = r₁ := by omega
                    rw [hvr₁]; exact hβ₁0⟩, by omega⟩, hstop, hnc₀, hβ₀1⟩
                rcases hM with rfl | rfl
                · exact (hno_cus_all r₀ u hr₀u).1 hcus
                · exact (hno_cus_all r₀ u hr₀u).2 hcus
              have hη0 : T.swap.ηSec u r₀ = T.swap.qSec u * T.swap.β u r₀ - 1 := by
                unfold ηSec; rw [hc_col r₀ hr₀u hnc₀]; ring
              nlinarith [hq1, hβ₀_ge2, hη0, hηr₁_nn]
            · have hβ₁1 : 1 ≤ T.swap.β u r₁ := by have := hβnn r₁; omega
              have hcol₁ : T.swap.CollapsesAt M u r₁ hr₁u := by
                by_contra hnc; exact hnc₁ ⟨hβ₁1, hnc⟩
              have hη0 : T.swap.ηSec u r₀ = T.swap.qSec u * T.swap.β u r₀ - 1 := by
                unfold ηSec; rw [hc_col r₀ hr₀u hnc₀]; ring
              have hη1 : T.swap.ηSec u r₁ = T.swap.qSec u * T.swap.β u r₁ - 1 := by
                unfold ηSec; rw [hc_col r₁ hr₁u hcol₁]; ring
              by_cases hq2 : 2 ≤ T.swap.qSec u
              · nlinarith [hq2, hβr₀, hβ₁1, hη0, hη1]
              · have hq_eq1 : T.swap.qSec u = 1 := by omega
                by_cases hβ₀_ge2 : 2 ≤ T.swap.β u r₀
                · nlinarith [hq_eq1, hβ₀_ge2, hβ₁1, hη0, hη1]
                · have hβ₀1 : T.swap.β u r₀ = 1 := by omega
                  have hβ₁_ge2 := (T.swap.collapse_diagonal_of_q1_beta1 M hb1 hc0 hNM
                    hr₀u hr₁u hr₁₀.symm hu11 hstop hnc₀ hβnn hq_eq1 hβ₀1).2 hcol₁ |>.1
                  nlinarith [hq_eq1, hβ₀1, hβ₁_ge2, hη0, hη1]
          nlinarith [hsum_ge, hYr₀, hYr₁, hηr₀_nn, hηr₁_nn]
  · have hge2 : 2 ≤ T.swap.xLen M u + T.swap.p u := by
      have := T.swap.pure_end1_ge_one M hu11; unfold IsStop1 at hstop; omega
    exact ⟨T.swap.purePtR M u 2 1, T.swap.pure_interval_t1 M hu11 (by norm_num) (by exact_mod_cast hge2),
      T.swap.DR_xRay_purePtR M u 2 1, T.swap.DR_tRay_purePtR M u 2 1,
      fun r hru => by rw [T.swap.DR_yRay_purePtR_ne M hru]; exact_mod_cast hY0 r⟩

/-- **Section 11.4, Case 1 Helper 2 (`zero_grow_case1_s_m0_transfer`):**
    Handles the `(t = 2, x = 1)` transfer at `u = s` when `Y m = 0` and `2 ≤ Y l` in Case 1. -/
private lemma zero_grow_case1_s_m0_transfer (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {l s m : Fin 3} (hsl : s ≠ l) (hml : m ≠ l) (hms : m ≠ s)
    {M : SmoothPolytopeD F} (hM : M = P ∨ M = Q)
    (hno_diag_m : ¬ T.swap.HasDiagonal M m)
    (hord_s2 : ∀ Y : Fin 3 → ℤ, (∀ r, 0 ≤ Y r) → Y s = 1 → (Y m = 0 ∨ Y m = 1) →
      3 - Y m ≤ Y l → 1 ≤ Y s →
      ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = 1 ∧
        ∀ r : Fin 3, r ≠ s → DR M (T.swap.yRay r) pt ≤ (Y r : ℝ))
    (Y : Fin 3 → ℤ) (hY0 : ∀ r : Fin 3, 0 ≤ Y r) (hYl2 : 2 ≤ Y l) :
    ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = 1 ∧
      ∀ r : Fin 3, r ≠ s → DR M (T.swap.yRay r) pt ≤ (Y r : ℝ) := by
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hzero_sw : T.swap.c = 0 → ∀ r : Fin 3, T.swap.IsOrdinary P Q r :=
    fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r)
  have hs11 : InP M (T.swap.purePt M s 1 1) := by
    have h := (T.isOrdinary_swap P Q s).mpr (hall s)
    rcases hM with rfl | rfl; exact h.1; exact h.2
  have hYl1 : 1 ≤ Y l := by omega
  by_cases hstop_s : T.swap.IsStop1 M s
  · have hβnn := T.swap.primary_beta_nonneg hb1 hc0 hzero_sw hM
      ((T.isOrdinary_swap P Q s).mpr (hall s)) (Or.inr hstop_s)
    have hβsl1 : 1 ≤ T.swap.β s l := by
      by_contra hlt
      have hβsl0 : T.swap.β s l = 0 := by have := hβnn l; omega
      let Y' : Fin 3 → ℤ := fun r => if r = s then 1 else if r = m then 0 else 3
      obtain ⟨pt', hpt'M, hpt't, hpt'x, hpy'⟩ := hord_s2 Y'
        (fun r => by dsimp only [Y']; split_ifs <;> omega)
        (by simp [Y']) (Or.inl (by simp [Y', hms]))
        (by simp [Y', hsl.symm, hml.symm, hms]) (by simp [Y'])
      have hpm0 : DR M (T.swap.yRay m) pt' = 0 :=
        le_antisymm (by have := hpy' m hms; simpa [Y', hms] using this)
          (mem_toSet_iff_DR.mp hpt'M (T.swap.yRay m))
      have hnn := mem_toSet_iff_DR.mp hpt'M (T.swap.primRay s)
      rw [T.swap.DR_primRay_eq, hpt't, hpt'x, fin3_sum_three hsl.symm hms hml.symm,
        T.swap.β_self, hβsl0, hpm0] at hnn
      have h1r : (T.swap.xLen M s : ℝ) + (T.swap.p s : ℝ) = 1 := by exact_mod_cast hstop_s
      push_cast at hnn; linarith only [hnn, h1r]
    by_cases hnc_l : ¬ T.swap.CollapsesAt M s l hsl.symm
    · obtain ⟨pt, hptM, hpt, hpx, hptl, hpto⟩ :=
        T.swap.transfer_21_of_noncollapsed M hsl.symm hstop_s hβsl1 hnc_l
      refine ⟨pt, hptM, hpt, hpx, fun r hrs => ?_⟩
      rcases (show r = l ∨ r = m by omega) with hrl | hrm
      · subst r; exact hptl.trans (by exact_mod_cast hYl1)
      · subst r; rw [hpto m hms hml]; exact_mod_cast hY0 m
    · push Not at hnc_l
      obtain ⟨_, _, _, _, _, hq1, hc_col, _, hβ_η⟩ :=
        T.swap.collapse_geometry M (by omega) hc0 hsl.symm hs11 hstop_s hnc_l
      have hηnn := (hβ_η hb1 hβnn).2
      have hNM : ¬ SumTwoNarrow M := by rcases hM with rfl | rfl; exact hNP; exact hNQ
      have herase : Finset.univ.erase s = {l, m} := by
        ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hrs; omega
        · rintro (rfl | rfl)
          · exact hsl.symm
          · exact hms
      have hηl_eq : T.swap.ηSec s l = T.swap.qSec s * T.swap.β s l - 1 := by
        unfold ηSec; rw [hc_col l hsl.symm hnc_l]; ring
      have hq_le_2η : T.swap.qSec s ≤ 2 * T.swap.ηSec s l := by
        by_cases hbad : T.swap.qSec s = 1 ∧ T.swap.β s l = 1
        · exfalso
          have hd := (T.swap.collapse_diagonal_of_q1_beta1 M hb1 hc0 hNM
            hsl.symm hms hml.symm hs11 hstop_s hnc_l hβnn hbad.1 hbad.2).1
          exact hno_diag_m ⟨_, _, hd⟩
        · rcases (show 2 ≤ T.swap.qSec s ∨ 2 ≤ T.swap.β s l by omega) with hq2 | hβ2
          · nlinarith only [hq2, hβsl1, hηl_eq]
          · nlinarith only [hq1, hβ2, hηl_eq]
      refine (T.swap.collapse_capacity M hb1 hc0 hsl.symm hs11 hstop_s hnc_l hβnn Y
        (fun r _ => hY0 r)).mpr ⟨?_, ?_⟩
      · rw [herase, Finset.sum_pair hml.symm]
        have h1 : 0 ≤ T.swap.β s m * Y m := mul_nonneg (hβnn m) (hY0 m)
        have h2 : 1 ≤ T.swap.β s l * Y l := by nlinarith only [hβsl1, hYl1]
        omega
      · rw [herase, Finset.sum_pair hml.symm]
        have h1 : 0 ≤ T.swap.ηSec s m * Y m := mul_nonneg (hηnn m) (hY0 m)
        have h2 : T.swap.qSec s ≤ T.swap.ηSec s l * Y l := by nlinarith only [hq_le_2η, hYl2, hηnn l]
        omega
  · have hge2 : 2 ≤ T.swap.xLen M s + T.swap.p s := by
      have := T.swap.pure_end1_ge_one M hs11; unfold IsStop1 at hstop_s; omega
    exact ⟨T.swap.purePtR M s 2 1,
      T.swap.pure_interval_t1 M hs11 (by norm_num) (by exact_mod_cast hge2),
      T.swap.DR_xRay_purePtR M s 2 1, T.swap.DR_tRay_purePtR M s 2 1,
      fun r hrs => by rw [T.swap.DR_yRay_purePtR_ne M hrs]; exact_mod_cast hY0 r⟩

/-- **Section 11.4, Case 1 (`zero_grow_case1_box`):**
    When NO collapsed unit nondiagonal singleton `T = 1 - t + y_r` occurs for ANY label `r` on `P`
    or `Q` (and no starting unit-coefficient double contraction occurs at `l`), `plainTri` on `T.swap`
    places a valid unimodular 4D box at `T.baseCone l`! -/
private lemma zero_grow_case1_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hmaxP : T.swap.MaxXAtT0GeTwo P) (hmaxQ : T.swap.MaxXAtT0GeTwo Q)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r) (l : Fin 3)
    (hno_dc : ¬ T.swap.IsUnitDoubleContraction P l ∧ ¬ T.swap.IsUnitDoubleContraction Q l)
    (hno_cus_all : ∀ (r j : Fin 3) (hrj : r ≠ j),
      ¬ T.swap.IsCollapsedUnitSingleton P j r hrj ∧ ¬ T.swap.IsCollapsedUnitSingleton Q j r hrj) :
    HasBoxAt P Q z (T.baseCone l) := by
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hzero_sw : T.swap.c = 0 → ∀ r : Fin 3, T.swap.IsOrdinary P Q r :=
    fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r)
  obtain ⟨s, m, hsl, hml, hms, hno_diag_m, hord_check⟩ :=
    T.swap.plain_basis_ordinary_check hb1 hc0 hzero_sw hmaxP hmaxQ hno2xP hno2xQ hNP hNQ
      ((T.isOrdinary_swap P Q l).mpr (hall l)) hno_dc (fun r _ j _ hrj => hno_cus_all r j hrj)
  obtain ⟨j₀, hd_nn, hBpP, hBpQ⟩ := T.zero_all_ord_normalize hb0 ha1 hall
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j₀).1
  let π := T.swap.chartPerm l s m hsl hml hms.symm
  have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
      InP M (chartPt M (T.swap.baseCone l) (fun idx => plainTri.pCorner S (π.symm idx))) := by
    intro M hM S
    have hpc := plainTri_corners S
    dsimp only at hpc
    change InP M (chartPt M (T.swap.baseCone l) (fun idx => corner plainTri.p_sh plainTri.steps S (π.symm idx)))
    generalize corner plainTri.p_sh plainTri.steps S = c at hpc ⊢
    obtain ⟨ht0, ht2, hx01, hs01, hm01, hst, hts⟩ := hpc
    apply T.swap.inP_baseCone_of_slice M l s m hsl hml hms.symm c
    let Y : Fin 3 → ℤ := fun r =>
      if r = s then c 2 else if r = m then c 3 else T.a M + T.c * c 0 - c 2 - c 3
    have hYs : Y s = c 2 := by simp [Y]
    have hYm : Y m = c 3 := by simp [Y, hms]
    have hYl : Y l = T.a M + T.c * c 0 - c 2 - c 3 := by simp [Y, hsl.symm, hml.symm]
    have haM := T.a_pos M
    have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 0 := by
      rw [fin3_sum_three hsl hml hms.symm, hYl, hYs, hYm]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = s ∨ r = m by omega) with hrl | hrs | hrm
      · subst hrl; rw [hYl]
        rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with h0 | h1 | h2
        · rw [h0]; omega
        · rw [h1]; omega
        · rw [h2]; omega
      · subst hrs; rw [hYs]; omega
      · subst hrm; rw [hYm]; omega
    by_cases ht_le1 : c 0 ≤ 1
    · -- `t ∈ {0, 1}`: `hstrip`!
      have hx_le : (c 1 : ℝ) ≤ (T.xLen M j₀ : ℝ) + (T.p j₀ : ℝ) * (c 0 : ℝ) +
          ∑ r : Fin 3, (T.β j₀ r : ℝ) * (Y r : ℝ) := by
        have hsum_nn : 0 ≤ ∑ r : Fin 3, T.β j₀ r * Y r :=
          Finset.sum_nonneg fun r _ => mul_nonneg (hd_nn r) (hY0 r)
        have hBpM : 1 ≤ T.xLen M j₀ + T.p j₀ := by rcases hM with rfl | rfl; exact hBpP; exact hBpQ
        have hBM1 : 1 ≤ T.xLen M j₀ := T.xLen_pos M j₀
        have h1 : c 1 ≤ T.xLen M j₀ + T.p j₀ * c 0 + ∑ r : Fin 3, T.β j₀ r * Y r := by
          rcases (show c 0 = 0 ∨ c 0 = 1 by omega) with h0 | h1
          · rw [h0]; omega
          · rw [h1]; omega
        have h1r : (c 1 : ℝ) ≤ ((T.xLen M j₀ + T.p j₀ * c 0 + ∑ r : Fin 3, T.β j₀ r * Y r : ℤ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h1r; linarith
      obtain ⟨pt, hptM, hpx, hpt, hpy⟩ := hstrip M (c 0 : ℝ) (c 1 : ℝ) (fun r => (Y r : ℝ))
        (by exact_mod_cast ht0) (by exact_mod_cast ht_le1) (fun r => by exact_mod_cast hY0 r)
        (by have h : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a M + T.c * c 0 : ℤ) : ℝ) := by exact_mod_cast hYsum
            push_cast at h; linarith)
        (by exact_mod_cast (by omega : 0 ≤ c 1)) hx_le
      exact ⟨pt, hptM, hpt, hpx,
        by change DR M (T.yRay s) pt = _; rw [hpy s, hYs],
        by change DR M (T.yRay m) pt = _; rw [hpy m, hYm]⟩
    · -- `t = 2`: `Y s = 1`, `Y m ∈ {0, 1}`, `Y l ≥ 2 - Y m ≥ 1`.
      have ht_eq2 : c 0 = 2 := by omega
      have hYs1 : Y s = 1 := by rw [hYs]; omega
      have hYl_ge : 2 - Y m ≤ Y l := by rw [hYl, hYm, ht_eq2]; omega
      have hYl1 : 1 ≤ Y l := by rw [hYm] at hYl_ge; omega
      have hYsum_sw : ∑ r : Fin 3, Y r = T.swap.a M + T.swap.b * 2 + T.swap.c * c 1 := by
        rw [T.a_swap]; change ∑ r : Fin 3, Y r = T.a M + T.c * 2 + T.b * c 1
        rw [hb0, hYsum, ht_eq2]; ring
      have htot_sw : ∀ x : ℤ, 0 < T.swap.a M + T.swap.b * 2 + T.swap.c * x := fun x => by
        rw [T.a_swap]; change 0 < T.a M + T.c * 2 + T.b * x; rw [hb0]; omega
      rcases hx01 with hx0 | hx1
      · -- `(t = 2, x = 0)`: directly use `(hord_check M hM u _).1`!
        obtain ⟨pt, hptM, hpt, hpx, hpy⟩ :=
          T.swap.exists_int_of_transfer_test M 2 0 Y hY0 (by rw [← hx0]; exact hYsum_sw) (htot_sw 0)
            fun u _ => (hord_check M hM u ((T.isOrdinary_swap P Q u).mpr (hall u))).1 Y hY0 hYl1 (by omega)
        exact ⟨pt, hptM, by rw [ht_eq2]; simpa using hpt, by rw [hx0]; simpa using hpx,
          by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
      · -- `(t = 2, x = 1)`: dispatch `u = l`, `u = s`, `u = m`!
        obtain ⟨pt, hptM, hpt, hpx, hpy⟩ :=
          T.swap.exists_int_of_transfer_test M 2 1 Y hY0 (by rw [← hx1]; exact hYsum_sw) (htot_sw 1)
            fun u hYu_pos => by
              rcases (show u = l ∨ u = s ∨ u = m by omega) with hul | hus | hum
              · subst u
                -- `u = l`: call `(hord_check M hM l _).2` with dummy `Y' = (l := 3, s := 1, m := 0)`!
                let Y' : Fin 3 → ℤ := fun r => if r = s then 1 else if r = m then 0 else 3
                obtain ⟨pt, hptM, hpt, hpx, hpy'⟩ :=
                  (hord_check M hM l ((T.isOrdinary_swap P Q l).mpr (hall l))).2 Y'
                    (fun r => by dsimp only [Y']; split_ifs <;> omega)
                    (by simp [Y']) (Or.inl (by simp [Y', hms]))
                    (by simp [Y', hsl.symm, hml.symm, hms]) (by simp [Y', hsl.symm, hml.symm])
                refine ⟨pt, hptM, hpt, hpx, fun r hrl => ?_⟩
                rcases (show r = s ∨ r = m by omega) with hrs | hrm
                · subst r; have := hpy' s hsl; simp [Y'] at this; rw [hYs1]; exact_mod_cast this
                · subst r; have := hpy' m hml; simp [Y', hms] at this
                  exact this.trans (by exact_mod_cast hY0 m)
              · subst u
                -- `u = s`: if `Y m = 1` use `hcap_all1`; if `Y m = 0` then `Y l ≥ 2` and `¬ HasDiagonal M m`!
                rcases (show Y m = 0 ∨ Y m = 1 by rw [hYm]; exact hm01) with hYm0 | hYm1
                · exact T.zero_grow_case1_s_m0_transfer hb0 hc hNP hNQ hall hsl hml hms hM
                    (hno_diag_m M hM) (hord_check M hM s ((T.isOrdinary_swap P Q s).mpr (hall s))).2
                    Y hY0 (by omega)
                · exact T.zero_grow_case1_all1_transfer hb0 hc hno2xP hno2xQ hmaxP hmaxQ hNP hNQ hall
                    hno_cus_all hM s Y hY0 fun r hrs => by
                    rcases (show r = l ∨ r = m by omega) with hrl | hrm
                    · subst r; exact hYl1
                    · subst r; omega
              · subst u
                -- `u = m`: since `0 < Y m`, we have `Y m = 1`, so `zero_grow_case1_all1_transfer` applies directly!
                exact T.zero_grow_case1_all1_transfer hb0 hc hno2xP hno2xQ hmaxP hmaxQ hNP hNQ hall
                  hno_cus_all hM m Y hY0 fun r hrm => by
                  rcases (show r = l ∨ r = s by omega) with hrl | hrs
                  · subst r; exact hYl1
                  · subst r; omega
        exact ⟨pt, hptM, by rw [ht_eq2]; simpa using hpt, by rw [hx1]; simpa using hpx,
          by rw [hpy s, hYs], by rw [hpy m, hYm]⟩
  refine ⟨plainTri, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.xIdx l)) z
    rw [T.swap.coneRays_xIdx]; change 2 ≤ D (P.add Q) T.tRay z; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.tIdx l)) z
    rw [T.swap.coneRays_tIdx]; exact hpos T.xRay
  · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.yIdx l s hsl)) z
    rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay s)
  · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.yIdx l m hml)) z
    rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay m)

/-- **Section 11.4, Case 2 Helper (`zero_grow_case2_transfers`):**
    At a collapsed unit singleton `T = 1 - t + y_i` on `P` with `h = cSec0 j k ≥ 1`, on BOTH
    `M ∈ {P, Q}` and for EVERY label `u : Fin 3`, ANY nonnegative vector `Y` with `1 ≤ Y i` and
    `1 ≤ Y k` admits a real transfer at `(t = 2, x = 0)` and at `(t = 2, x = 1)`. -/
private lemma zero_grow_case2_transfers (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hmaxP : T.swap.MaxXAtT0GeTwo P) (hmaxQ : T.swap.MaxXAtT0GeTwo Q)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (hh_pos : 1 ≤ T.swap.cSec0 j k) :
    ∀ (M : SmoothPolytopeD F), (M = P ∨ M = Q) →
      ∀ (x : ℤ), (x = 0 ∨ x = 1) → ∀ (Y : Fin 3 → ℤ),
        (∀ r : Fin 3, 0 ≤ Y r) → 1 ≤ Y i → 1 ≤ Y k →
        ∀ u : Fin 3, ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
          ∀ r : Fin 3, r ≠ u → DR M (T.swap.yRay r) pt ≤ (Y r : ℝ) := by
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hzero_sw : T.swap.c = 0 → ∀ r : Fin 3, T.swap.IsOrdinary P Q r :=
    fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r)
  obtain ⟨_, hxLenP1, hpj_sw0, hq1, hpj_eq, _, _, hxLen_M⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  obtain ⟨_, _, hβji_eq, hβjk_eq⟩ :=
    T.zero_cus_secRay_k_eq_W hb0 hc ha1 hall hij hkj hik hcus
  obtain ⟨_, _, hpk_sw, hβk_sw, hAx_k⟩ :=
    T.swap.match_receivers_1 hb1 hc0 (Or.inl rfl) ((T.isOrdinary_swap P Q j).mpr (hall j))
      hkj hik.symm hcus.1
  obtain ⟨_, hxShift, hpShift, _⟩ := T.zero_incline_far_facet hb0 ha1 j
  have hβji_sw1 : T.swap.β j i = 1 := hcus.2.2.2
  have hβjk_sw0 : T.swap.β j k = 0 := hcus.1.1.2.2.2 k hkj hik.symm
  have hhas_i : T.swap.HasNondiagSingleton P Q i :=
    ⟨j, (T.isOrdinary_swap P Q j).mpr (hall j), Or.inl hcus.1⟩
  have huniq := (T.swap.match_receivers_1_unique (P := P) (Q := Q) hb1 hc0).1
  -- Key fact: `¬ T.swap.HasDiagonal M j` on BOTH `P` and `Q` (by testing `T.wLift M k`).
  have hno_diag_j : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ¬ T.swap.HasDiagonal M j := by
    intro M _ ⟨g, γ, hdiag⟩
    obtain ⟨hwk_eq, hwk_in⟩ := T.wLift_eq_purePt M k
    have hnn := hwk_in g
    rw [hdiag.2] at hnn
    have hwt : D M T.swap.xRay (T.wLift M k) = 1 := by
      change D M T.tRay _ = 1; rw [hwk_eq, T.D_tRay_purePt]
    have hwx : D M T.swap.tRay (T.wLift M k) = T.xLen M k + T.p k := by
      change D M T.xRay _ = _; rw [hwk_eq, T.D_xRay_purePt]
    have hwj : D M (T.swap.yRay j) (T.wLift M k) = 0 := by
      change D M (T.yRay j) _ = 0; rw [hwk_eq, T.D_yRay_purePt_ne M hkj.symm]
    have hE := M.edgeLength_pos (T.swap.wCone j) (T.swap.wTIdx j)
    have hA := T.swap.xLen_pos M j
    have haM := T.a_pos M
    have hB := hxLen_M M
    have hxk := hxShift M k
    have hpk := hpShift k
    rw [hwt, hwx, hwj] at hnn
    nlinarith
  -- Label `i` has `1 ≤ T.swap.β i k` at ANY stop (level-0 or level-1) on `M ∈ {P, Q}`.
  have hβik_at_stop : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → T.swap.IsStop M i →
      1 ≤ T.swap.β i k := by
    intro M hM hstop_i
    have hβnn := T.swap.primary_beta_nonneg hb1 hc0 hzero_sw hM
      ((T.isOrdinary_swap P Q i).mpr (hall i)) hstop_i
    have hmaxM : T.swap.MaxXAtT0GeTwo M := by rcases hM with rfl | rfl; exact hmaxP; exact hmaxQ
    have hno2M : ¬ TwoPlanes4D M T.swap.tRay := by rcases hM with rfl | rfl; exact hno2xP; exact hno2xQ
    have hNM : ¬ SumTwoNarrow M := by rcases hM with rfl | rfl; exact hNP; exact hNQ
    by_contra hlt
    have hβik0 : T.swap.β i k = 0 := by have := hβnn k; omega
    obtain ⟨r₀, hr₀i, hβr₀⟩ := T.swap.primary_beta_not_both_zero M hmaxM hno2M hNM hstop_i
    have hr₀k : r₀ ≠ k := fun e => hβr₀ (e ▸ hβik0)
    have hr₀j : r₀ = j := by omega
    subst r₀
    have hβij1 : 1 ≤ T.swap.β i j := by have := hβnn j; omega
    by_cases hp_m1 : T.swap.p i = -1
    · rcases hstop_i with h0 | h1
      · have hi11 : InP M (T.swap.purePt M i 1 1) := by
          have h := (T.isOrdinary_swap P Q i).mpr (hall i); rcases hM with rfl | rfl; exact h.1; exact h.2
        have := T.swap.pure_end1_ge_one M hi11; unfold IsStop0 at h0; omega
      · have hx2 : T.swap.xLen M i = 2 := by unfold IsStop1 at h1; omega
        refine hno_diag_j M hM ⟨T.swap.primRay i, T.swap.β i j, hβij1, fun p => ?_⟩
        rw [T.swap.D_primRay_eq, hx2, hp_m1, fin3_sum_three hij.symm hik.symm hkj.symm,
          T.swap.β_self, hβik0]
        ring
    · have hsing_j : T.swap.IsNondiagSingleton M i j :=
        ⟨⟨hij.symm, hstop_i, hβij1, fun v hvi hvj => by
          have hvk : v = k := by omega
          rw [hvk]; exact hβik0⟩, hp_m1⟩
      have hhas_j : T.swap.HasNondiagSingleton P Q j :=
        ⟨i, (T.isOrdinary_swap P Q i).mpr (hall i), by rcases hM with rfl | rfl; exact Or.inl hsing_j; exact Or.inr hsing_j⟩
      exact hij (huniq i j hhas_i hhas_j)
  -- Now prove the transfer for each `(M, x, Y, u)`.
  intro M hM x hx Y hY0 hYi1 hYk1 u
  have hu11 : InP M (T.swap.purePt M u 1 1) := by
    have h := (T.isOrdinary_swap P Q u).mpr (hall u)
    rcases hM with rfl | rfl; exact h.1; exact h.2
  rcases hx with rfl | rfl
  · -- `x = 0`: pure `(2, 0)` unless `IsStop0 M u`.
    by_cases hstop0 : T.swap.IsStop0 M u
    · rcases (show u = j ∨ u = k ∨ u = i by omega) with huj | huk | hui
      · subst u
        obtain ⟨pt, hptM, hpt, hpx, hpti, hpto⟩ :=
          T.swap.transfer_20_of_beta_pos M hij hstop0 (by omega : 1 ≤ T.swap.β j i)
        refine ⟨pt, hptM, hpt, hpx, fun r hrj => ?_⟩
        rcases (show r = i ∨ r = k by omega) with hri | hrk
        · subst r; exact hpti.trans (by exact_mod_cast hYi1)
        · subst r; rw [hpto k hkj hik.symm]; exact_mod_cast hY0 k
      · subst u
        have hβki1 : 1 ≤ T.swap.β k i := by rw [hβk_sw]; omega
        obtain ⟨pt, hptM, hpt, hpx, hpti, hpto⟩ :=
          T.swap.transfer_20_of_beta_pos M hik hstop0 hβki1
        refine ⟨pt, hptM, hpt, hpx, fun r hrk => ?_⟩
        rcases (show r = i ∨ r = j by omega) with hri | hrj
        · subst r; exact hpti.trans (by exact_mod_cast hYi1)
        · subst r; rw [hpto j hkj.symm hij.symm]; exact_mod_cast hY0 j
      · subst u
        have hβik1 := hβik_at_stop M hM (Or.inl hstop0)
        obtain ⟨pt, hptM, hpt, hpx, hptk, hpto⟩ :=
          T.swap.transfer_20_of_beta_pos M hik.symm hstop0 hβik1
        refine ⟨pt, hptM, hpt, hpx, fun r hri => ?_⟩
        rcases (show r = k ∨ r = j by omega) with hrk | hrj
        · subst r; exact hptk.trans (by exact_mod_cast hYk1)
        · subst r; rw [hpto j hij.symm hkj.symm]; exact_mod_cast hY0 j
    · have hge2 : 2 ≤ T.swap.xLen M u := by have := T.swap.xLen_pos M u; unfold IsStop0 at hstop0; omega
      exact ⟨T.swap.purePtR M u 2 0, T.swap.purePtR_mem_xAxis M u (by norm_num) (by exact_mod_cast hge2),
        T.swap.DR_xRay_purePtR M u 2 0, T.swap.DR_tRay_purePtR M u 2 0,
        fun r hru => by rw [T.swap.DR_yRay_purePtR_ne M hru]; exact_mod_cast hY0 r⟩
  · -- `x = 1`: pure `(2, 1)` unless `IsStop1 M u`.
    by_cases hstop1 : T.swap.IsStop1 M u
    · rcases (show u = j ∨ u = k ∨ u = i by omega) with huj | huk | hui
      · subst u
        by_cases hnc : ¬ T.swap.CollapsesAt M j i hij
        · obtain ⟨pt, hptM, hpt, hpx, hpti, hpto⟩ :=
            T.swap.transfer_21_of_noncollapsed M hij hstop1 (by omega : 1 ≤ T.swap.β j i) hnc
          refine ⟨pt, hptM, hpt, hpx, fun r hrj => ?_⟩
          rcases (show r = i ∨ r = k by omega) with hri | hrk
          · subst r; exact hpti.trans (by exact_mod_cast hYi1)
          · subst r; rw [hpto k hkj hik.symm]; exact_mod_cast hY0 k
        · push Not at hnc
          have hβnn := T.swap.primary_beta_nonneg hb1 hc0 hzero_sw hM
            ((T.isOrdinary_swap P Q j).mpr (hall j)) (Or.inr hstop1)
          obtain ⟨_, _, _, _, _, hβj_eq', _, _⟩ :=
            T.zero_collapse_secRay_eq_W hb0 hc hall hM hij hstop1 hnc
          have hηi : T.swap.ηSec j i = T.swap.qSec j - 1 := by rw [← hβj_eq' i, hβji_eq]
          have hηk : T.swap.ηSec j k = T.swap.cSec0 j k := by rw [← hβj_eq' k, hβjk_eq]
          have herase : Finset.univ.erase j = {i, k} := by
            ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hrj; omega
            · rintro (rfl | rfl)
              · exact hij
              · exact hkj
          refine (T.swap.collapse_capacity M hb1 hc0 hij hu11 hstop1 hnc hβnn Y (fun r _ => hY0 r)).mpr ⟨?_, ?_⟩
          · rw [herase, Finset.sum_pair hik, hcus.2.2.2, hβjk_sw0]; omega
          · rw [herase, Finset.sum_pair hik, hηi, hηk]; nlinarith
      · subst u
        have hnc : ¬ T.swap.CollapsesAt M k i hik := fun hcol =>
          T.zero_no_collapse_of_beta_pos hb0 hc ha1 hall (j := j) (u := k) (by omega) hM hik ⟨hstop1, hcol⟩
        have hβki1 : 1 ≤ T.swap.β k i := by rw [hβk_sw]; omega
        obtain ⟨pt, hptM, hpt, hpx, hpti, hpto⟩ :=
          T.swap.transfer_21_of_noncollapsed M hik hstop1 hβki1 hnc
        refine ⟨pt, hptM, hpt, hpx, fun r hrk => ?_⟩
        rcases (show r = i ∨ r = j by omega) with hri | hrj
        · subst r; exact hpti.trans (by exact_mod_cast hYi1)
        · subst r; rw [hpto j hkj.symm hij.symm]; exact_mod_cast hY0 j
      · subst u
        have hβik1 := hβik_at_stop M hM (Or.inr hstop1)
        have hβnn := T.swap.primary_beta_nonneg hb1 hc0 hzero_sw hM
          ((T.isOrdinary_swap P Q i).mpr (hall i)) (Or.inr hstop1)
        -- Obtain `pt` with `y_k(pt) ≤ 1` and `y_j(pt) = 0`.
        obtain ⟨pt, hptM, hpt, hpx, hptk, hptj⟩ :
            ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = 1 ∧
              DR M (T.swap.yRay k) pt ≤ 1 ∧ DR M (T.swap.yRay j) pt = 0 := by
          by_cases hp_m1 : T.swap.p i = -1
          · have hnc : ¬ T.swap.CollapsesAt M i k hik.symm := fun hcol => by
              have hp0 := (T.swap.collapse_geometry M (by omega) hc0 hik.symm hu11 hstop1 hcol).2.2.2.2.1
              omega
            obtain ⟨pt, hptM, hpt, hpx, hptk, hpto⟩ :=
              T.swap.transfer_21_of_noncollapsed M hik.symm hstop1 hβik1 hnc
            exact ⟨pt, hptM, hpt, hpx, hptk, hpto j hij.symm hkj.symm⟩
          · have hβij1 : 1 ≤ T.swap.β i j := by
              by_contra hlt
              have hβij0 : T.swap.β i j = 0 := by have := hβnn j; omega
              have hsing_k : T.swap.IsNondiagSingleton M i k :=
                ⟨⟨hik.symm, Or.inr hstop1, hβik1, fun v hvi hvk => by
                  have hvj : v = j := by omega
                  rw [hvj]; exact hβij0⟩, hp_m1⟩
              have hhas_k : T.swap.HasNondiagSingleton P Q k :=
                ⟨i, (T.isOrdinary_swap P Q i).mpr (hall i),
                  by rcases hM with rfl | rfl; exact Or.inl hsing_k; exact Or.inr hsing_k⟩
              exact hik (huniq i k hhas_i hhas_k)
            by_cases hq2 : 2 ≤ T.swap.qSec j
            · have hnc : ¬ T.swap.CollapsesAt M i k hik.symm := fun hcol =>
                T.zero_no_collapse_of_beta_pos hb0 hc ha1 hall (j := j) (u := i)
                  (by rw [hβji_eq]; omega) hM hik.symm ⟨hstop1, hcol⟩
              obtain ⟨pt, hptM, hpt, hpx, hptk, hpto⟩ :=
                T.swap.transfer_21_of_noncollapsed M hik.symm hstop1 hβik1 hnc
              exact ⟨pt, hptM, hpt, hpx, hptk, hpto j hij.symm hkj.symm⟩
            · have hq_eq1 : T.swap.qSec j = 1 := by omega
              have hBP2 : T.xLen P j = 2 := by
                have hlt1 := (T.swap.collapse_geometry P (by omega) hc0 hij
                  ((T.isOrdinary_swap P Q j).mpr (hall j)).1 hcus.2.1 hcus.2.2.1).1
                have := hxLen_M P; rw [hlt1, hxLenP1, hq_eq1] at this; omega
              have hdiag_P : T.swap.IsDiagonal P k (T.primRay j) (T.swap.cSec0 j k) :=
                ⟨hh_pos, fun p => by
                  rw [T.D_primRay_eq, hBP2, hpj_eq, hq_eq1, fin3_sum_three hij hkj hik,
                    T.β_self, hβji_eq, hβjk_eq, hq_eq1]
                  change _ = 2 - D P T.tRay p - D P T.xRay p + T.swap.cSec0 j k * D P (T.yRay k) p
                  ring⟩
              exact (T.swap.match_receivers_3 hb1 hc0 hzero_sw (Or.inl rfl) hM
                ((T.isOrdinary_swap P Q i).mpr (hall i)) hik.symm hij.symm hkj.symm hdiag_P).1
                ⟨hstop1, hβik1, hβij1⟩
        refine ⟨pt, hptM, hpt, hpx, fun r hri => ?_⟩
        rcases (show r = k ∨ r = j by omega) with hrk | hrj
        · subst r; exact hptk.trans (by exact_mod_cast hYk1)
        · subst r; rw [hptj]; exact_mod_cast hY0 j
    · have hge2 : 2 ≤ T.swap.xLen M u + T.swap.p u := by
        have := T.swap.pure_end1_ge_one M hu11; unfold IsStop1 at hstop1; omega
      exact ⟨T.swap.purePtR M u 2 1,
        T.swap.pure_interval_t1 M hu11 (by norm_num) (by exact_mod_cast hge2),
        T.swap.DR_xRay_purePtR M u 2 1, T.swap.DR_tRay_purePtR M u 2 1,
        fun r hru => by rw [T.swap.DR_yRay_purePtR_ne M hru]; exact_mod_cast hY0 r⟩

/-- **Section 11.4, Case 2 (`zero_grow_case2_box`):**
    At a collapsed unit singleton `T = 1 - t + y_i` on `P` with `h = cSec0 j k ≥ 1` and `H_i ≥ 3`,
    `zeroGrow2` places a box at `j`, and `plainTri` (on `T.swap`) places a box at `i` and at `k`! -/
private lemma zero_grow_case2_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hmaxP : T.swap.MaxXAtT0GeTwo P) (hmaxQ : T.swap.MaxXAtT0GeTwo Q)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (hh_pos : 1 ≤ T.swap.cSec0 j k)
    (hHi3 : 3 ≤ D (P.add Q) (T.yRay i) z) (l : Fin 3) :
    HasBoxAt P Q z (T.baseCone l) := by
  obtain ⟨_, _, _, hq1, hpj_eq, _, hd_nn, hxLen_M⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j).1
  have htrans := T.zero_grow_case2_transfers hb0 hc ha1 hno2xP hno2xQ hmaxP hmaxQ hNP hNQ hall
    hij hkj hik hcus hh_pos
  -- Strip helper: for `t, x ∈ {0, 1}` and nonnegative `Y` summing to `a M + c * t`, point lies in `M.toSet`.
  have hstrip_01 : ∀ (M : SmoothPolytopeD F) (t x : ℤ) (Y : Fin 3 → ℤ),
      0 ≤ t → t ≤ 1 → (x = 0 ∨ x = 1) → (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = T.a M + T.c * t →
      ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = (t : ℝ) ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
        ∀ r : Fin 3, DR M (T.swap.yRay r) pt = (Y r : ℝ) := by
    intro M t x Y ht0 ht1 hx01 hY0 hYsum
    have hE := M.edgeLength_pos (T.swap.wCone j) (T.swap.wTIdx j)
    have hA := T.swap.xLen_pos M j
    have hB := hxLen_M M
    have hsum_nn : 0 ≤ ∑ r : Fin 3, T.β j r * Y r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hd_nn r) (hY0 r)
    have hcap : x ≤ T.xLen M j + T.p j * t + ∑ r : Fin 3, T.β j r * Y r := by
      have hx_le1 : x ≤ 1 := by omega
      rw [hpj_eq]
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> nlinarith
    have hcap_r : (x : ℝ) ≤ (T.xLen M j : ℝ) + (T.p j : ℝ) * (t : ℝ) +
        ∑ r : Fin 3, (T.β j r : ℝ) * (Y r : ℝ) := by
      have h1 : (x : ℝ) ≤ ((T.xLen M j + T.p j * t + ∑ r : Fin 3, T.β j r * Y r : ℤ) : ℝ) := by
        exact_mod_cast hcap
      push_cast at h1; linarith
    obtain ⟨pt, hptM, hpx, hpt, hpy⟩ := hstrip M (t : ℝ) (x : ℝ) (fun r => (Y r : ℝ))
      (by exact_mod_cast ht0) (by exact_mod_cast ht1) (fun r => by exact_mod_cast hY0 r)
      (by have h1 : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a M + T.c * t : ℤ) : ℝ) := by exact_mod_cast hYsum
          push_cast at h1; linarith)
      (by exact_mod_cast (by omega : 0 ≤ x)) hcap_r
    exact ⟨pt, hptM, hpt, hpx, hpy⟩
  -- `t = 2` helper: for `x ∈ {0, 1}`, nonnegative `Y` with `1 ≤ Y i`, `1 ≤ Y k`, point lies in `M.toSet`.
  have hslice_t2 : ∀ (M : SmoothPolytopeD F), (M = P ∨ M = Q) →
      ∀ (x : ℤ), (x = 0 ∨ x = 1) → ∀ (Y : Fin 3 → ℤ),
        (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = T.a M + T.c * 2 → 1 ≤ Y i → 1 ≤ Y k →
        ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
          ∀ r : Fin 3, DR M (T.swap.yRay r) pt = (Y r : ℝ) := by
    intro M hM x hx01 Y hY0 hYsum hYi1 hYk1
    have hYsum_sw : ∑ r : Fin 3, Y r = T.swap.a M + T.swap.b * 2 + T.swap.c * x := by
      rw [T.a_swap]; change ∑ r : Fin 3, Y r = T.a M + T.c * 2 + T.b * x; rw [hb0, hYsum]; ring
    have htot_sw : 1 ≤ T.swap.a M + T.swap.b * 2 + T.swap.c * x := by
      rw [T.a_swap]; change 1 ≤ T.a M + T.c * 2 + T.b * x; have := T.a_pos M; rw [hb0]; omega
    exact T.swap.exists_int_of_transfer_test M 2 x Y hY0 hYsum_sw htot_sw
      fun u _ => htrans M hM x hx01 Y hY0 hYi1 hYk1 u
  rcases (show l = j ∨ l = i ∨ l = k by omega) with hlj | hli | hlk
  · -- `l = j`: `zeroGrow2` (`π := T.swap.chartPerm j i k`, cost `(2, 1, 2, 1)` on `(t, x, y_i, y_k)`).
    subst l
    let π := T.swap.chartPerm j i k hij hkj hik
    have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
        InP M (chartPt M (T.swap.baseCone j) (fun idx => zeroGrow2.pCorner S (π.symm idx))) := by
      intro M hM S
      have hzc := zeroGrow2_corners S; dsimp only at hzc
      change InP M (chartPt M (T.swap.baseCone j) (fun idx => corner zeroGrow2.p_sh zeroGrow2.steps S (π.symm idx)))
      generalize corner zeroGrow2.p_sh zeroGrow2.steps S = c at hzc ⊢
      obtain ⟨ht0, ht2, hx01, hi0, hi2, hk01, hct0, hct1, hct2⟩ := hzc
      apply T.swap.inP_baseCone_of_slice M j i k hij hkj hik c
      let Y : Fin 3 → ℤ := fun r =>
        if r = i then c 2 else if r = k then c 3 else T.a M + T.c * c 0 - c 2 - c 3
      have hYi : Y i = c 2 := by simp [Y]
      have hYk : Y k = c 3 := by simp [Y, hik.symm]
      have hYj : Y j = T.a M + T.c * c 0 - c 2 - c 3 := by simp [Y, hij.symm, hkj.symm]
      have haM := T.a_pos M
      have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 0 := by
        rw [fin3_sum_three hij hkj hik, hYj, hYi, hYk]; ring
      have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
        rcases (show r = j ∨ r = i ∨ r = k by omega) with hrj | hri | hrk
        · subst hrj; rw [hYj]
          rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with h0 | h1 | h2
          · have := hct0 h0; rw [h0]; omega
          · have := hct1 h1; rw [h1]; omega
          · have := hct2 h2; rw [h2]; omega
        · subst hri; rw [hYi]; omega
        · subst hrk; rw [hYk]; omega
      by_cases ht_le1 : c 0 ≤ 1
      · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hstrip_01 M (c 0) (c 1) Y ht0 ht_le1 hx01 hY0 hYsum
        exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy k, hYk]⟩
      · have ht_eq2 : c 0 = 2 := by omega
        have ⟨hi12, hk1⟩ := hct2 ht_eq2
        obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hslice_t2 M hM (c 1) hx01 Y hY0 (by rw [← ht_eq2]; exact hYsum)
          (by rw [hYi]; omega) (by rw [hYk]; omega)
        exact ⟨pt, hptM, by rw [ht_eq2]; simpa using hpt, hpx, by rw [hpy i, hYi], by rw [hpy k, hYk]⟩
    refine ⟨zeroGrow2, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
    fin_cases u
    · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone j) (T.swap.xIdx j)) z
      rw [T.swap.coneRays_xIdx]; change 2 ≤ D (P.add Q) T.tRay z; omega
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone j) (T.swap.tIdx j)) z
      rw [T.swap.coneRays_tIdx]; exact hpos T.xRay
    · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone j) (T.swap.yIdx j i hij)) z
      rw [T.swap.coneRays_yIdx]; change 2 ≤ D (P.add Q) (T.yRay i) z; omega
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone j) (T.swap.yIdx j k hkj)) z
      rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay k)
  · -- `l = i`: `plainTri` on `T.swap` shearing `k` (`π := T.swap.chartPerm i k j`).
    subst l
    let π := T.swap.chartPerm i k j hik.symm hij.symm hkj
    have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
        InP M (chartPt M (T.swap.baseCone i) (fun idx => plainTri.pCorner S (π.symm idx))) := by
      intro M hM S
      have hpc := plainTri_corners S; dsimp only at hpc
      change InP M (chartPt M (T.swap.baseCone i) (fun idx => corner plainTri.p_sh plainTri.steps S (π.symm idx)))
      generalize corner plainTri.p_sh plainTri.steps S = c at hpc ⊢
      obtain ⟨ht0, ht2, hx01, hk01, hj01, hkt, htk⟩ := hpc
      apply T.swap.inP_baseCone_of_slice M i k j hik.symm hij.symm hkj c
      let Y : Fin 3 → ℤ := fun r =>
        if r = k then c 2 else if r = j then c 3 else T.a M + T.c * c 0 - c 2 - c 3
      have hYk : Y k = c 2 := by simp [Y]
      have hYj : Y j = c 3 := by simp [Y, hkj.symm]
      have hYi : Y i = T.a M + T.c * c 0 - c 2 - c 3 := by simp [Y, hik, hij]
      have haM := T.a_pos M
      have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 0 := by
        rw [fin3_sum_three hik.symm hij.symm hkj, hYi, hYk, hYj]; ring
      have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
        rcases (show r = i ∨ r = k ∨ r = j by omega) with hri | hrk | hrj
        · subst hri; rw [hYi]
          rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with h0 | h1 | h2
          · rw [h0]; omega
          · rw [h1]; omega
          · rw [h2]; omega
        · subst hrk; rw [hYk]; omega
        · subst hrj; rw [hYj]; omega
      by_cases ht_le1 : c 0 ≤ 1
      · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hstrip_01 M (c 0) (c 1) Y ht0 ht_le1 hx01 hY0 hYsum
        exact ⟨pt, hptM, hpt, hpx, by rw [hpy k, hYk], by rw [hpy j, hYj]⟩
      · have ht_eq2 : c 0 = 2 := by omega
        obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hslice_t2 M hM (c 1) hx01 Y hY0 (by rw [← ht_eq2]; exact hYsum)
          (by rw [hYi, ht_eq2]; omega) (by rw [hYk]; omega)
        exact ⟨pt, hptM, by rw [ht_eq2]; simpa using hpt, hpx, by rw [hpy k, hYk], by rw [hpy j, hYj]⟩
    refine ⟨plainTri, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
    fin_cases u
    · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.xIdx i)) z
      rw [T.swap.coneRays_xIdx]; change 2 ≤ D (P.add Q) T.tRay z; omega
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.tIdx i)) z
      rw [T.swap.coneRays_tIdx]; exact hpos T.xRay
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.yIdx i k hik.symm)) z
      rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay k)
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.yIdx i j hij.symm)) z
      rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay j)
  · -- `l = k`: `plainTri` on `T.swap` shearing `i` (`π := T.swap.chartPerm k i j`).
    subst l
    let π := T.swap.chartPerm k i j hik hkj.symm hij
    have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
        InP M (chartPt M (T.swap.baseCone k) (fun idx => plainTri.pCorner S (π.symm idx))) := by
      intro M hM S
      have hpc := plainTri_corners S; dsimp only at hpc
      change InP M (chartPt M (T.swap.baseCone k) (fun idx => corner plainTri.p_sh plainTri.steps S (π.symm idx)))
      generalize corner plainTri.p_sh plainTri.steps S = c at hpc ⊢
      obtain ⟨ht0, ht2, hx01, hi01, hj01, hit, hti⟩ := hpc
      apply T.swap.inP_baseCone_of_slice M k i j hik hkj.symm hij c
      let Y : Fin 3 → ℤ := fun r =>
        if r = i then c 2 else if r = j then c 3 else T.a M + T.c * c 0 - c 2 - c 3
      have hYi : Y i = c 2 := by simp [Y]
      have hYj : Y j = c 3 := by simp [Y, hij.symm]
      have hYk : Y k = T.a M + T.c * c 0 - c 2 - c 3 := by simp [Y, hik.symm, hkj]
      have haM := T.a_pos M
      have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 0 := by
        rw [fin3_sum_three hik hkj.symm hij, hYk, hYi, hYj]; ring
      have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
        rcases (show r = k ∨ r = i ∨ r = j by omega) with hrk | hri | hrj
        · subst hrk; rw [hYk]
          rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with h0 | h1 | h2
          · rw [h0]; omega
          · rw [h1]; omega
          · rw [h2]; omega
        · subst hri; rw [hYi]; omega
        · subst hrj; rw [hYj]; omega
      by_cases ht_le1 : c 0 ≤ 1
      · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hstrip_01 M (c 0) (c 1) Y ht0 ht_le1 hx01 hY0 hYsum
        exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy j, hYj]⟩
      · have ht_eq2 : c 0 = 2 := by omega
        obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hslice_t2 M hM (c 1) hx01 Y hY0 (by rw [← ht_eq2]; exact hYsum)
          (by rw [hYi]; omega) (by rw [hYk, ht_eq2]; omega)
        exact ⟨pt, hptM, by rw [ht_eq2]; simpa using hpt, hpx, by rw [hpy i, hYi], by rw [hpy j, hYj]⟩
    refine ⟨plainTri, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
    fin_cases u
    · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone k) (T.swap.xIdx k)) z
      rw [T.swap.coneRays_xIdx]; change 2 ≤ D (P.add Q) T.tRay z; omega
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone k) (T.swap.tIdx k)) z
      rw [T.swap.coneRays_tIdx]; exact hpos T.xRay
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone k) (T.swap.yIdx k i hik)) z
      rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay i)
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone k) (T.swap.yIdx k j hkj.symm)) z
      rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay j)

/-- **Section 11.4, Case 3 Helper (`zero_grow_case3_transfers`):**
    At a collapsed unit singleton `T = 1 - t + y_i` on `P` with `h = cSec0 j k = 0`, we have:
    1. `2 ≤ T.swap.qSec j`,
    2. For `M ∈ {P, Q}`: `T.swap.xLen M j = 1 → 3 ≤ T.a M + T.c`,
    3. For `M ∈ {P, Q}`, `x ∈ {0, 1}`, and nonnegative `Y` satisfying `1 ≤ Y j + Y k` and
       `(T.swap.xLen M j = 1 → 2 ≤ Y i)`, EVERY label `u : Fin 3` has a real transfer at `(t = 2, x)`. -/
private lemma zero_grow_case3_transfers (T : TriConfig F) {P Q : SmoothPolytopeD F}
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hmaxP : T.swap.MaxXAtT0GeTwo P) (hmaxQ : T.swap.MaxXAtT0GeTwo Q)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (hh0 : T.swap.cSec0 j k = 0) :
    (∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → T.swap.xLen M j = 1 → 3 ≤ T.a M + T.c) ∧
    (∀ (M : SmoothPolytopeD F), (M = P ∨ M = Q) →
      ∀ (x : ℤ), (x = 0 ∨ x = 1) → ∀ (Y : Fin 3 → ℤ),
        (∀ r : Fin 3, 0 ≤ Y r) → 1 ≤ Y j + Y k → (T.swap.xLen M j = 1 → 2 ≤ Y i) →
        ∀ u : Fin 3, ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
          ∀ r : Fin 3, r ≠ u → DR M (T.swap.yRay r) pt ≤ (Y r : ℝ)) := by
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hzero_sw : T.swap.c = 0 → ∀ r : Fin 3, T.swap.IsOrdinary P Q r :=
    fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r)
  obtain ⟨hsec_j, hxLenP1, hpj_sw0, hq1, hpj_eq, _, _, hxLen_M⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  obtain ⟨hsec_k, _, hβji_eq, hβjk_eq⟩ :=
    T.zero_cus_secRay_k_eq_W hb0 hc ha1 hall hij hkj hik hcus
  obtain ⟨_, _, hpk_sw, hβk_sw, hAx_k⟩ :=
    T.swap.match_receivers_1 hb1 hc0 (Or.inl rfl) ((T.isOrdinary_swap P Q j).mpr (hall j))
      hkj hik.symm hcus.1
  obtain ⟨_, _, hpShift, hβShift⟩ := T.zero_incline_far_facet hb0 ha1 j
  have hβji_sw1 : T.swap.β j i = 1 := hcus.2.2.2
  have hβjk_sw0 : T.swap.β j k = 0 := hcus.1.1.2.2.2 k hkj hik.symm
  have hβjk_orig0 : T.β j k = 0 := by rw [hβjk_eq, hh0]
  -- Step 1: `2 ≤ T.swap.qSec j` (else `W + x + t = 2` on `P`, giving `SumTwoNarrow P`).
  have hq2 : 2 ≤ T.swap.qSec j := by
    by_contra hlt
    have hq_eq1 : T.swap.qSec j = 1 := by omega
    have hlt1 := (T.swap.collapse_geometry P (by omega) hc0 hij
      ((T.isOrdinary_swap P Q j).mpr (hall j)).1 hcus.2.1 hcus.2.2.1).1
    have hBP2 : T.xLen P j = 2 := by have := hxLen_M P; rw [hlt1, hxLenP1, hq_eq1] at this; omega
    have hW_ne_x : T.primRay j ≠ T.xRay := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.xIdx j) (by rw [T.coneRays_xIdx j, ← e]; rfl)
    have hW_ne_t : T.primRay j ≠ T.tRay := fun e =>
      oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j) (by rw [T.coneRays_tIdx j, ← e]; rfl)
    refine hNP (sumTwoNarrow_of_three hW_ne_x hW_ne_t T.xRay_ne_tRay fun p => ?_)
    have h1 := T.D_primRay_eq P j p
    rw [hBP2, hpj_eq, hq_eq1, fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_orig0, hq_eq1] at h1
    omega
  -- Step 2: `A_M = 1 → 3 ≤ T.a M + T.c` (else `T_ray + y_j + y_k = 2` on `M`, giving `SumTwoNarrow M`).
  have hnarrow_A1 : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → T.swap.xLen M j = 1 → 3 ≤ T.a M + T.c := by
    intro M hM hAM1
    by_contra hlt
    have ha1_M : T.a M = 1 := by have := T.a_pos M; omega
    have hc1 : T.c = 1 := by omega
    have hNM : ¬ SumTwoNarrow M := by rcases hM with rfl | rfl; exact hNP; exact hNQ
    have hT_ne_yj : T.swap.primRay j ≠ T.yRay j := fun e => by
      have h1 := T.swap.D_primRay_eq M j (M.vertex (T.baseCone k))
      rw [e, ← T.coneRays_yIdx k j hkj.symm, D_tight, hAM1, hpj_sw0] at h1
      have ht0 : D M T.swap.xRay (M.vertex (T.baseCone k)) = 0 := by
        change D M T.tRay _ = 0; rw [← T.coneRays_tIdx k, D_tight]
      have hi0 : D M (T.swap.yRay i) (M.vertex (T.baseCone k)) = 0 := by
        change D M (T.yRay i) _ = 0; rw [← T.coneRays_yIdx k i hik, D_tight]
      rw [ht0, fin3_sum_three hij hkj hik, T.swap.β_self, hcus.2.2.2, hβjk_sw0, hi0] at h1; omega
    have hT_ne_yk : T.swap.primRay j ≠ T.yRay k := fun e =>
      oppRay_ne_coneRays F (T.swap.baseCone j) (T.swap.xIdx j) (T.swap.yIdx j k hkj)
        (by rw [T.swap.coneRays_yIdx j k hkj]; exact e.symm)
    have hyj_ne_yk : T.yRay j ≠ T.yRay k := fun e => hkj (T.yRay_injective e).symm
    refine hNM (sumTwoNarrow_of_three hT_ne_yj hT_ne_yk hyj_ne_yk fun p => ?_)
    have hT := T.swap.D_primRay_eq M j p
    rw [hAM1, hpj_sw0, fin3_sum_three hij hkj hik, T.swap.β_self, hcus.2.2.2, hβjk_sw0] at hT
    have hm := T.mass_sum M p
    rw [fin3_sum_three hij hkj hik, ha1_M, hb0, hc1] at hm
    have htx : D M T.swap.xRay p = D M T.tRay p := rfl
    have hti : D M (T.swap.yRay i) p = D M (T.yRay i) p := rfl
    rw [htx, hti] at hT; omega
  -- Step 3: `¬ T.swap.HasDiagonal M u` for BOTH `u ∈ {j, k}` on BOTH `P, Q`.
  have hno_diag_jk : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) →
      ∀ u : Fin 3, u ≠ i → ¬ T.swap.HasDiagonal M u := by
    intro M hM u hui ⟨g, γ, hdiag⟩
    obtain ⟨v, hvi, hvu, _⟩ := fin3_third hui
    have hv11 : InP M (T.swap.purePt M v 1 1) := by
      have h := (T.isOrdinary_swap P Q v).mpr (hall v)
      rcases hM with rfl | rfl; exact h.1; exact h.2
    have hpv0 : T.swap.p v = 0 := by
      rcases (show v = j ∨ v = k by omega) with rfl | rfl; exact hpj_sw0; rw [hpk_sw, hpj_sw0]
    have hsec_v : T.swap.secRay v = T.primRay j := by
      rcases (show v = j ∨ v = k by omega) with rfl | rfl; exact hsec_j; exact hsec_k
    rcases T.swap.diagonal_char_at_ordinary M hvu.symm hv11 hdiag with ⟨_, hp_m1, _, _, _⟩ | ⟨_, _, _, hg_sec⟩
    · omega
    · have hg_W : g = T.primRay j := hg_sec.trans hsec_v
      have hev0 := hdiag.2 (M.vertex (T.baseCone v))
      rw [hg_W, T.D_primRay_eq, hpj_eq, fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_orig0] at hev0
      have h0x : D M T.xRay (M.vertex (T.baseCone v)) = 0 := by rw [← T.coneRays_xIdx v, D_tight]
      have h0t : D M T.tRay (M.vertex (T.baseCone v)) = 0 := by rw [← T.coneRays_tIdx v, D_tight]
      have h0i : D M (T.yRay i) (M.vertex (T.baseCone v)) = 0 := by
        rw [← T.coneRays_yIdx v i hvi.symm, D_tight]
      have h0u : D M (T.swap.yRay u) (M.vertex (T.baseCone v)) = 0 := by
        change D M (T.yRay u) _ = 0; rw [← T.coneRays_yIdx v u hvu.symm, D_tight]
      have h0x' : D M T.swap.tRay (M.vertex (T.baseCone v)) = 0 := h0x
      have h0t' : D M T.swap.xRay (M.vertex (T.baseCone v)) = 0 := h0t
      rw [h0x, h0t, h0i, h0x', h0t', h0u] at hev0
      have hev1 := hdiag.2 (T.purePt M v 0 1)
      rw [hg_W, T.D_primRay_eq, hpj_eq, fin3_sum_three hij hkj hik, T.β_self, hβji_eq, hβjk_orig0,
        T.D_xRay_purePt, T.D_tRay_purePt, T.D_yRay_purePt_ne M hvi.symm] at hev1
      have h1x' : D M T.swap.tRay (T.purePt M v 0 1) = 0 := T.D_xRay_purePt M v 0 1
      have h1t' : D M T.swap.xRay (T.purePt M v 0 1) = 1 := T.D_tRay_purePt M v 0 1
      have h1u : D M (T.swap.yRay u) (T.purePt M v 0 1) = 0 := T.D_yRay_purePt_ne M hvu.symm 0 1
      rw [h1x', h1t', h1u] at hev1
      omega
  -- Step 4: At ANY stop of `i` on `M ∈ {P, Q}`, BOTH `1 ≤ T.swap.β i j` AND `1 ≤ T.swap.β i k`!
  have hhas_i : T.swap.HasNondiagSingleton P Q i :=
    ⟨j, (T.isOrdinary_swap P Q j).mpr (hall j), Or.inl hcus.1⟩
  have huniq := (T.swap.match_receivers_1_unique (P := P) (Q := Q) hb1 hc0).1
  have hβi_both : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → T.swap.IsStop M i →
      1 ≤ T.swap.β i j ∧ 1 ≤ T.swap.β i k := by
    intro M hM hstop_i
    have hβnn := T.swap.primary_beta_nonneg hb1 hc0 hzero_sw hM
      ((T.isOrdinary_swap P Q i).mpr (hall i)) hstop_i
    have hmaxM : T.swap.MaxXAtT0GeTwo M := by rcases hM with rfl | rfl; exact hmaxP; exact hmaxQ
    have hno2M : ¬ TwoPlanes4D M T.swap.tRay := by rcases hM with rfl | rfl; exact hno2xP; exact hno2xQ
    have hNM : ¬ SumTwoNarrow M := by rcases hM with rfl | rfl; exact hNP; exact hNQ
    have hpos_r : ∀ r : Fin 3, r ≠ i → 1 ≤ T.swap.β i r := by
      intro r hri
      obtain ⟨v, hvi, hvr, _⟩ := fin3_third hri
      by_contra hlt
      have hβir0 : T.swap.β i r = 0 := by have := hβnn r; omega
      obtain ⟨r₀, hr₀i, hβr₀⟩ := T.swap.primary_beta_not_both_zero M hmaxM hno2M hNM hstop_i
      have hr₀r : r₀ ≠ r := fun e => hβr₀ (e ▸ hβir0)
      have hr₀v : r₀ = v := by omega
      subst r₀
      have hβiv1 : 1 ≤ T.swap.β i v := by have := hβnn v; omega
      by_cases hp_m1 : T.swap.p i = -1
      · rcases hstop_i with h0 | h1
        · have hi11 : InP M (T.swap.purePt M i 1 1) := by
            have h := (T.isOrdinary_swap P Q i).mpr (hall i); rcases hM with rfl | rfl; exact h.1; exact h.2
          have := T.swap.pure_end1_ge_one M hi11; unfold IsStop0 at h0; omega
        · have hx2 : T.swap.xLen M i = 2 := by unfold IsStop1 at h1; omega
          refine hno_diag_jk M hM v hvi ⟨T.swap.primRay i, T.swap.β i v, hβiv1, fun p => ?_⟩
          rw [T.swap.D_primRay_eq, hx2, hp_m1, fin3_sum_three hvi hri hvr, T.swap.β_self, hβir0]; ring
      · have hsing_v : T.swap.IsNondiagSingleton M i v :=
          ⟨⟨hvi, hstop_i, hβiv1, fun w hwi hwv => by
            have hwr : w = r := by omega
            rw [hwr]; exact hβir0⟩, hp_m1⟩
        have hhas_v : T.swap.HasNondiagSingleton P Q v :=
          ⟨i, (T.isOrdinary_swap P Q i).mpr (hall i),
            by rcases hM with rfl | rfl; exact Or.inl hsing_v; exact Or.inr hsing_v⟩
        exact hvi (huniq i v hhas_i hhas_v).symm
    exact ⟨hpos_r j hij.symm, hpos_r k hik.symm⟩
  -- Step 5: Assemble the transfers for `(M, x, Y, u)`.
  refine ⟨hnarrow_A1, fun M hM x hx Y hY0 hYjk hYi2 u => ?_⟩
  have hu11 : InP M (T.swap.purePt M u 1 1) := by
    have h := (T.isOrdinary_swap P Q u).mpr (hall u)
    rcases hM with rfl | rfl; exact h.1; exact h.2
  by_cases hui : u = i
  · -- `u = i`: never collapses (`d_i = q - 1 ≥ 1`), and both receivers have `β ≥ 1`, so `1 ≤ Y j + Y k` suffices!
    subst u
    have hpick : ∃ r : Fin 3, r ≠ i ∧ 1 ≤ Y r := by
      by_cases hj1 : 1 ≤ Y j
      · exact ⟨j, hij.symm, hj1⟩
      · exact ⟨k, hik.symm, by omega⟩
    obtain ⟨r₀, hr₀i, hYr₀1⟩ := hpick
    rcases hx with rfl | rfl
    · by_cases hstop0 : T.swap.IsStop0 M i
      · have ⟨hβij, hβik⟩ := hβi_both M hM (Or.inl hstop0)
        have hβr₀ : 1 ≤ T.swap.β i r₀ := by rcases (show r₀ = j ∨ r₀ = k by omega) with rfl | rfl; exact hβij; exact hβik
        obtain ⟨pt, hptM, hpt, hpx, hptr₀, hpto⟩ := T.swap.transfer_20_of_beta_pos M hr₀i hstop0 hβr₀
        refine ⟨pt, hptM, hpt, hpx, fun r hri => ?_⟩
        by_cases hrr₀ : r = r₀
        · subst r; exact hptr₀.trans (by exact_mod_cast hYr₀1)
        · rw [hpto r hri hrr₀]; exact_mod_cast hY0 r
      · have hge2 : 2 ≤ T.swap.xLen M i := by have := T.swap.xLen_pos M i; unfold IsStop0 at hstop0; omega
        exact ⟨T.swap.purePtR M i 2 0, T.swap.purePtR_mem_xAxis M i (by norm_num) (by exact_mod_cast hge2),
          T.swap.DR_xRay_purePtR M i 2 0, T.swap.DR_tRay_purePtR M i 2 0,
          fun r hri => by rw [T.swap.DR_yRay_purePtR_ne M hri]; exact_mod_cast hY0 r⟩
    · by_cases hstop1 : T.swap.IsStop1 M i
      · have ⟨hβij, hβik⟩ := hβi_both M hM (Or.inr hstop1)
        have hβr₀ : 1 ≤ T.swap.β i r₀ := by rcases (show r₀ = j ∨ r₀ = k by omega) with rfl | rfl; exact hβij; exact hβik
        have hnc : ¬ T.swap.CollapsesAt M i r₀ hr₀i := fun hcol =>
          T.zero_no_collapse_of_beta_pos hb0 hc ha1 hall (j := j) (u := i)
            (by rw [hβji_eq]; omega) hM hr₀i ⟨hstop1, hcol⟩
        obtain ⟨pt, hptM, hpt, hpx, hptr₀, hpto⟩ :=
          T.swap.transfer_21_of_noncollapsed M hr₀i hstop1 hβr₀ hnc
        refine ⟨pt, hptM, hpt, hpx, fun r hri => ?_⟩
        by_cases hrr₀ : r = r₀
        · subst r; exact hptr₀.trans (by exact_mod_cast hYr₀1)
        · rw [hpto r hri hrr₀]; exact_mod_cast hY0 r
      · have hge2 : 2 ≤ T.swap.xLen M i + T.swap.p i := by
          have := T.swap.pure_end1_ge_one M hu11; unfold IsStop1 at hstop1; omega
        exact ⟨T.swap.purePtR M i 2 1,
          T.swap.pure_interval_t1 M hu11 (by norm_num) (by exact_mod_cast hge2),
          T.swap.DR_xRay_purePtR M i 2 1, T.swap.DR_tRay_purePtR M i 2 1,
          fun r hri => by rw [T.swap.DR_yRay_purePtR_ne M hri]; exact_mod_cast hY0 r⟩
  · -- `u ∈ {j, k}`: if `2 ≤ A_M`, pure `(2, x)`; if `A_M = 1`, `2 ≤ Y i` suffices!
    have hAu_eq : T.swap.xLen M u = T.swap.xLen M j := by
      rcases (show u = j ∨ u = k by omega) with rfl | rfl; rfl; exact hAx_k M
    have hpu0 : T.swap.p u = 0 := by
      rcases (show u = j ∨ u = k by omega) with rfl | rfl; exact hpj_sw0; rw [hpk_sw, hpj_sw0]
    have hβui1 : T.swap.β u i = 1 := by
      rcases (show u = j ∨ u = k by omega) with rfl | rfl; exact hcus.2.2.2; rw [hβk_sw]; exact hcus.2.2.2
    have hiu : i ≠ u := Ne.symm hui
    by_cases hA1 : T.swap.xLen M j = 1
    · have hYi_ge2 : 2 ≤ Y i := hYi2 hA1
      have hstop0 : T.swap.IsStop0 M u := by unfold IsStop0; omega
      have hstop1 : T.swap.IsStop1 M u := by unfold IsStop1; omega
      rcases hx with rfl | rfl
      · obtain ⟨pt, hptM, hpt, hpx, hpti, hpto⟩ :=
          T.swap.transfer_20_of_beta_pos M hiu hstop0 (by omega : 1 ≤ T.swap.β u i)
        refine ⟨pt, hptM, hpt, hpx, fun r hru => ?_⟩
        by_cases hri : r = i
        · subst r; exact hpti.trans (by exact_mod_cast (by omega : 1 ≤ Y i))
        · rw [hpto r hru hri]; exact_mod_cast hY0 r
      · by_cases hnc : ¬ T.swap.CollapsesAt M u i hiu
        · obtain ⟨pt, hptM, hpt, hpx, hpti, hpto⟩ :=
            T.swap.transfer_21_of_noncollapsed M hiu hstop1 (by omega : 1 ≤ T.swap.β u i) hnc
          refine ⟨pt, hptM, hpt, hpx, fun r hru => ?_⟩
          by_cases hri : r = i
          · subst r; exact hpti.trans (by exact_mod_cast (by omega : 1 ≤ Y i))
          · rw [hpto r hru hri]; exact_mod_cast hY0 r
        · push Not at hnc
          have hβnn := T.swap.primary_beta_nonneg hb1 hc0 hzero_sw hM
            ((T.isOrdinary_swap P Q u).mpr (hall u)) (Or.inr hstop1)
          obtain ⟨_, _, _, _, hpu_orig, hβu_eq, hβu_nn, _⟩ :=
            T.zero_collapse_secRay_eq_W hb0 hc hall hM hiu hstop1 hnc
          have hβju0 : T.β j u = 0 := by
            rcases (show u = j ∨ u = k by omega) with huj | huk
            · rw [huj]; exact T.β_self j
            · rw [huk]; exact hβjk_orig0
          have hqu_eq : T.swap.qSec u = T.swap.qSec j := by
            have h1 := hpShift u; rw [hβju0, hpu_orig, hpj_eq] at h1; omega
          have hηui_eq : T.swap.ηSec u i = T.swap.qSec j - 1 := by
            have h1 := hβShift u i; rw [hβju0, hβji_eq, hβu_eq i] at h1; omega
          obtain ⟨v, hvu, hvi, _⟩ := fin3_third hiu
          have hηuv_nn : 0 ≤ T.swap.ηSec u v := by rw [← hβu_eq v]; exact hβu_nn v
          have herase : Finset.univ.erase u = {i, v} := by
            ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hru; omega
            · rintro (rfl | rfl)
              · exact hiu
              · exact hvu
          refine (T.swap.collapse_capacity M hb1 hc0 hiu hu11 hstop1 hnc hβnn Y (fun r _ => hY0 r)).mpr ⟨?_, ?_⟩
          · rw [herase, Finset.sum_pair hvi.symm, hβui1]
            have h1 : 0 ≤ T.swap.β u v * Y v := mul_nonneg (hβnn v) (hY0 v)
            omega
          · rw [herase, Finset.sum_pair hvi.symm, hqu_eq, hηui_eq]
            have h1 : 0 ≤ T.swap.ηSec u v * Y v := mul_nonneg hηuv_nn (hY0 v)
            have h2 : T.swap.qSec j ≤ (T.swap.qSec j - 1) * Y i := by nlinarith only [hq2, hYi_ge2]
            omega
    · have hA2 : 2 ≤ T.swap.xLen M u := by have := T.swap.xLen_pos M j; omega
      rcases hx with rfl | rfl
      · exact ⟨T.swap.purePtR M u 2 0, T.swap.purePtR_mem_xAxis M u (by norm_num) (by exact_mod_cast hA2),
          T.swap.DR_xRay_purePtR M u 2 0, T.swap.DR_tRay_purePtR M u 2 0,
          fun r hru => by rw [T.swap.DR_yRay_purePtR_ne M hru]; exact_mod_cast hY0 r⟩
      · exact ⟨T.swap.purePtR M u 2 1,
          T.swap.pure_interval_t1 M hu11 (by norm_num) (by exact_mod_cast (by omega : 2 ≤ T.swap.xLen M u + T.swap.p u)),
          T.swap.DR_xRay_purePtR M u 2 1, T.swap.DR_tRay_purePtR M u 2 1,
          fun r hru => by rw [T.swap.DR_yRay_purePtR_ne M hru]; exact_mod_cast hY0 r⟩

/-- **Section 11.4, Case 3b Helper (`zero_grow_case3b_box`):**
    Subcase of Case 3 with `l ≠ i`, `a_Q = 1`, `c = 1`, `2 ≤ a_P`, `2 ≤ A_Q`: `zeroGrow3b`
    (cost `(2, 1, 2, 1)`) places a valid unimodular 4D box at `T.baseCone l`. -/
private lemma zero_grow_case3b_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    {j i k l m : Fin 3} (hli : l ≠ i) (hml : m ≠ l) (hmi : m ≠ i)
    (hHi3 : 3 ≤ D (P.add Q) (T.yRay i) z)
    (haQ1 : T.a Q = 1) (hc1 : T.c = 1) (haP2 : 2 ≤ T.a P) (hAQ2 : 2 ≤ T.swap.xLen Q j)
    (hsum_lm : ∀ Y : Fin 3 → ℤ, Y l + Y m = Y j + Y k)
    (hstrip_01 : ∀ (M : SmoothPolytopeD F) (t x : ℤ) (Y : Fin 3 → ℤ),
      0 ≤ t → t ≤ 1 → (x = 0 ∨ x = 1) → (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = T.a M + T.c * t →
      ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = (t : ℝ) ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
        ∀ r : Fin 3, DR M (T.swap.yRay r) pt = (Y r : ℝ))
    (hslice_t2 : ∀ (M : SmoothPolytopeD F), (M = P ∨ M = Q) →
      ∀ (x : ℤ), (x = 0 ∨ x = 1) → ∀ (Y : Fin 3 → ℤ),
        (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = T.a M + T.c * 2 →
        1 ≤ Y j + Y k → (T.swap.xLen M j = 1 → 2 ≤ Y i) →
        ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
          ∀ r : Fin 3, DR M (T.swap.yRay r) pt = (Y r : ℝ)) :
    HasBoxAt P Q z (T.baseCone l) := by
  let π := T.swap.chartPerm l i m (Ne.symm hli) hml hmi.symm
  have hbox_P : ∀ S : Finset (Fin 4),
      InP P (chartPt P (T.swap.baseCone l) (fun idx => zeroGrow3b.pCorner S (π.symm idx))) := by
    intro S
    have hzc := zeroGrow3b_pCorners S; dsimp only at hzc
    change InP P (chartPt P (T.swap.baseCone l) (fun idx => corner zeroGrow3b.p_sh zeroGrow3b.steps S (π.symm idx)))
    generalize corner zeroGrow3b.p_sh zeroGrow3b.steps S = c at hzc ⊢
    obtain ⟨hx01, hm01, hti⟩ := hzc
    apply T.swap.inP_baseCone_of_slice P l i m (Ne.symm hli) hml hmi.symm c
    let Y : Fin 3 → ℤ := fun r =>
      if r = i then c 2 else if r = m then c 3 else T.a P + T.c * c 0 - c 2 - c 3
    have hYi : Y i = c 2 := by simp [Y]
    have hYm : Y m = c 3 := by simp [Y, hmi]
    have hYl : Y l = T.a P + T.c * c 0 - c 2 - c 3 := by simp [Y, hli, hml.symm]
    have hYsum : ∑ r : Fin 3, Y r = T.a P + T.c * c 0 := by
      rw [fin3_sum_three (Ne.symm hli) hml hmi.symm, hYl, hYi, hYm]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = i ∨ r = m by omega) with hrl | hri | hrm
      · subst r; rw [hYl]
        rcases hti with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2, hc1] <;> omega
      · subst r; rw [hYi]
        rcases hti with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · subst r; rw [hYm]; omega
    have ht01 : 0 ≤ c 0 ∧ c 0 ≤ 1 := by
      rcases hti with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
    obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hstrip_01 P (c 0) (c 1) Y ht01.1 ht01.2 hx01 hY0 hYsum
    exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
  have hbox_Q : ∀ S : Finset (Fin 4),
      InP Q (chartPt Q (T.swap.baseCone l) (fun idx => zeroGrow3b.qCorner S (π.symm idx))) := by
    intro S
    have hzc := zeroGrow3b_qCorners S; dsimp only at hzc
    change InP Q (chartPt Q (T.swap.baseCone l) (fun idx => corner zeroGrow3b.q_sh zeroGrow3b.steps S (π.symm idx)))
    generalize corner zeroGrow3b.q_sh zeroGrow3b.steps S = c at hzc ⊢
    obtain ⟨hx01, hm01, hti⟩ := hzc
    apply T.swap.inP_baseCone_of_slice Q l i m (Ne.symm hli) hml hmi.symm c
    let Y : Fin 3 → ℤ := fun r =>
      if r = i then c 2 else if r = m then c 3 else T.a Q + T.c * c 0 - c 2 - c 3
    have hYi : Y i = c 2 := by simp [Y]
    have hYm : Y m = c 3 := by simp [Y, hmi]
    have hYl : Y l = T.a Q + T.c * c 0 - c 2 - c 3 := by simp [Y, hli, hml.symm]
    have hYsum : ∑ r : Fin 3, Y r = T.a Q + T.c * c 0 := by
      rw [fin3_sum_three (Ne.symm hli) hml hmi.symm, hYl, hYi, hYm]; ring
    have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
      rcases (show r = l ∨ r = i ∨ r = m by omega) with hrl | hri | hrm
      · subst r; rw [hYl]
        rcases hti with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2, haQ1, hc1] <;> omega
      · subst r; rw [hYi]
        rcases hti with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · subst r; rw [hYm]; omega
    rcases hti with ⟨ht1, hi0⟩ | ⟨ht1, hi1⟩ | ⟨ht2, hi1⟩ | ⟨ht2, hi2⟩
    · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hstrip_01 Q (c 0) (c 1) Y (by omega) (by omega) hx01 hY0 hYsum
      exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
    · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hstrip_01 Q (c 0) (c 1) Y (by omega) (by omega) hx01 hY0 hYsum
      exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
    · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hslice_t2 Q (Or.inr rfl) (c 1) hx01 Y hY0
        (by rw [← ht2]; exact hYsum) (by rw [← hsum_lm Y, hYl, hYm, ht2, hi1, haQ1, hc1]; omega)
        (fun h1 => by omega)
      exact ⟨pt, hptM, by rw [ht2]; simpa using hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
    · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hslice_t2 Q (Or.inr rfl) (c 1) hx01 Y hY0
        (by rw [← ht2]; exact hYsum) (by rw [← hsum_lm Y, hYl, hYm, ht2, hi2, haQ1, hc1]; omega)
        (fun h1 => by omega)
      exact ⟨pt, hptM, by rw [ht2]; simpa using hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
  refine ⟨zeroGrow3b, π, hbox_P, hbox_Q, fun u => ?_⟩
  fin_cases u
  · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.xIdx l)) z
    rw [T.swap.coneRays_xIdx]; change 2 ≤ D (P.add Q) T.tRay z; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.tIdx l)) z
    rw [T.swap.coneRays_tIdx]; exact hpos T.xRay
  · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.yIdx l i (Ne.symm hli))) z
    rw [T.swap.coneRays_yIdx]; change 2 ≤ D (P.add Q) (T.yRay i) z; omega
  · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.yIdx l m hml)) z
    rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay m)

/-- **Section 11.4, Case 3 (`zero_grow_case3_box`):**
    At a collapsed unit singleton `T = 1 - t + y_i` on `P` with `h = cSec0 j k = 0` and `H_i ≥ 3`:
    - `l = i`: `plainTri` on `T.swap` places a box at `T.baseCone i`;
    - `l ≠ i` and `3 ≤ a_Q + c`: `zeroGrow3a` (cost `(2, 1, 3, 1)`) places a box at `T.baseCone l`;
    - `l ≠ i` and `a_Q + c ≤ 2`: `zeroGrow3b` (cost `(2, 1, 2, 1)`) places a box at `T.baseCone l`! -/
private lemma zero_grow_case3_box (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hmaxP : T.swap.MaxXAtT0GeTwo P) (hmaxQ : T.swap.MaxXAtT0GeTwo Q)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r)
    {j i k : Fin 3} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k)
    (hcus : T.swap.IsCollapsedUnitSingleton P j i hij)
    (hh0 : T.swap.cSec0 j k = 0)
    (hHi3 : 3 ≤ D (P.add Q) (T.yRay i) z) (l : Fin 3) :
    HasBoxAt P Q z (T.baseCone l) := by
  obtain ⟨_, hxLenP1, _, hq1, hpj_eq, _, hd_nn, hxLen_M⟩ :=
    T.zero_collapse_secRay_eq_W hb0 hc hall (Or.inl rfl) hij hcus.2.1 hcus.2.2.1
  have hstrip := (T.zero_first_strip P Q z hb0 (by omega) ha1 hz j).1
  obtain ⟨hnarrow_A1, htrans⟩ := T.zero_grow_case3_transfers hb0 hc ha1 hno2xP hno2xQ hmaxP hmaxQ
    hNP hNQ hall hij hkj hik hcus hh0
  have haPc3 : 3 ≤ T.a P + T.c := hnarrow_A1 P (Or.inl rfl) hxLenP1
  -- Strip helper for `t ∈ {0, 1}`, `x ∈ {0, 1}`.
  have hstrip_01 : ∀ (M : SmoothPolytopeD F) (t x : ℤ) (Y : Fin 3 → ℤ),
      0 ≤ t → t ≤ 1 → (x = 0 ∨ x = 1) → (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = T.a M + T.c * t →
      ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = (t : ℝ) ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
        ∀ r : Fin 3, DR M (T.swap.yRay r) pt = (Y r : ℝ) := by
    intro M t x Y ht0 ht1 hx01 hY0 hYsum
    have hE := M.edgeLength_pos (T.swap.wCone j) (T.swap.wTIdx j)
    have hA := T.swap.xLen_pos M j
    have hB := hxLen_M M
    have hsum_nn : 0 ≤ ∑ r : Fin 3, T.β j r * Y r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hd_nn r) (hY0 r)
    have hcap : x ≤ T.xLen M j + T.p j * t + ∑ r : Fin 3, T.β j r * Y r := by
      have hx_le1 : x ≤ 1 := by omega
      rw [hpj_eq]
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> nlinarith
    have hcap_r : (x : ℝ) ≤ (T.xLen M j : ℝ) + (T.p j : ℝ) * (t : ℝ) +
        ∑ r : Fin 3, (T.β j r : ℝ) * (Y r : ℝ) := by
      have h1 : (x : ℝ) ≤ ((T.xLen M j + T.p j * t + ∑ r : Fin 3, T.β j r * Y r : ℤ) : ℝ) := by
        exact_mod_cast hcap
      push_cast at h1; linarith
    obtain ⟨pt, hptM, hpx, hpt, hpy⟩ := hstrip M (t : ℝ) (x : ℝ) (fun r => (Y r : ℝ))
      (by exact_mod_cast ht0) (by exact_mod_cast ht1) (fun r => by exact_mod_cast hY0 r)
      (by have h1 : ((∑ r : Fin 3, Y r : ℤ) : ℝ) = ((T.a M + T.c * t : ℤ) : ℝ) := by exact_mod_cast hYsum
          push_cast at h1; linarith)
      (by exact_mod_cast (by omega : 0 ≤ x)) hcap_r
    exact ⟨pt, hptM, hpt, hpx, hpy⟩
  -- `t = 2` helper.
  have hslice_t2 : ∀ (M : SmoothPolytopeD F), (M = P ∨ M = Q) →
      ∀ (x : ℤ), (x = 0 ∨ x = 1) → ∀ (Y : Fin 3 → ℤ),
        (∀ r, 0 ≤ Y r) → ∑ r : Fin 3, Y r = T.a M + T.c * 2 →
        1 ≤ Y j + Y k → (T.swap.xLen M j = 1 → 2 ≤ Y i) →
        ∃ pt ∈ M.toSet, DR M T.swap.xRay pt = 2 ∧ DR M T.swap.tRay pt = (x : ℝ) ∧
          ∀ r : Fin 3, DR M (T.swap.yRay r) pt = (Y r : ℝ) := by
    intro M hM x hx01 Y hY0 hYsum hYjk hYi2
    have hYsum_sw : ∑ r : Fin 3, Y r = T.swap.a M + T.swap.b * 2 + T.swap.c * x := by
      rw [T.a_swap]; change ∑ r : Fin 3, Y r = T.a M + T.c * 2 + T.b * x; rw [hb0, hYsum]; ring
    have htot_sw : 1 ≤ T.swap.a M + T.swap.b * 2 + T.swap.c * x := by
      rw [T.a_swap]; change 1 ≤ T.a M + T.c * 2 + T.b * x; have := T.a_pos M; rw [hb0]; omega
    exact T.swap.exists_int_of_transfer_test M 2 x Y hY0 hYsum_sw htot_sw
      fun u _ => htrans M hM x hx01 Y hY0 hYjk hYi2 u
  by_cases hli : l = i
  · -- Subcase 1: `l = i` → `plainTri` on `T.swap` shearing `j`.
    subst l
    let π := T.swap.chartPerm i j k hij.symm hik.symm hkj.symm
    have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
        InP M (chartPt M (T.swap.baseCone i) (fun idx => plainTri.pCorner S (π.symm idx))) := by
      intro M hM S
      have hpc := plainTri_corners S; dsimp only at hpc
      change InP M (chartPt M (T.swap.baseCone i) (fun idx => corner plainTri.p_sh plainTri.steps S (π.symm idx)))
      generalize corner plainTri.p_sh plainTri.steps S = c at hpc ⊢
      obtain ⟨ht0, ht2, hx01, hj01, hk01, hjt, htj⟩ := hpc
      apply T.swap.inP_baseCone_of_slice M i j k hij.symm hik.symm hkj.symm c
      let Y : Fin 3 → ℤ := fun r =>
        if r = j then c 2 else if r = k then c 3 else T.a M + T.c * c 0 - c 2 - c 3
      have hYj : Y j = c 2 := by simp [Y]
      have hYk : Y k = c 3 := by simp [Y, hkj]
      have hYi : Y i = T.a M + T.c * c 0 - c 2 - c 3 := by simp [Y, hij, hik]
      have haM := T.a_pos M
      have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 0 := by
        rw [fin3_sum_three hij.symm hik.symm hkj.symm, hYi, hYj, hYk]; ring
      have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
        rcases (show r = i ∨ r = j ∨ r = k by omega) with hri | hrj | hrk
        · subst hri; rw [hYi]
          rcases (show c 0 = 0 ∨ c 0 = 1 ∨ c 0 = 2 by omega) with h0 | h1 | h2
          · rw [h0]; omega
          · rw [h1]; omega
          · rw [h2]; omega
        · subst hrj; rw [hYj]; omega
        · subst hrk; rw [hYk]; omega
      by_cases ht_le1 : c 0 ≤ 1
      · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hstrip_01 M (c 0) (c 1) Y ht0 ht_le1 hx01 hY0 hYsum
        exact ⟨pt, hptM, hpt, hpx, by rw [hpy j, hYj], by rw [hpy k, hYk]⟩
      · have ht_eq2 : c 0 = 2 := by omega
        obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hslice_t2 M hM (c 1) hx01 Y hY0 (by rw [← ht_eq2]; exact hYsum)
          (by rw [hYj, hYk]; omega) (fun hAM1 => by have := hnarrow_A1 M hM hAM1; rw [hYi, ht_eq2]; omega)
        exact ⟨pt, hptM, by rw [ht_eq2]; simpa using hpt, hpx, by rw [hpy j, hYj], by rw [hpy k, hYk]⟩
    refine ⟨plainTri, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
    fin_cases u
    · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.xIdx i)) z
      rw [T.swap.coneRays_xIdx]; change 2 ≤ D (P.add Q) T.tRay z; omega
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.tIdx i)) z
      rw [T.swap.coneRays_tIdx]; exact hpos T.xRay
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.yIdx i j hij.symm)) z
      rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay j)
    · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone i) (T.swap.yIdx i k hik.symm)) z
      rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay k)
  · -- `l ≠ i`: let `m` be the other of `{j, k}`.
    obtain ⟨m, hml, hmi, _⟩ := fin3_third (Ne.symm hli)
    have hsum_lm : ∀ Y : Fin 3 → ℤ, Y l + Y m = Y j + Y k := fun Y => by
      rcases (show l = j ∨ l = k by omega) with hlj | hlk
      · have hmk : m = k := by omega
        rw [hlj, hmk]
      · have hmj : m = j := by omega
        rw [hlk, hmj]; ring
    let π := T.swap.chartPerm l i m (Ne.symm hli) hml hmi.symm
    by_cases haQc3 : 3 ≤ T.a Q + T.c
    · -- Subcase 2: `3 ≤ a_P + c` and `3 ≤ a_Q + c` → `zeroGrow3a` (cost `(2, 1, 3, 1)`).
      have hbox_M : ∀ M : SmoothPolytopeD F, (M = P ∨ M = Q) → ∀ S : Finset (Fin 4),
          InP M (chartPt M (T.swap.baseCone l) (fun idx => zeroGrow3a.pCorner S (π.symm idx))) := by
        intro M hM S
        have hzc := zeroGrow3a_corners S; dsimp only at hzc
        change InP M (chartPt M (T.swap.baseCone l) (fun idx => corner zeroGrow3a.p_sh zeroGrow3a.steps S (π.symm idx)))
        generalize corner zeroGrow3a.p_sh zeroGrow3a.steps S = c at hzc ⊢
        obtain ⟨hx01, hm01, hti⟩ := hzc
        apply T.swap.inP_baseCone_of_slice M l i m (Ne.symm hli) hml hmi.symm c
        let Y : Fin 3 → ℤ := fun r =>
          if r = i then c 2 else if r = m then c 3 else T.a M + T.c * c 0 - c 2 - c 3
        have hYi : Y i = c 2 := by simp [Y]
        have hYm : Y m = c 3 := by simp [Y, hmi]
        have hYl : Y l = T.a M + T.c * c 0 - c 2 - c 3 := by simp [Y, hli, hml.symm]
        have haM := T.a_pos M
        have haMc3 : 3 ≤ T.a M + T.c := by rcases hM with rfl | rfl; exact haPc3; exact haQc3
        have hYsum : ∑ r : Fin 3, Y r = T.a M + T.c * c 0 := by
          rw [fin3_sum_three (Ne.symm hli) hml hmi.symm, hYl, hYi, hYm]; ring
        have hY0 : ∀ r : Fin 3, 0 ≤ Y r := fun r => by
          rcases (show r = l ∨ r = i ∨ r = m by omega) with hrl | hri | hrm
          · subst hrl; rw [hYl]
            rcases hti with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2] <;> omega
          · subst hri; rw [hYi]
            rcases hti with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
          · subst hrm; rw [hYm]; omega
        rcases hti with ⟨ht0, hi0⟩ | ⟨ht1, hi1⟩ | ⟨ht1, hi2⟩ | ⟨ht2, hi3⟩
        · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ :=
            hstrip_01 M (c 0) (c 1) Y (by omega) (by omega) hx01 hY0 hYsum
          exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
        · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ :=
            hstrip_01 M (c 0) (c 1) Y (by omega) (by omega) hx01 hY0 hYsum
          exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
        · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ :=
            hstrip_01 M (c 0) (c 1) Y (by omega) (by omega) hx01 hY0 hYsum
          exact ⟨pt, hptM, hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
        · obtain ⟨pt, hptM, hpt, hpx, hpy⟩ := hslice_t2 M hM (c 1) hx01 Y hY0 (by rw [← ht2]; exact hYsum)
            (by rw [← hsum_lm Y, hYl, hYm, ht2, hi3]; omega) (fun _ => by rw [hYi, hi3]; omega)
          exact ⟨pt, hptM, by rw [ht2]; simpa using hpt, hpx, by rw [hpy i, hYi], by rw [hpy m, hYm]⟩
      refine ⟨zeroGrow3a, π, hbox_M P (Or.inl rfl), hbox_M Q (Or.inr rfl), fun u => ?_⟩
      fin_cases u
      · change 2 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.xIdx l)) z
        rw [T.swap.coneRays_xIdx]; change 2 ≤ D (P.add Q) T.tRay z; omega
      · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.tIdx l)) z
        rw [T.swap.coneRays_tIdx]; exact hpos T.xRay
      · change 3 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.yIdx l i (Ne.symm hli))) z
        rw [T.swap.coneRays_yIdx]; exact hHi3
      · change 1 ≤ D (P.add Q) (F.coneRays (T.swap.baseCone l) (T.swap.yIdx l m hml)) z
        rw [T.swap.coneRays_yIdx]; exact hpos (T.yRay m)
    · -- Subcase 3: `a_Q + c ≤ 2` ⇒ `a_Q = 1, c = 1, 2 ≤ a_P, 2 ≤ A_Q` → `zeroGrow3b` (cost `(2, 1, 2, 1)`).
      have haQ1 : T.a Q = 1 := by have := T.a_pos Q; omega
      have hc1 : T.c = 1 := by omega
      have haP2 : 2 ≤ T.a P := by omega
      have hAQ2 : 2 ≤ T.swap.xLen Q j := by
        have hposQ := T.swap.xLen_pos Q j
        by_contra hlt
        exact haQc3 (hnarrow_A1 Q (Or.inr rfl) (by omega))
      exact T.zero_grow_case3b_box P Q z hpos hHt3 hli hml hmi hHi3 haQ1 hc1 haP2 hAQ2 hsum_lm hstrip_01 hslice_t2

/-- **Section 11.4 Main Theorem (`zero_all_ord_grow_box_or_split`):**
    When `b = 0`, `c ≥ 1`, `a_P = 1 ∨ a_Q = 1`, all three labels are ordinary, `H_t ≥ 3`,
    and `max_{x = 0} t ≥ 2` on both `P` and `Q`, either `Split P Q z` or
    `HasBoxAt P Q z (T.baseCone l)`! -/
theorem zero_all_ord_grow_box_or_split (T : TriConfig F) (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hHt3 : 3 ≤ D (P.add Q) T.tRay z)
    (hno2xP : ¬ TwoPlanes4D P T.xRay) (hno2xQ : ¬ TwoPlanes4D Q T.xRay)
    (hmaxP : T.swap.MaxXAtT0GeTwo P) (hmaxQ : T.swap.MaxXAtT0GeTwo Q)
    (hNP : ¬ SumTwoNarrow P) (hNQ : ¬ SumTwoNarrow Q)
    (hall : ∀ r : Fin 3, T.IsOrdinary P Q r) (l : Fin 3) :
    Split P Q z ∨ HasBoxAt P Q z (T.baseCone l) := by
  have hb1 : (1 : ℤ) ≤ T.swap.b := by change 1 ≤ T.c; omega
  have hc0 : (0 : ℤ) ≤ T.swap.c := by change 0 ≤ T.b; omega
  have hzero_sw : T.swap.c = 0 → ∀ r : Fin 3, T.swap.IsOrdinary P Q r :=
    fun _ r => (T.isOrdinary_swap P Q r).mpr (hall r)
  -- Step 1: Starting unit-coefficient double contraction on `T.swap` → `double_contraction_box_symm`!
  by_cases hdc : T.swap.IsUnitDoubleContraction P l ∨ T.swap.IsUnitDoubleContraction Q l
  · exact T.swap.double_contraction_box_symm P Q z hb1 hc0 hzero_sw hz hpos hHt3 hNP hNQ
      ((T.isOrdinary_swap P Q l).mpr (hall l)) hdc
  -- Step 2: Check for any collapsed unit nondiagonal singleton `T = 1 - t + y_r` on `P` or `Q`.
  by_cases hcus : ∃ (r j : Fin 3) (hrj : r ≠ j),
      T.swap.IsCollapsedUnitSingleton P j r hrj ∨ T.swap.IsCollapsedUnitSingleton Q j r hrj
  · obtain ⟨i, j, hij, hcus_PQ⟩ := hcus
    obtain ⟨k, hkj, hki, _⟩ := fin3_third hij
    -- Symmetric helper assuming the collapsed unit singleton occurs on `P'`.
    have hcus_on_P : ∀ (P' Q' : SmoothPolytopeD F),
        (P' = P ∧ Q' = Q) ∨ (P' = Q ∧ Q' = P) →
        T.swap.IsCollapsedUnitSingleton P' j i hij →
        Split P' Q' z ∨ HasBoxAt P' Q' z (T.baseCone l) := by
      intro P' Q' hPQ' hcus'
      have ha1' : T.a P' = 1 ∨ T.a Q' = 1 := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha1; exact ha1.symm
      have hz' : InP (P'.add Q') z := by
        rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hz; exact fun r => by rw [D_add_comm_tri]; exact hz r
      have hpos' : ∀ r : F.RayIdx, 1 ≤ D (P'.add Q') r z := by
        rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hpos; exact fun r => by rw [D_add_comm_tri]; exact hpos r
      have hHt3' : 3 ≤ D (P'.add Q') T.tRay z := by
        rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hHt3; rw [D_add_comm_tri]; exact hHt3
      have hno2xP' : ¬ TwoPlanes4D P' T.xRay := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno2xP; exact hno2xQ
      have hno2xQ' : ¬ TwoPlanes4D Q' T.xRay := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno2xQ; exact hno2xP
      have hmaxP' : T.swap.MaxXAtT0GeTwo P' := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmaxP; exact hmaxQ
      have hmaxQ' : T.swap.MaxXAtT0GeTwo Q' := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hmaxQ; exact hmaxP
      have hNP' : ¬ SumTwoNarrow P' := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hNP; exact hNQ
      have hNQ' : ¬ SumTwoNarrow Q' := by rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hNQ; exact hNP
      have hall' : ∀ r : Fin 3, T.IsOrdinary P' Q' r := fun r => by
        rcases hPQ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hall r; exact T.isOrdinary_symm (hall r)
      by_cases hHi3 : 3 ≤ D (P'.add Q') (T.yRay i) z
      · have hh_nn := (T.zero_cus_secRay_k_eq_W hb0 hc ha1' hall' hij hkj hki.symm hcus').2.1
        by_cases hh_pos : 1 ≤ T.swap.cSec0 j k
        · exact Or.inr (T.zero_grow_case2_box P' Q' z hb0 hc ha1' hz' hpos' hHt3' hno2xP' hno2xQ'
            hmaxP' hmaxQ' hNP' hNQ' hall' hij hkj hki.symm hcus' hh_pos hHi3 l)
        · exact Or.inr (T.zero_grow_case3_box P' Q' z hb0 hc ha1' hz' hpos' hHt3' hno2xP' hno2xQ'
            hmaxP' hmaxQ' hNP' hNQ' hall' hij hkj hki.symm hcus' (by omega) hHi3 l)
      · exact Or.inl (T.zero_collapsed_singleton_small_Hi_split P' Q' z hb0 hc ha1' hz' hall'
          hij hkj hki.symm hcus' (by omega))
    rcases hcus_PQ with hP | hQ
    · exact hcus_on_P P Q (Or.inl ⟨rfl, rfl⟩) hP
    · rcases hcus_on_P Q P (Or.inr ⟨rfl, rfl⟩) hQ with hsp | hbox
      · exact Or.inl hsp.flip
      · exact Or.inr hbox.symm
  · push Not at hdc hcus
    exact Or.inr (T.zero_grow_case1_box P Q z hb0 hc ha1 hz hpos hHt3 hno2xP hno2xQ
      hmaxP hmaxQ hNP hNQ hall l hdc hcus)

end AllOrdGrow

/-! ### 5. Section 11 Master Theorem (`single_mark_zero_box_or_split`) -/

/-- **Section 11 Master Theorem (`single_mark_zero_box_or_split`):**
    For ANY smooth 4D common-fan marked triangle `T : TriConfig F` with one zero slope (`T.b = 0`,
    `1 ≤ T.c`, `T.a P = 1 ∨ T.a Q = 1`), interior target `z` of `P + Q` (`1 ≤ D (P.add Q) r z` for
    all `r`), neither `P` nor `Q` sum-two-narrow (`¬ SumTwoNarrow P`, `¬ SumTwoNarrow Q`), and any
    ordinary starting label `l`, EITHER `z` splits directly (`Split P Q z`) OR `T.baseCone l` admits
    a valid unimodular 4D box (`HasBoxAt P Q z (T.baseCone l)`)! -/
theorem single_mark_zero_box_or_split (T : TriConfig F) (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hb0 : T.b = 0) (hc : 1 ≤ T.c) (ha1 : T.a P = 1 ∨ T.a Q = 1)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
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
  -- Step 2: Apply the first-strip split (`H_t ≤ 2` ⇒ direct split, else `3 ≤ H_t`).
  rcases (T.zero_first_strip P Q z hb0 (by omega) ha1 hz l).2 with hsp | hHt3
  · exact Or.inl hsp
  -- Step 3: Branch on whether any label is shared (`11.1` / `11.2`) vs all labels ordinary (`11.3` / `11.4`).
  by_cases hsh : ∃ j : Fin 3, T.IsShared P Q j
  · obtain ⟨j, hsh_j⟩ := hsh
    have hjl : j ≠ l := fun e => hsh_j (e ▸ hord_l)
    obtain ⟨k, hkl, hkj, _⟩ := fin3_third hjl
    have hβjk_nn : 0 ≤ T.β j k := (T.shared_props (by omega) (by omega) hsh_j).2.2.2.2 k
    by_cases hdk : 1 ≤ T.β j k
    · -- Section 11.1: One shared label (`j` shared, `k` ordinary).
      exact Or.inr (T.zero_one_shared_box P Q z hb0 hc ha1 hz hpos hHt3 h2xP h2xQ hNP hNQ
        hjl hkl hkj.symm hord_l hsh_j hdk)
    · -- Section 11.2: Two shared labels (`j, k` both shared, `β j k = 0`).
      exact Or.inr (T.zero_two_shared_box P Q z hb0 hc ha1 hz hpos hHt3 hNP hNQ
        hjl hkl hkj.symm hord_l hsh_j (by omega))
  · push Not at hsh
    have hall : ∀ r : Fin 3, T.IsOrdinary P Q r := fun r => by
      by_contra hnot; exact hsh r hnot
    rcases T.swap.maxXAtT0_dichotomy P with hP1 | hP2
    · -- Section 11.3: `max_{x = 0} t = 1` on `P`.
      exact T.zero_all_ord_smallmax_box_or_split P Q z hb0 hc ha1 hz hpos hHt3
        h2xP h2xQ h2tP h2tQ hall (Or.inl hP1) l
    · rcases T.swap.maxXAtT0_dichotomy Q with hQ1 | hQ2
      · -- Section 11.3: `max_{x = 0} t = 1` on `Q`.
        exact T.zero_all_ord_smallmax_box_or_split P Q z hb0 hc ha1 hz hpos hHt3
          h2xP h2xQ h2tP h2tQ hall (Or.inr hQ1) l
      · -- Section 11.4: `max_{x = 0} t ≥ 2` on BOTH `P` and `Q`.
        exact T.zero_all_ord_grow_box_or_split P Q z hb0 hc ha1 hz hpos hHt3
          h2xP h2xQ hP2 hQ2 hNP hNQ hall l

end TriConfig

end Oda4D

