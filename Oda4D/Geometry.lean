/-
  Oda4D/Geometry.lean
  Dimension-independent geometric foundations (Section 3 of Oda_4D_Simplified.tex):
  - Lemma `pay` (`transfer_test`): convex separation transfer test on a simplex section
  - Lemma `turn` (`turning_step_bound` & `turning_concave_bound`): turning at integral heights
  - Lemma `smallcorner` (`smallest_missing_corner`): unified 4-line proof for all `k ≥ 2`
  - Lemma `lift` (`slice_hull`, `slice_add`): arbitrary-dimension first-layer section lifting
  - Corollary `liftsimplex` (`simplex_lift_fee`): Eq. (2) gain-1 cost `q / (q*β - 1)`
-/
import Oda4D.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right)

/-! ### 1. Lemma `pay` (Transfer test, Section 3.2) -/

/-- **Lemma `pay` (Transfer test):**
    Let `S` be a closed convex subset of the simplex `{u : Fin r → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = A}`.
    Let `Y : Fin r → ℝ` be a **nonzero** nonnegative mass vector of total `A`.
    Suppose that for every `j` with `0 < Y j`, there exists `u ∈ S` satisfying `u i ≤ Y i`
    for all `i ≠ j`. Then `Y ∈ S`. -/
theorem transfer_test {r : ℕ} {S : Set (Fin r → ℝ)}
    (hconv : Convex ℝ S) (hclosed : IsClosed S)
    {A : ℝ} (hS_sim : ∀ u ∈ S, (∀ i, 0 ≤ u i) ∧ ∑ i : Fin r, u i = A)
    (Y : Fin r → ℝ) (hY_nonneg : ∀ i, 0 ≤ Y i) (hY_sum : ∑ i : Fin r, Y i = A)
    (hY_nz : ∃ j : Fin r, 0 < Y j)
    (htransfer : ∀ j : Fin r, 0 < Y j → ∃ u ∈ S, ∀ i : Fin r, i ≠ j → u i ≤ Y i) :
    Y ∈ S := by
  by_contra hnot
  obtain ⟨f, t, hft, hYt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  let c : Fin r → ℝ := fun i => f (Pi.single i 1)
  have hf_eq : ∀ x : Fin r → ℝ, f x = ∑ i : Fin r, c i * x i := by
    intro x
    have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let Pset : Finset (Fin r) := Finset.univ.filter fun i => 0 < Y i
  have hPne : Pset.Nonempty := by
    obtain ⟨j, hj⟩ := hY_nz
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j, hj_mem, hj_max⟩ := Pset.exists_max_image c hPne
  have hj_pos : 0 < Y j := (Finset.mem_filter.mp hj_mem).2
  obtain ⟨u, huS, hule⟩ := htransfer j hj_pos
  have hu_nonneg : ∀ i, 0 ≤ u i := (hS_sim u huS).1
  have hu_sum : ∑ i : Fin r, u i = A := (hS_sim u huS).2
  have hdiff_sum : ∑ i : Fin r, (u i - Y i) = 0 := by
    rw [Finset.sum_sub_distrib, hu_sum, hY_sum, sub_self]
  have hge : f Y ≤ f u := by
    rw [hf_eq Y, hf_eq u, ← sub_nonneg, ← Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin r, (c i * u i - c i * Y i)
        = ∑ i : Fin r, (c i - c j) * (u i - Y i) := by
      have h0 : c j * ∑ i : Fin r, (u i - Y i) = 0 := by rw [hdiff_sum, mul_zero]
      rw [Finset.mul_sum] at h0
      have h1 : ∑ i : Fin r, (c i - c j) * (u i - Y i)
          = ∑ i : Fin r, (c i * u i - c i * Y i) - ∑ i : Fin r, c j * (u i - Y i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    rw [hshift]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · rcases (hY_nonneg i).eq_or_lt with hi0 | hipos
      · have hui0 : u i = 0 := le_antisymm ((hule i hij).trans_eq hi0.symm) (hu_nonneg i)
        rw [hui0, ← hi0, sub_self, mul_zero]
      · have hci : c i ≤ c j := hj_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hipos⟩)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hci) (sub_nonpos.mpr (hule i hij))
  have hfu : f u < t := hft u huS
  linarith

/-! ### 2. Lemma `turn` (Turning at integral heights, Section 3.2) -/

/-- Smooth unimodular step slope drop: for primitive upward steps `(a, b)` and `(a', b')`
    with `b, b' ≥ 1` and `a * b' - a' * b = 1`, the slope `a / b` drops by `1 / (b * b') ≤ 1`. -/
lemma smooth_slope_drop {a b a' b' : ℤ} (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (hdet : a * b' - a' * b = 1) :
    (a : ℝ) / (b : ℝ) - (a' : ℝ) / (b' : ℝ) ≤ 1 := by
  have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb'r : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb'_pos : (0 : ℝ) < (b' : ℝ) := by linarith
  have hdet_r : (a : ℝ) * (b' : ℝ) - (a' : ℝ) * (b : ℝ) = 1 := by exact_mod_cast hdet
  have hdiff : (a : ℝ) / (b : ℝ) - (a' : ℝ) / (b' : ℝ) = 1 / ((b : ℝ) * (b' : ℝ)) := by
    field_simp [ne_of_gt hb_pos, ne_of_gt hb'_pos]
    linarith
  rw [hdiff, div_le_one (mul_pos hb_pos hb'_pos)]
  nlinarith

/-- **Lemma `turn` (Discrete turning inequality):**
    If `F : ℕ → ℝ` satisfies `F 0 = B`, `F 1 = B + d`, and on each unit interval `[j, j+1]`
    the slope `F (j + 1) - F j` is at least `d - j` (which holds whenever `F` is concave
    and its slope drops by at most `1` at each integer breakpoint), then for every `m : ℕ`,
    `F m ≥ B + d * m - m * (m - 1) / 2`. -/
theorem turning_bound (F : ℕ → ℝ) (B d : ℝ)
    (h0 : F 0 = B) (hstep : ∀ j : ℕ, d - (j : ℝ) ≤ F (j + 1) - F j) :
    ∀ m : ℕ, B + d * (m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ F m := by
  intro m
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have hs := hstep m
    push_cast
    linarith

/-! ### 3. Corollary `liftsimplex` Eq. (2) (`fee`) -/

/-- **Eq. (2) (`fee`):**
    On the segment from `(0, 0)` to `(1, q)` (`q > 0`), for any integer `β` with `q * β ≥ 2`,
    setting `λ = 1 / (q * β - 1) ∈ (0, 1]` yields `(X, v) = (λ, λ * q)` on the segment
    with `β * v - X = 1` and `v = q / (q * β - 1)`. -/
lemma simplex_lift_fee {q β : ℤ} (_hq : 1 ≤ q) (hqb : 2 ≤ q * β) :
    let lam : ℝ := 1 / ((q : ℝ) * (β : ℝ) - 1)
    0 ≤ lam ∧ lam ≤ 1 ∧
    (β : ℝ) * (lam * (q : ℝ)) - lam = 1 ∧
    lam * (q : ℝ) = (q : ℝ) / ((q : ℝ) * (β : ℝ) - 1) := by
  intro lam
  have hqb_r : (2 : ℝ) ≤ (q : ℝ) * (β : ℝ) := by exact_mod_cast hqb
  have hden : (1 : ℝ) ≤ (q : ℝ) * (β : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (q : ℝ) * (β : ℝ) - 1 := by linarith
  refine ⟨div_nonneg zero_le_one (le_of_lt hden_pos),
    (div_le_one hden_pos).mpr hden, ?_, ?_⟩
  · dsimp only [lam]
    have hne : (q : ℝ) * (β : ℝ) - 1 ≠ 0 := ne_of_gt hden_pos
    calc (β : ℝ) * (1 / ((q : ℝ) * (β : ℝ) - 1) * (q : ℝ)) - 1 / ((q : ℝ) * (β : ℝ) - 1)
        = ((q : ℝ) * (β : ℝ) - 1) / ((q : ℝ) * (β : ℝ) - 1) := by ring
      _ = 1 := div_self hne
  · dsimp only [lam]
    ring

/-! ### 4. Lemma `smallcorner` (Unified 4-line proof for all `k ≥ 2`, Section 3.3) -/

/-- **Lemma `smallcorner` (Core integer bound, unified for ALL `k ≥ 2`):**
    Let `R ⊆ ℝ_{\ge 0}^k` be a closed convex set containing every point `1 - e_i`
    (`i : Fin k`) and NOT containing `1`. Then there exists a coordinate `i₀ : Fin k`
    such that every integer lattice point `x ∈ R ∩ ℤ_{\ge 0}^k` satisfies
    `x i₀ + |{j ≠ i₀ | 0 < x j}| ≤ k - 1`. -/
theorem smallcorner_int_bound {k : ℕ} (hk : 2 ≤ k)
    {R : Set (Fin k → ℝ)} (hconv : Convex ℝ R) (hclosed : IsClosed R)
    (hfacets : ∀ i : Fin k, (fun j => if j = i then (0 : ℝ) else 1) ∈ R)
    (hmiss : (fun _ : Fin k => (1 : ℝ)) ∉ R) :
    ∃ i₀ : Fin k, ∀ x : Fin k → ℤ,
      (∀ i, 0 ≤ x i) → toReal x ∈ R →
      x i₀ + ((Finset.univ.filter fun j => j ≠ i₀ ∧ 0 < x j).card : ℤ) ≤ (k : ℤ) - 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, h, hfR, hf1⟩ := geometric_hahn_banach_closed_point hconv hclosed hmiss
  let c : Fin k → ℝ := fun i => f (Pi.single i 1)
  have hf_eq : ∀ x : Fin k → ℝ, f x = ∑ i : Fin k, c i * x i := by
    intro x
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Testing `1 - e_i ∈ R` forces `c i > 0`.
  have hc_pos : ∀ i : Fin k, 0 < c i := by
    intro i
    have hlt := (hfR _ (hfacets i)).trans hf1
    rw [hf_eq, hf_eq] at hlt
    have hdiff : ∑ j : Fin k, c j * (1 : ℝ) - ∑ j : Fin k, c j * (if j = i then (0 : ℝ) else 1)
        = c i := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin k,
          c j * (1 : ℝ) - c j * (if j = i then (0 : ℝ) else 1) = if j = i then c i else 0 := by
        intro j; split_ifs with hji
        · subst hji; ring
        · ring
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp
    linarith
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.univ.exists_max_image c Finset.univ_nonempty
  refine ⟨i₀, fun x hx_nonneg hxR => ?_⟩
  let S : Finset (Fin k) := Finset.univ.filter fun j => j ≠ i₀ ∧ 0 < x j
  have hi₀_notS : i₀ ∉ S := by simp [S]
  -- Lower bound: `c i₀ * x i₀ + ∑_{j ∈ S} c j ≤ f (toReal x)`.
  have hlow : c i₀ * (x i₀ : ℝ) + ∑ j ∈ S, c j ≤ f (toReal x) := by
    rw [hf_eq]
    have hsub : insert i₀ S ⊆ Finset.univ := Finset.subset_univ _
    have hle1 : ∑ j ∈ insert i₀ S, c j * (x j : ℝ) ≤ ∑ j : Fin k, c j * (x j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
        mul_nonneg (le_of_lt (hc_pos j)) (by exact_mod_cast hx_nonneg j)
    rw [Finset.sum_insert hi₀_notS] at hle1
    have hS_le : ∑ j ∈ S, c j ≤ ∑ j ∈ S, c j * (x j : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hxj : 1 ≤ x j := (Finset.mem_filter.mp hj).2.2
      have hxjr : (1 : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hxj
      nlinarith [hc_pos j]
    dsimp only [toReal]
    linarith
  -- Upper bound: `f 1 ≤ ∑_{j ∈ S} c j + (k - |S|) * c i₀`.
  have hup : f (fun _ => 1) ≤ ∑ j ∈ S, c j + ((k : ℝ) - (S.card : ℝ)) * c i₀ := by
    rw [hf_eq]
    have hsplit : ∑ j : Fin k, c j * (1 : ℝ)
        = ∑ j ∈ S, c j + ∑ j ∈ Finset.univ \ S, c j := by
      have := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (f := c) (Finset.subset_univ S)
      simp only [mul_one]
      linarith
    rw [hsplit]
    have hrest : ∑ j ∈ Finset.univ \ S, c j ≤ ((Finset.univ \ S).card : ℝ) * c i₀ := by
      calc ∑ j ∈ Finset.univ \ S, c j
          ≤ ∑ _j ∈ Finset.univ \ S, c i₀ :=
            Finset.sum_le_sum fun j _ => hi₀_max j (Finset.mem_univ j)
        _ = ((Finset.univ \ S).card : ℝ) * c i₀ := by simp
    have hcard_eq : ((Finset.univ \ S).card : ℝ) = (k : ℝ) - (S.card : ℝ) := by
      have hle : S.card ≤ k := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hnat : (Finset.univ \ S).card = k - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [hnat, Nat.cast_sub hle]
    rw [hcard_eq] at hrest
    linarith
  have hstrict : f (toReal x) < f (fun _ => 1) := (hfR _ hxR).trans hf1
  have hmul : c i₀ * (x i₀ : ℝ) < ((k : ℝ) - (S.card : ℝ)) * c i₀ := by linarith
  have hlt_real : (x i₀ : ℝ) < (k : ℝ) - (S.card : ℝ) := by
    nlinarith [hc_pos i₀]
  have hlt_int : x i₀ < (k : ℤ) - (S.card : ℤ) := by exact_mod_cast hlt_real
  dsimp only [S] at hlt_int
  omega

/-- **Lemma `smallcorner` (Full simplex conclusion for all `k ≥ 2`):**
    Under the hypotheses of `smallcorner_int_bound`, suppose further that:
    - each coordinate reaches `k - 1` at some lattice point of `R` (automatic for `k = 2`), and
    - every point `x ∈ R` lies in the tangent cone at `(k - 1) e_{i₀}` generated by lattice points
      `w ∈ R ∩ ℤ_{\ge 0}^k` with `w j ∈ {0, 1}` for all `j ≠ i₀`.
    Then `∑ i, x i ≤ k - 1` holds for EVERY `x ∈ R`, and `(k - 1) e_i ∈ R` for all `i : Fin k`
    (so `R = (k - 1) Δ_k`). -/
theorem smallest_missing_corner {k : ℕ} (hk : 2 ≤ k)
    {R : Set (Fin k → ℝ)} (hconv : Convex ℝ R) (hclosed : IsClosed R)
    (hnonneg : ∀ x ∈ R, ∀ i, 0 ≤ x i)
    (hfacets : ∀ i : Fin k, (fun j => if j = i then (0 : ℝ) else 1) ∈ R)
    (hmiss : (fun _ : Fin k => (1 : ℝ)) ∉ R)
    (hreach : ∀ i : Fin k, ∃ v : Fin k → ℤ, toReal v ∈ R ∧ (k : ℤ) - 1 ≤ v i)
    (hcone : ∀ i₀ : Fin k, toReal (fun j => if j = i₀ then (k : ℤ) - 1 else 0) ∈ R →
      ∀ x ∈ R, ∃ (n : ℕ) (w : Fin n → Fin k → ℤ) (a : Fin n → ℝ),
        (∀ m, toReal (w m) ∈ R) ∧
        (∀ m, ∀ j, j ≠ i₀ → w m j ≤ 1) ∧
        (∀ m, 0 ≤ a m) ∧
        x = toReal (fun j => if j = i₀ then (k : ℤ) - 1 else 0) +
            ∑ m : Fin n, a m • (toReal (w m) - toReal (fun j => if j = i₀ then (k : ℤ) - 1 else 0))) :
    (∀ x ∈ R, ∑ i : Fin k, x i ≤ (k : ℝ) - 1) ∧
    (∀ i : Fin k, toReal (fun j => if j = i then (k : ℤ) - 1 else 0) ∈ R) := by
  obtain ⟨i₀, hbd⟩ := smallcorner_int_bound hk hconv hclosed hfacets hmiss
  -- Show `(k - 1) e_{i₀} ∈ R` from `hreach i₀` and `hbd`.
  have hi₀_mem : toReal (fun j => if j = i₀ then (k : ℤ) - 1 else 0) ∈ R := by
    obtain ⟨v, hvR, hv_ge⟩ := hreach i₀
    have hv_nonneg : ∀ j, 0 ≤ v j := fun j => by
      have h : (0 : ℝ) ≤ (v j : ℝ) := by simpa [toReal] using hnonneg _ hvR j
      exact_mod_cast h
    have hv_bd := hbd v hv_nonneg hvR
    have hcard0 : (Finset.univ.filter fun j => j ≠ i₀ ∧ 0 < v j).card = 0 := by omega
    have hvi₀ : v i₀ = (k : ℤ) - 1 := by omega
    have hv_eq : v = fun j => if j = i₀ then (k : ℤ) - 1 else 0 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hvi₀]
      · simp only [ite_eq_right hj]
        have hnot : j ∉ Finset.univ.filter fun l => l ≠ i₀ ∧ 0 < v l := by
          rw [Finset.card_eq_zero.mp hcard0]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
        exact le_antisymm (hnot hj) (hv_nonneg j)
    rwa [← hv_eq]
  -- Every lattice point `w ∈ R` with `w j ∈ {0, 1}` for `j ≠ i₀` has `∑ w ≤ k - 1`.
  have hstep_sum : ∀ w : Fin k → ℤ, toReal w ∈ R → (∀ j, j ≠ i₀ → w j ≤ 1) →
      ∑ j : Fin k, (w j : ℝ) ≤ (k : ℝ) - 1 := by
    intro w hwR hw1
    have hw_nonneg : ∀ j, 0 ≤ w j := fun j => by
      have h : (0 : ℝ) ≤ (w j : ℝ) := by simpa [toReal] using hnonneg _ hwR j
      exact_mod_cast h
    have hw_bd := hbd w hw_nonneg hwR
    have hsum_int : ∑ j : Fin k, w j
        = w i₀ + ((Finset.univ.filter fun j => j ≠ i₀ ∧ 0 < w j).card : ℤ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      have hterm : ∀ j ∈ Finset.univ.erase i₀,
          w j = if j ≠ i₀ ∧ 0 < w j then (1 : ℤ) else 0 := by
        intro j hj
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have h0 := hw_nonneg j
        have h1 := hw1 j hne
        split_ifs with h
        · omega
        · omega
      rw [Finset.sum_congr rfl hterm]
      have hfilt : (Finset.univ.erase i₀).filter (fun j => j ≠ i₀ ∧ 0 < w j)
          = Finset.univ.filter (fun j => j ≠ i₀ ∧ 0 < w j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        tauto
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, hfilt]
    have hle_int : ∑ j : Fin k, w j ≤ (k : ℤ) - 1 := by omega
    have hle_r : ((∑ j : Fin k, w j : ℤ) : ℝ) ≤ (((k : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hle_int
    simpa [Int.cast_sum] using hle_r
  -- Deduce `∑ x ≤ k - 1` on the entire tangent cone at `(k - 1) e_{i₀}`.
  have hsum_all : ∀ x ∈ R, ∑ i : Fin k, x i ≤ (k : ℝ) - 1 := by
    intro x hxR
    obtain ⟨n, w, a, hwR, hw1, ha, hx_eq⟩ := hcone i₀ hi₀_mem x hxR
    let p₀ : Fin k → ℤ := fun j => if j = i₀ then (k : ℤ) - 1 else 0
    have hp₀_sum : ∑ j : Fin k, toReal p₀ j = (k : ℝ) - 1 := by
      dsimp only [toReal, p₀]
      have hterm : ∀ j : Fin k, ((if j = i₀ then (k : ℤ) - 1 else 0 : ℤ) : ℝ)
          = if j = i₀ then (k : ℝ) - 1 else 0 := by
        intro j; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp
    rw [hx_eq]
    have hexpand : ∑ j : Fin k, (toReal p₀ + ∑ m : Fin n, a m • (toReal (w m) - toReal p₀)) j
        = (∑ j : Fin k, toReal p₀ j) +
          ∑ m : Fin n, a m * ((∑ j : Fin k, (w m j : ℝ)) - (∑ j : Fin k, toReal p₀ j)) := by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rfl
    rw [hexpand, hp₀_sum]
    have hnonpos : ∑ m : Fin n, a m * ((∑ j : Fin k, (w m j : ℝ)) - ((k : ℝ) - 1)) ≤ 0 :=
      Finset.sum_nonpos fun m _ =>
        mul_nonpos_of_nonneg_of_nonpos (ha m) (sub_nonpos.mpr (hstep_sum (w m) (hwR m) (hw1 m)))
    linarith
  refine ⟨hsum_all, fun i => ?_⟩
  obtain ⟨v, hvR, hv_ge⟩ := hreach i
  have hv_sum := hsum_all _ hvR
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j => by
    have h : (0 : ℝ) ≤ (v j : ℝ) := by simpa [toReal] using hnonneg _ hvR j
    exact_mod_cast h
  have hv_sum_int : ∑ j : Fin k, v j ≤ (k : ℤ) - 1 := by
    have h1 : ((∑ j : Fin k, v j : ℤ) : ℝ) ≤ (((k : ℤ) - 1 : ℤ) : ℝ) := by
      simpa [Int.cast_sum, toReal] using hv_sum
    exact_mod_cast h1
  have hvi : v i = (k : ℤ) - 1 := by
    have hle : v i ≤ ∑ j : Fin k, v j :=
      Finset.single_le_sum (fun j _ => hv_nonneg j) (Finset.mem_univ i)
    omega
  have hv_eq : v = fun j => if j = i then (k : ℤ) - 1 else 0 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hvi]
    · simp only [ite_eq_right hj]
      have hpair : v i + v j ≤ ∑ l : Fin k, v l := by
        have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hv_nonneg l
        rw [Finset.sum_pair (Ne.symm hj)] at hle
        exact hle
      have := hv_nonneg j
      omega
  rwa [← hv_eq]

/-! ### 5. Lemma `lift` (Arbitrary-dimension first-layer section lifting, Section 3.1) -/

section Lifting

variable {d : ℕ} {F : SmoothFanD d}

/-- Vertices on a facet `r` paired with their index releasing `r`. -/
abbrev FacetLabel (F : SmoothFanD d) (r : F.RayIdx) :=
  {p : F.ConeIdx × Fin d // F.coneRays p.1 p.2 = r}

def slice (L : SmoothPolytopeD F) (r : F.RayIdx) (s : ℝ) : Set (Fin d → ℝ) :=
  {x ∈ L.toSet | pairing (toReal (F.ray r)) x = (L.h r : ℝ) - s}

def liftPoint (L : SmoothPolytopeD F) (r : F.RayIdx) (s : ℝ) (p : FacetLabel F r) : Fin d → ℝ :=
  toReal (L.vertex p.val.1) + s • toReal (F.edgeStep p.val.1 p.val.2)

def Fits (L : SmoothPolytopeD F) (r : F.RayIdx) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ p : FacetLabel F r, s ≤ (L.edgeLength p.val.1 p.val.2 : ℝ)

lemma slice_convex (L : SmoothPolytopeD F) (r : F.RayIdx) (s : ℝ) :
    Convex ℝ (slice L r s) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  refine ⟨L.convex_toSet hx hy ha hb hab, ?_⟩
  rw [pairing_add_right, pairing_smul_right, pairing_smul_right, hx', hy', ← add_mul, hab, one_mul]

lemma liftPoint_incident (L : SmoothPolytopeD F) (r : F.RayIdx) (s : ℝ)
    (p : FacetLabel F r) (l : Fin d) :
    pairing (toReal (F.ray (F.coneRays p.val.1 l))) (liftPoint L r s p)
      = (L.h (F.coneRays p.val.1 l) : ℝ) - if l = p.val.2 then s else 0 := by
  rw [liftPoint, pairing_add_right, pairing_smul_right, pairing_toReal, pairing_toReal,
    L.vertex_tight, F.intPairing_coneRay_edgeStep]
  split_ifs <;> push_cast <;> ring

lemma liftPoint_mem {L : SmoothPolytopeD F} {r : F.RayIdx} {s : ℝ}
    (h : Fits L r s) (p : FacetLabel F r) : liftPoint L r s p ∈ slice L r s := by
  constructor
  · intro i
    have ha := L.vertex_mem p.val.1 i
    have hb := L.vertex_mem (F.adj p.val.1 p.val.2) i
    rw [L.vertex_adj_eq, toReal_add, toReal_smul, pairing_add_right, pairing_smul_right] at hb
    rw [liftPoint, pairing_add_right, pairing_smul_right]
    rcases le_total 0 (pairing (toReal (F.ray i)) (toReal (F.edgeStep p.val.1 p.val.2))) with hl | hl
    · linarith only [hb, mul_le_mul_of_nonneg_right (h.2 p) hl]
    · linarith only [ha, mul_nonpos_of_nonneg_of_nonpos h.1 hl]
  · have hh := liftPoint_incident L r s p p.val.2
    rw [p.property, ite_eq_left rfl] at hh; exact hh

lemma slice_support (P : SmoothPolytopeD F) (i0 : F.RayIdx) (s : ℝ)
    {x : Fin d → ℝ} (hx : x ∈ slice P i0 s) (w_lift : Fin d → ℝ) :
    ∃ p : FacetLabel F i0, pairing w_lift x ≤ pairing w_lift (liftPoint P i0 s p) := by
  obtain ⟨σ0, j0, hσ0⟩ := F.ray_in_cone i0
  let M : ℝ := 1 + ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M]; linarith
  let W : Fin d → ℝ := M • toReal (F.ray i0) + w_lift
  obtain ⟨σ, c, hc_nonneg, hW_eq⟩ := F.complete W
  have hσ_has_i0 : ∃ j : Fin d, F.coneRays σ j = i0 := by
    by_contra hnot; push Not at hnot
    have hd_pos : 1 ≤ P.h i0 - intPairing (F.ray i0) (P.vertex σ) := by
      have := P.vertex_strict σ i0 hnot; omega
    have hle0 : pairing W (toReal (P.vertex σ0) - toReal (P.vertex σ)) ≤ 0 := by
      rw [hW_eq, pairing_sum_left]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ j]
      have hle : (intPairing (F.ray (F.coneRays σ j)) (P.vertex σ0) : ℝ)
          ≤ (P.h (F.coneRays σ j) : ℝ) := by exact_mod_cast P.vertex_le σ0 (F.coneRays σ j)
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
  obtain ⟨j, hj⟩ := hσ_has_i0
  let p : FacetLabel F i0 := ⟨(σ, j), hj⟩
  have hh : pairing W x ≤ pairing W (liftPoint P i0 s p) := by
    rw [hW_eq, pairing_sum_left, pairing_sum_left]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [pairing_smul_left, pairing_smul_left]
    apply mul_le_mul_of_nonneg_left _ (hc_nonneg l)
    have he := liftPoint_incident P i0 s p l
    change pairing (toReal (F.ray (F.coneRays σ l))) (liftPoint P i0 s p) =
      (P.h (F.coneRays σ l) : ℝ) - if l = j then s else 0 at he
    rw [he]
    split_ifs with hl
    · rw [hl, hj, hx.2]
    · rw [sub_zero]; exact hx.1 _
  have he := liftPoint_incident P i0 s p j
  change pairing (toReal (F.ray (F.coneRays σ j))) (liftPoint P i0 s p) =
      (P.h (F.coneRays σ j) : ℝ) - if j = j then s else 0 at he
  rw [hj, ite_eq_left rfl] at he
  dsimp only [W] at hh
  rw [pairing_add_left, pairing_add_left, pairing_smul_left, pairing_smul_left, hx.2, he] at hh
  exact ⟨p, by linarith⟩

/-- **Lemma `lift` (Section 3.1, arbitrary dimension):**
    For `0 ≤ s ≤ min_p edgeLength` (in particular, `0 ≤ s ≤ 1`), the section `slice L r s`
    is the convex hull of the lifted vertices `v + s • g_v`. -/
theorem slice_hull {L : SmoothPolytopeD F} {r : F.RayIdx} {s : ℝ} (h : Fits L r s) :
    slice L r s = convexHull ℝ (Set.range (liftPoint L r s)) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (slice_convex L r s))
  · intro z hz
    let c := liftPoint L r s
    by_contra hnot
    have hcomp := (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f, u, hfu, hfz⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range c)) hcomp.isClosed hnot
    let w : Fin d → ℝ := fun k => f (Pi.single k 1)
    have hf_eq : ∀ x : Fin d → ℝ, f x = pairing w x := by
      intro x
      have hx : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
    obtain ⟨p, hp⟩ := slice_support L r s hz w
    have hc := hfu (c p) (subset_convexHull ℝ _ ⟨p, rfl⟩)
    rw [hf_eq] at hc hfz
    exact (not_lt_of_ge hp) (lt_trans hc hfz)
  · rintro _ ⟨p, rfl⟩
    exact liftPoint_mem h p

/-- Minkowski additivity of first-layer sections in arbitrary dimension. -/
theorem slice_add {P Q : SmoothPolytopeD F} {r : F.RayIdx} {s t : ℝ}
    (hp : Fits P r s) (hq : Fits Q r t) :
    slice (P.add Q) r (s + t) = slice P r s + slice Q r t := by
  have hh : Fits (P.add Q) r (s + t) := by
    refine ⟨add_nonneg hp.1 hq.1, fun p => ?_⟩
    have he : (P.add Q).edgeLength p.val.1 p.val.2
        = P.edgeLength p.val.1 p.val.2 + Q.edgeLength p.val.1 p.val.2 := by
      simp only [SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [he, Int.cast_add]; exact add_le_add (hp.2 p) (hq.2 p)
  apply Set.Subset.antisymm
  · rw [slice_hull hh]
    apply convexHull_min _ ((slice_convex P r s).add (slice_convex Q r t))
    rintro _ ⟨p, rfl⟩
    exact ⟨_, liftPoint_mem hp p, _, liftPoint_mem hq p, by
      simp only [liftPoint, SmoothPolytopeD.add, toReal_add, add_smul]; abel⟩
  · rintro _ ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, rfl⟩
    constructor
    · intro i
      rw [pairing_add_right]
      simp only [SmoothPolytopeD.add, Int.cast_add]
      exact add_le_add (hx i) (hy i)
    · rw [pairing_add_right, hx', hy']
      simp only [SmoothPolytopeD.add, Int.cast_add]; ring

end Lifting

end Oda4D
