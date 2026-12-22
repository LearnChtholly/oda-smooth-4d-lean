/-
  Oda4D/Slices.lean
  2D polygon turning, four-polygon rectangles, first-strip (`incline` & `strip`),
  small-maximum prism (`smallmax`), and general bundle-over-simplex (`bundle`) lemmas
  for the 4D common-fan Oda proof (`Oda_4D_Simplified.tex`):
  1. Section 1: Lemma `polysq` (Sec. 8) — turning at height 2, `[1, 2]^2 ⊆ K`, `(2, 3) ∈ K`
     when `c ≥ 2`, both for abstract 2D convex sets (via `turning_bound`) and directly on
     any smooth 2-face of `SmoothPolytopeD F` (`smooth_twoface_polysq`).
  2. Section 2: Lemma `fourpoly` (Sec. 8) — 2-endpoint segment interpolation, 4-corner
     rectangle interpolation (`fourpoly_rect`, `fourpoly_rect_int`), and full smooth-cone
     derivation (`fourpoly_rect_of_four_cones`).
  3. Section 3: Lemma `incline` (Sec. 4.1) & Lemma `strip` (Sec. 8) — geometric first-strip
     characterization (`first_strip_mem_of_vertices`, `first_strip_from_base_cones`),
     `first_strip_split_of_Ht_le_2`, and `strip_mem_of_vertices` / `strip_split_of_Hr_le_2`.
  4. Section 4: Lemma `smallmax` (Sec. 9) — geometric end-triangle lifting
     (`smallmax_strip_of_end_triangles`, `smallmax_pure_reaches_two`) and
     `smallmax_split_of_Ht_le_2`.
  5. Section 5: Lemma `bundle` (Sec. 3.3) — `IsBundleSimplex`, common-fan transfer, exact
     fiber convex-hull & Minkowski-additivity theorems (`bundleFiber_eq_convexHull`,
     `bundleFiber_add`, `bundleFiberKer_add`), `bundle_simplex_split`, and unconditional
     0D, 1D, and 4D (`s = 1`) bundle-splitting corollaries.
-/
import Oda4D.Defs
import Oda4D.Geometry
import Oda4D.Combinatorics
import Oda4D.LinkFan4D

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  mem_convexHull_range_iff_exists_weights)

/-! ### 0. Private Chart and Opposite-Ray Helpers -/

section PrivateHelpers

variable {d : ℕ} {F : SmoothFanD d}

private lemma toReal_chartPt' (L : SmoothPolytopeD F) (σ : F.ConeIdx) (coords : Fin d → ℤ) :
    toReal (chartPt L σ coords) = chartPtR L σ (fun j => (coords j : ℝ)) := by
  unfold chartPt chartPtR
  rw [toReal_add, toReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => toReal_smul _ _

private lemma chartPt_add' (P Q : SmoothPolytopeD F) (σ : F.ConeIdx) (a b : Fin d → ℤ) :
    chartPt P σ a + chartPt Q σ b = chartPt (P.add Q) σ (fun j => a j + b j) := by
  unfold chartPt SmoothPolytopeD.add
  have hsum : (∑ j : Fin d, a j • F.edgeStep σ j) + (∑ j : Fin d, b j • F.edgeStep σ j)
      = ∑ j : Fin d, (a j + b j) • F.edgeStep σ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => (add_smul _ _ _).symm
  calc P.vertex σ + (∑ j : Fin d, a j • F.edgeStep σ j) +
        (Q.vertex σ + ∑ j : Fin d, b j • F.edgeStep σ j)
      = (P.vertex σ + Q.vertex σ) +
        ((∑ j : Fin d, a j • F.edgeStep σ j) + ∑ j : Fin d, b j • F.edgeStep σ j) := by abel
    _ = (P.vertex σ + Q.vertex σ) + ∑ j : Fin d, (a j + b j) • F.edgeStep σ j := by rw [hsum]

private lemma chartPtR_convex' {L : SmoothPolytopeD F} {σ : F.ConeIdx}
    {c₁ c₂ : Fin d → ℝ} {a b : ℝ}
    (h₁ : chartPtR L σ c₁ ∈ L.toSet) (h₂ : chartPtR L σ c₂ ∈ L.toSet)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    chartPtR L σ (fun j => a * c₁ j + b * c₂ j) ∈ L.toSet := by
  have hcomb : chartPtR L σ (fun j => a * c₁ j + b * c₂ j)
      = a • chartPtR L σ c₁ + b • chartPtR L σ c₂ := by
    unfold chartPtR
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hv : toReal (L.vertex σ) k = a * toReal (L.vertex σ) k + b * toReal (L.vertex σ) k := by
      rw [← add_mul, hab, one_mul]
    have hsum : ∑ j : Fin d, (a * c₁ j + b * c₂ j) * toReal (F.edgeStep σ j) k
        = a * (∑ j : Fin d, c₁ j * toReal (F.edgeStep σ j) k)
          + b * (∑ j : Fin d, c₂ j * toReal (F.edgeStep σ j) k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    linarith
  rw [hcomb]
  exact L.convex_toSet h₁ h₂ ha hb hab

private lemma chartPtR_sum_convex' {ι : Type*} (s : Finset ι) {L : SmoothPolytopeD F}
    {σ : F.ConeIdx} (w : ι → ℝ) (c : ι → Fin d → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hc : ∀ i ∈ s, chartPtR L σ (c i) ∈ L.toSet) :
    chartPtR L σ (fun j => ∑ i ∈ s, w i * c i j) ∈ L.toSet := by
  have hcomb : chartPtR L σ (fun j => ∑ i ∈ s, w i * c i j)
      = ∑ i ∈ s, w i • chartPtR L σ (c i) := by
    unfold chartPtR
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have hv : ∑ i ∈ s, w i * toReal (L.vertex σ) k = toReal (L.vertex σ) k := by
      rw [← Finset.sum_mul, hw1, one_mul]
    have hswap : ∑ j : Fin d, (∑ i ∈ s, w i * c i j) * toReal (F.edgeStep σ j) k
        = ∑ i ∈ s, w i * ∑ j : Fin d, c i j * toReal (F.edgeStep σ j) k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hv, hswap]
  rw [hcomb]
  exact L.convex_toSet.sum_mem hw0 hw1 hc

private lemma DR_toReal' (L : SmoothPolytopeD F) (i : F.RayIdx) (p : Fin d → ℤ) :
    DR L i (toReal p) = (D L i p : ℝ) := by
  simp [DR, D, pairing_toReal]

private lemma DR_tight' (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    DR L (F.coneRays σ j) (toReal (L.vertex σ)) = 0 := by
  rw [DR_toReal', D_tight, Int.cast_zero]

private lemma DR_add_smul_int' (L : SmoothPolytopeD F) (i : F.RayIdx) (x : Fin d → ℝ)
    (t : ℝ) (v : Fin d → ℤ) :
    DR L i (x + t • toReal v) = DR L i x - t * (E F i v : ℝ) := by
  unfold DR E
  rw [pairing_add_right, pairing_smul_right, pairing_toReal]
  ring

private lemma DR_chartPtR_coneRay' (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (coords : Fin d → ℝ) (l : Fin d) :
    DR L (F.coneRays σ l) (chartPtR L σ coords) = coords l := by
  dsimp [DR, chartPtR]
  rw [pairing_add_right, pairing_toReal, L.vertex_tight σ l, pairing_sum_right]
  have hsum : ∑ j : Fin d, pairing (toReal (F.ray (F.coneRays σ l)))
      (coords j • toReal (F.edgeStep σ j)) = -coords l := by
    have hterm : ∀ j : Fin d,
        pairing (toReal (F.ray (F.coneRays σ l))) (coords j • toReal (F.edgeStep σ j))
          = if j = l then -coords l else 0 := by
      intro j
      rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep σ l j]
      by_cases hjl : j = l
      · subst hjl; simp
      · have hlj : l ≠ j := Ne.symm hjl; simp [hjl, hlj]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  rw [hsum]; ring

private lemma chartPtR_coords' (L : SmoothPolytopeD F) (σ : F.ConeIdx) (x : Fin d → ℝ) :
    chartPtR L σ (fun j => DR L (F.coneRays σ j) x) = x := by
  have h := F.expand_real_in_edgeBasis σ (x - toReal (L.vertex σ))
  have hcoeff : ∀ j : Fin d,
      -pairing (toReal (F.ray (F.coneRays σ j))) (x - toReal (L.vertex σ))
        = DR L (F.coneRays σ j) x := by
    intro j
    rw [pairing_sub_right, pairing_toReal, L.vertex_tight σ j]
    unfold DR; ring
  simp only [hcoeff] at h
  unfold chartPtR
  rw [← h]
  abel

private lemma DR_expand_at_cone' (L : SmoothPolytopeD F) (σ : F.ConeIdx) (r : F.RayIdx)
    (x : Fin d → ℝ) :
    DR L r x = (D L r (L.vertex σ) : ℝ) +
      ∑ l : Fin d, (-(E F r (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x := by
  conv_lhs => rw [← chartPtR_coords' L σ x]
  have hsum : ∑ l : Fin d, pairing (toReal (F.ray r))
      (DR L (F.coneRays σ l) x • toReal (F.edgeStep σ l))
      = ∑ l : Fin d, (intPairing (F.ray r) (F.edgeStep σ l) : ℝ) * DR L (F.coneRays σ l) x := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pairing_smul_right, pairing_toReal, mul_comm]
  have hlhs : DR L r (chartPtR L σ (fun l => DR L (F.coneRays σ l) x))
      = (L.h r : ℝ) - ((intPairing (F.ray r) (L.vertex σ) : ℝ) +
          ∑ l : Fin d, (intPairing (F.ray r) (F.edgeStep σ l) : ℝ) * DR L (F.coneRays σ l) x) := by
    change (L.h r : ℝ) - pairing (toReal (F.ray r))
        (toReal (L.vertex σ) + ∑ l : Fin d, DR L (F.coneRays σ l) x • toReal (F.edgeStep σ l)) = _
    rw [pairing_add_right, pairing_toReal, pairing_sum_right, hsum]
  rw [hlhs]
  dsimp only [D, E]
  push_cast
  have hneg : ∑ l : Fin d, -(intPairing (F.ray r) (F.edgeStep σ l) : ℝ) * DR L (F.coneRays σ l) x
      = -(∑ l : Fin d, (intPairing (F.ray r) (F.edgeStep σ l) : ℝ) * DR L (F.coneRays σ l) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hneg]
  ring

private lemma D_expand_at_cone' (L : SmoothPolytopeD F) (σ : F.ConeIdx) (r : F.RayIdx)
    (p : Fin d → ℤ) :
    D L r p = D L r (L.vertex σ) +
      ∑ l : Fin d, (-E F r (F.edgeStep σ l)) * D L (F.coneRays σ l) p := by
  have h := DR_expand_at_cone' L σ r (toReal p)
  simp only [DR_toReal'] at h
  have hcast : ((D L r p : ℤ) : ℝ) =
      ((D L r (L.vertex σ) + ∑ l : Fin d, (-E F r (F.edgeStep σ l)) * D L (F.coneRays σ l) p : ℤ) : ℝ) := by
    simpa [Int.cast_sum] using h
  exact_mod_cast hcast

private lemma exists_coneRay_of_D_eq_zero' {L : SmoothPolytopeD F} {σ : F.ConeIdx} {r : F.RayIdx}
    (h0 : D L r (L.vertex σ) = 0) : ∃ l : Fin d, F.coneRays σ l = r := by
  by_contra hnot
  push Not at hnot
  have hlt := L.vertex_strict σ r hnot
  dsimp [D] at h0
  omega

private lemma edge_point_mem' (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d)
    {t : ℝ} (ht0 : 0 ≤ t) (htle : t ≤ (L.edgeLength σ j : ℝ)) :
    toReal (L.vertex σ) + t • toReal (F.edgeStep σ j) ∈ L.toSet := by
  have hlen_pos : (0 : ℝ) < (L.edgeLength σ j : ℝ) := by
    have := L.edgeLength_pos σ j
    have : (1 : ℝ) ≤ (L.edgeLength σ j : ℝ) := by exact_mod_cast this
    linarith
  have hne : (L.edgeLength σ j : ℝ) ≠ 0 := ne_of_gt hlen_pos
  have hcomb : toReal (L.vertex σ) + t • toReal (F.edgeStep σ j)
      = (1 - t / (L.edgeLength σ j : ℝ)) • toReal (L.vertex σ)
        + (t / (L.edgeLength σ j : ℝ)) • toReal (L.vertex (F.adj σ j)) := by
    rw [L.vertex_adj_eq σ j, toReal_add, toReal_smul]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]; ring
  rw [hcomb]
  have ha : 0 ≤ 1 - t / (L.edgeLength σ j : ℝ) := by
    have : t / (L.edgeLength σ j : ℝ) ≤ 1 := (div_le_one hlen_pos).mpr htle
    linarith
  exact L.convex_toSet (L.vertex_mem σ) (L.vertex_mem (F.adj σ j))
    ha (div_nonneg ht0 (le_of_lt hlen_pos)) (by ring)

private def oppIdx' (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) : Fin d :=
  Classical.choose (F.adj_opp_pairing σ j)

private def oppRay' (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) : F.RayIdx :=
  F.coneRays (F.adj σ j) (oppIdx' F σ j)

private lemma oppRay'_ne_coneRays (F : SmoothFanD d) (σ : F.ConeIdx) (j l : Fin d) :
    F.coneRays σ l ≠ oppRay' F σ j :=
  (Classical.choose_spec (F.adj_opp_pairing σ j)).1 l

private lemma E_oppRay'_edgeStep (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) :
    E F (oppRay' F σ j) (F.edgeStep σ j) = 1 :=
  (Classical.choose_spec (F.adj_opp_pairing σ j)).2

private lemma adj_coneRays_eq_opp_or_shared' (F : SmoothFanD d) (σ : F.ConeIdx) (j m : Fin d) :
    m = oppIdx' F σ j ∨ ∃ l : Fin d, l ≠ j ∧ F.coneRays (F.adj σ j) m = F.coneRays σ l := by
  by_cases hm : m = oppIdx' F σ j
  · exact Or.inl hm
  · right
    let f : {l : Fin d // l ∈ Finset.univ.erase j} → Fin d :=
      fun l => Classical.choose (F.adj_shares σ j l.1 (Finset.mem_erase.mp l.2).1)
    have hf_eq : ∀ l, F.coneRays (F.adj σ j) (f l) = F.coneRays σ l.1 :=
      fun l => Classical.choose_spec (F.adj_shares σ j l.1 (Finset.mem_erase.mp l.2).1)
    have hf_inj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply F.coneRays_injective σ
      rw [← hf_eq a, ← hf_eq b, hab]
    let img : Finset (Fin d) := (Finset.univ.erase j).attach.image f
    have hsub : img ⊆ Finset.univ.erase (oppIdx' F σ j) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h1 : F.coneRays σ l.1 = oppRay' F σ j := by
        rw [← hf_eq l, heq]; rfl
      exact oppRay'_ne_coneRays F σ j l.1 h1
    have hcard : (Finset.univ.erase (oppIdx' F σ j)).card ≤ img.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach,
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    have heq_set : img = Finset.univ.erase (oppIdx' F σ j) :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hm_img : m ∈ img := heq_set ▸ Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hm_img with ⟨l, _, hfl⟩
    exact ⟨l.1, (Finset.mem_erase.mp l.2).1, hfl ▸ hf_eq l⟩

private lemma eq_oppRay'_of_tight_adj {L : SmoothPolytopeD F} {σ : F.ConeIdx} {j : Fin d}
    {r : F.RayIdx} (hpos : 0 < D L r (L.vertex σ))
    (hzero : D L r (L.vertex (F.adj σ j)) = 0) :
    r = oppRay' F σ j := by
  obtain ⟨m, hm⟩ := exists_coneRay_of_D_eq_zero' hzero
  rcases adj_coneRays_eq_opp_or_shared' F σ j m with rfl | ⟨l, _, hml⟩
  · exact hm.symm
  · have hrl : r = F.coneRays σ l := by rw [← hm, hml]
    rw [hrl, D_tight] at hpos
    omega

private lemma D_oppRay'_eq_edgeLength (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    D L (oppRay' F σ j) (L.vertex σ) = L.edgeLength σ j := by
  have h0 : D L (oppRay' F σ j) (L.vertex (F.adj σ j)) = 0 :=
    D_tight L (F.adj σ j) (oppIdx' F σ j)
  rw [L.vertex_adj_eq σ j, D_add, E_smul, E_oppRay'_edgeStep, mul_one] at h0
  omega

/-- Returning edge step from `F.adj σ j` along `oppIdx' F σ j` is `-F.edgeStep σ j`. -/
private lemma edgeStep_adj_oppIdx' (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    F.edgeStep (F.adj σ j) (oppIdx' F σ j) = -F.edgeStep σ j := by
  have hback : L.vertex σ = chartPt L (F.adj σ j)
      (fun k => if k = oppIdx' F σ j then L.edgeLength σ j else 0) := by
    have hc := chartPt_coords L (F.adj σ j) (L.vertex σ)
    have hfun : (fun k => D L (F.coneRays (F.adj σ j) k) (L.vertex σ))
        = (fun k => if k = oppIdx' F σ j then L.edgeLength σ j else 0) := by
      ext k
      rcases adj_coneRays_eq_opp_or_shared' F σ j k with rfl | ⟨l, _, hkl⟩
      · simp only [ite_true]
        exact D_oppRay'_eq_edgeLength L σ j
      · have hne : k ≠ oppIdx' F σ j := by
          intro h; subst h
          exact oppRay'_ne_coneRays F σ j l hkl.symm
        simp [hne, hkl, D_tight]
    rw [← hfun]; exact hc.symm
  have h1 : L.vertex σ = L.vertex (F.adj σ j) + L.edgeLength σ j • F.edgeStep (F.adj σ j) (oppIdx' F σ j) := by
    simpa [chartPt] using hback
  have h2 : L.vertex (F.adj σ j) = L.vertex σ + L.edgeLength σ j • F.edgeStep σ j :=
    L.vertex_adj_eq σ j
  have hlen : 1 ≤ L.edgeLength σ j := L.edgeLength_pos σ j
  ext k
  have hk1 := congrFun h1 k
  have hk2 := congrFun h2 k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hk1 hk2 ⊢
  nlinarith

private lemma D_oppRay'_eq (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) (p : Fin d → ℤ) :
    D L (oppRay' F σ j) p = L.edgeLength σ j - D L (F.coneRays σ j) p +
      ∑ l ∈ Finset.univ.erase j,
        (-E F (oppRay' F σ j) (F.edgeStep σ l)) * D L (F.coneRays σ l) p := by
  rw [D_expand_at_cone' L σ (oppRay' F σ j) p, D_oppRay'_eq_edgeLength L σ j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), E_oppRay'_edgeStep]
  ring

end PrivateHelpers

/-! ### 1. Smooth 2D Polygon Turning & Lemma `polysq` (Section 8) -/

section PolySq

/-- Direct `m = 2` specialization of `turning_bound` (`Oda4D/Geometry.lean`):
    `B + 2*d - 1 ≤ F 2`. -/
lemma turning_bound_at_two (F : ℕ → ℝ) (B d : ℝ)
    (h0 : F 0 = B) (hstep : ∀ j : ℕ, d - (j : ℝ) ≤ F (j + 1) - F j) :
    B + 2 * d - 1 ≤ F 2 := by
  have h := turning_bound F B d h0 hstep 2
  norm_num at h
  linarith

/-- On a compact set `K ⊆ ℝ × ℝ`, if the horizontal slice `{s | (s, 2) ∈ K}` is nonempty
    and its right-endpoint function `F m = sSup {s | (s, m) ∈ K}` satisfies the turning
    hypotheses of `turning_bound`, then `K` contains a point `(s, 2)` with `s ≥ B + 2*d - 1`. -/
lemma turning_bound_exists_pt_horiz {K : Set (ℝ × ℝ)} (hcomp : IsCompact K)
    {B d : ℝ} (hne : ({s : ℝ | (s, (2 : ℝ)) ∈ K}).Nonempty)
    (h0 : sSup {s : ℝ | (s, (0 : ℝ)) ∈ K} = B)
    (hstep : ∀ j : ℕ, d - (j : ℝ) ≤
      sSup {s : ℝ | (s, ((j + 1 : ℕ) : ℝ)) ∈ K} - sSup {s : ℝ | (s, (j : ℝ)) ∈ K}) :
    ∃ s : ℝ, B + 2 * d - 1 ≤ s ∧ (s, (2 : ℝ)) ∈ K := by
  let S : Set (ℝ × ℝ) := K ∩ {p : ℝ × ℝ | p.2 = 2}
  have hS_comp : IsCompact S :=
    hcomp.inter_right (isClosed_eq continuous_snd continuous_const)
  have hslice_eq : Prod.fst '' S = {s : ℝ | (s, (2 : ℝ)) ∈ K} := by
    ext s
    constructor
    · rintro ⟨⟨a, b⟩, ⟨habK, rfl⟩, rfl⟩; exact habK
    · intro hs; exact ⟨(s, 2), ⟨hs, rfl⟩, rfl⟩
  have hslice_comp : IsCompact {s : ℝ | (s, (2 : ℝ)) ∈ K} := by
    rw [← hslice_eq]; exact hS_comp.image continuous_fst
  have hsup_mem : sSup {s : ℝ | (s, (2 : ℝ)) ∈ K} ∈ {s : ℝ | (s, (2 : ℝ)) ∈ K} :=
    hslice_comp.sSup_mem hne
  have hbd := turning_bound_at_two (fun m : ℕ => sSup {s : ℝ | (s, (m : ℝ)) ∈ K}) B d
    (by simpa using h0) hstep
  exact ⟨sSup {s : ℝ | (s, (2 : ℝ)) ∈ K}, by simpa using hbd, hsup_mem⟩

/-- Symmetric vertical version of `turning_bound_exists_pt_horiz`:
    `K` contains a point `(2, r)` with `r ≥ A + 2*c - 1`. -/
lemma turning_bound_exists_pt_vert {K : Set (ℝ × ℝ)} (hcomp : IsCompact K)
    {A c : ℝ} (hne : ({r : ℝ | ((2 : ℝ), r) ∈ K}).Nonempty)
    (h0 : sSup {r : ℝ | ((0 : ℝ), r) ∈ K} = A)
    (hstep : ∀ j : ℕ, c - (j : ℝ) ≤
      sSup {r : ℝ | (((j + 1 : ℕ) : ℝ), r) ∈ K} - sSup {r : ℝ | ((j : ℝ), r) ∈ K}) :
    ∃ r : ℝ, A + 2 * c - 1 ≤ r ∧ ((2 : ℝ), r) ∈ K := by
  let S : Set (ℝ × ℝ) := K ∩ {p : ℝ × ℝ | p.1 = 2}
  have hS_comp : IsCompact S :=
    hcomp.inter_right (isClosed_eq continuous_fst continuous_const)
  have hslice_eq : Prod.snd '' S = {r : ℝ | ((2 : ℝ), r) ∈ K} := by
    ext r
    constructor
    · rintro ⟨⟨a, b⟩, ⟨habK, rfl⟩, rfl⟩; exact habK
    · intro hr; exact ⟨(2, r), ⟨hr, rfl⟩, rfl⟩
  have hslice_comp : IsCompact {r : ℝ | ((2 : ℝ), r) ∈ K} := by
    rw [← hslice_eq]; exact hS_comp.image continuous_snd
  have hsup_mem : sSup {r : ℝ | ((2 : ℝ), r) ∈ K} ∈ {r : ℝ | ((2 : ℝ), r) ∈ K} :=
    hslice_comp.sSup_mem hne
  have hbd := turning_bound_at_two (fun m : ℕ => sSup {r : ℝ | ((m : ℝ), r) ∈ K}) A c
    (by simpa using h0) hstep
  exact ⟨sSup {r : ℝ | ((2 : ℝ), r) ∈ K}, by simpa using hbd, hsup_mem⟩

private lemma prod_convex_horiz {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {x₁ x₂ x y : ℝ} (h₁ : (x₁, y) ∈ K) (h₂ : (x₂, y) ∈ K)
    (hx1 : x₁ ≤ x) (hx2 : x ≤ x₂) : (x, y) ∈ K := by
  rcases hx1.eq_or_lt with rfl | hlt
  · exact h₁
  · have hpos : 0 < x₂ - x₁ := by linarith
    have hne : x₂ - x₁ ≠ 0 := ne_of_gt hpos
    let t : ℝ := (x - x₁) / (x₂ - x₁)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hpos)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      linarith
    have hcomb := hK h₁ h₂ ht1 ht0 (by ring)
    have heq : (1 - t) • (x₁, y) + t • (x₂, y) = (x, y) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
        field_simp [hne]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    rwa [heq] at hcomb

private lemma prod_convex_vert {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {x y₁ y₂ y : ℝ} (h₁ : (x, y₁) ∈ K) (h₂ : (x, y₂) ∈ K)
    (hy1 : y₁ ≤ y) (hy2 : y ≤ y₂) : (x, y) ∈ K := by
  rcases hy1.eq_or_lt with rfl | hlt
  · exact h₁
  · have hpos : 0 < y₂ - y₁ := by linarith
    have hne : y₂ - y₁ ≠ 0 := ne_of_gt hpos
    let t : ℝ := (y - y₁) / (y₂ - y₁)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hpos)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      linarith
    have hcomb := hK h₁ h₂ ht1 ht0 (by ring)
    have heq : (1 - t) • (x, y₁) + t • (x, y₂) = (x, y) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
        field_simp [hne]; ring
    rwa [heq] at hcomb

/-- **Lemma `polysq` (Abstract 2D convex square `[1, 2]^2 ⊆ K`):**
    If a convex set `K ⊆ ℝ × ℝ` contains `[0, B + d] × {1}`, `{1} × [0, A + c]`
    (`A, B, c, d ≥ 1`), and a turning point `(s*, 2)` with `s* ≥ B + 2*d - 1`,
    then horizontally bracketing `(2, 2)` between `(1, 2)` and `(s*, 2)` yields `[1, 2]^2 ⊆ K`. -/
theorem polysq_square_of_turning {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {A B c d : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hstrip_s : ∀ s : ℝ, 0 ≤ s → s ≤ ((B + d : ℤ) : ℝ) → (s, 1) ∈ K)
    (hstrip_r : ∀ r : ℝ, 0 ≤ r → r ≤ ((A + c : ℤ) : ℝ) → (1, r) ∈ K)
    (hturn_s : ∃ s : ℝ, ((B + 2 * d - 1 : ℤ) : ℝ) ≤ s ∧ (s, 2) ∈ K) :
    ∀ s r : ℝ, 1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 → (s, r) ∈ K := by
  have h11 : ((1 : ℝ), (1 : ℝ)) ∈ K :=
    hstrip_s 1 (by norm_num) (by exact_mod_cast (by omega : (1 : ℤ) ≤ B + d))
  have h21 : ((2 : ℝ), (1 : ℝ)) ∈ K :=
    hstrip_s 2 (by norm_num) (by exact_mod_cast (by omega : (2 : ℤ) ≤ B + d))
  have h12 : ((1 : ℝ), (2 : ℝ)) ∈ K :=
    hstrip_r 2 (by norm_num) (by exact_mod_cast (by omega : (2 : ℤ) ≤ A + c))
  obtain ⟨s_hi, hs_ge, hs_mem⟩ := hturn_s
  have h2_le_s : (2 : ℝ) ≤ s_hi := by
    have h2 : ((2 : ℤ) : ℝ) ≤ ((B + 2 * d - 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (2 : ℤ) ≤ B + 2 * d - 1)
    push_cast at h2 hs_ge
    linarith
  have h22 : ((2 : ℝ), (2 : ℝ)) ∈ K :=
    prod_convex_horiz hK h12 hs_mem (by norm_num) h2_le_s
  intro s r hs1 hs2 hr1 hr2
  have hs_bot : (s, (1 : ℝ)) ∈ K := prod_convex_horiz hK h11 h21 hs1 hs2
  have hs_top : (s, (2 : ℝ)) ∈ K := prod_convex_horiz hK h12 h22 hs1 hs2
  exact prod_convex_vert hK hs_bot hs_top hr1 hr2

/-- Every lattice point `(s, r) ∈ {1, 2} × {1, 2}` lies in `K` under `polysq_square_of_turning`. -/
lemma polysq_lattice_square {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {A B c d : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hstrip_s : ∀ s : ℝ, 0 ≤ s → s ≤ ((B + d : ℤ) : ℝ) → (s, 1) ∈ K)
    (hstrip_r : ∀ r : ℝ, 0 ≤ r → r ≤ ((A + c : ℤ) : ℝ) → (1, r) ∈ K)
    (hturn_s : ∃ s : ℝ, ((B + 2 * d - 1 : ℤ) : ℝ) ≤ s ∧ (s, 2) ∈ K)
    {s r : ℤ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    ((s : ℝ), (r : ℝ)) ∈ K :=
  polysq_square_of_turning hK hA hB hc hd hstrip_s hstrip_r hturn_s (s : ℝ) (r : ℝ)
    (by exact_mod_cast hs1) (by exact_mod_cast hs2)
    (by exact_mod_cast hr1) (by exact_mod_cast hr2)

/-- **Vertical reach `(2, 3) ∈ K` when `c ≥ 2`:**
    From `(2, 2) ∈ K` and a vertical turning point `(2, r*) ∈ K` with `r* ≥ A + 2*c - 1 ≥ 4`,
    `(2, 3)` belongs to `K`. -/
lemma polysq_two_three_of_c_ge_two {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {A c : ℤ} (hA : 1 ≤ A) (hc2 : 2 ≤ c)
    (h22 : ((2 : ℝ), (2 : ℝ)) ∈ K)
    (hturn_r : ∃ r : ℝ, ((A + 2 * c - 1 : ℤ) : ℝ) ≤ r ∧ ((2 : ℝ), r) ∈ K) :
    ((2 : ℝ), (3 : ℝ)) ∈ K := by
  obtain ⟨r_hi, hr_ge, hr_mem⟩ := hturn_r
  have h3_le : (3 : ℝ) ≤ r_hi := by
    have h4 : ((4 : ℤ) : ℝ) ≤ ((A + 2 * c - 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (4 : ℤ) ≤ A + 2 * c - 1)
    push_cast at h4 hr_ge
    linarith
  exact prod_convex_vert hK h22 hr_mem (by norm_num) h3_le

/-- Full abstract 2D `polysq` driven directly by `turning_bound` on a compact convex `K ⊆ ℝ × ℝ`. -/
theorem polysq_convex_from_turning {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hcomp : IsCompact K)
    {A B c d : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hstrip_s : ∀ s : ℝ, 0 ≤ s → s ≤ ((B + d : ℤ) : ℝ) → (s, 1) ∈ K)
    (hstrip_r : ∀ r : ℝ, 0 ≤ r → r ≤ ((A + c : ℤ) : ℝ) → (1, r) ∈ K)
    (hF0 : sSup {s : ℝ | (s, (0 : ℝ)) ∈ K} = (B : ℝ))
    (hFstep : ∀ j : ℕ, (d : ℝ) - (j : ℝ) ≤
      sSup {s : ℝ | (s, ((j + 1 : ℕ) : ℝ)) ∈ K} - sSup {s : ℝ | (s, (j : ℝ)) ∈ K})
    (hG0 : sSup {r : ℝ | ((0 : ℝ), r) ∈ K} = (A : ℝ))
    (hGstep : ∀ j : ℕ, (c : ℝ) - (j : ℝ) ≤
      sSup {r : ℝ | (((j + 1 : ℕ) : ℝ), r) ∈ K} - sSup {r : ℝ | ((j : ℝ), r) ∈ K}) :
    (∀ s r : ℝ, 1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 → (s, r) ∈ K) ∧
    (∃ s : ℝ, ((B + 2 * d - 1 : ℤ) : ℝ) ≤ s ∧ (s, 2) ∈ K) ∧
    (∃ r : ℝ, ((A + 2 * c - 1 : ℤ) : ℝ) ≤ r ∧ (2, r) ∈ K) ∧
    (2 ≤ c → ((2 : ℝ), (3 : ℝ)) ∈ K) := by
  have h12 : ((1 : ℝ), (2 : ℝ)) ∈ K :=
    hstrip_r 2 (by norm_num) (by exact_mod_cast (by omega : (2 : ℤ) ≤ A + c))
  have h21 : ((2 : ℝ), (1 : ℝ)) ∈ K :=
    hstrip_s 2 (by norm_num) (by exact_mod_cast (by omega : (2 : ℤ) ≤ B + d))
  have hturn_s : ∃ s : ℝ, ((B + 2 * d - 1 : ℤ) : ℝ) ≤ s ∧ (s, 2) ∈ K := by
    obtain ⟨s, hs, hsm⟩ := turning_bound_exists_pt_horiz hcomp ⟨1, h12⟩ hF0 hFstep
    exact ⟨s, by push_cast; linarith, hsm⟩
  have hturn_r : ∃ r : ℝ, ((A + 2 * c - 1 : ℤ) : ℝ) ≤ r ∧ (2, r) ∈ K := by
    obtain ⟨r, hr, hrm⟩ := turning_bound_exists_pt_vert hcomp ⟨1, h21⟩ hG0 hGstep
    exact ⟨r, by push_cast; linarith, hrm⟩
  have hsq := polysq_square_of_turning hK hA hB hc hd hstrip_s hstrip_r hturn_s
  refine ⟨hsq, hturn_s, hturn_r, fun hc2 =>
    polysq_two_three_of_c_ge_two hK hA hc2 (hsq 2 2 (by norm_num) le_rfl (by norm_num) le_rfl) hturn_r⟩

/-! #### Smooth 2-face Lemma `polysq` directly on `SmoothPolytopeD F` -/

/-- Real point on the 2-face of `L` at cone `σ` spanned by coordinate slots `j_s, j_r`
    with incident slacks `(s, r)` and all other `d - 2` incident slacks at `0`. -/
def twoFacePtR {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (j_s j_r : Fin d) (s r : ℝ) : Fin d → ℝ :=
  chartPtR L σ (fun l => if l = j_s then s else if l = j_r then r else 0)

/-- Integer point on the 2-face of `L` at cone `σ` spanned by coordinate slots `j_s, j_r`. -/
def twoFacePt {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (j_s j_r : Fin d) (s r : ℤ) : Fin d → ℤ :=
  chartPt L σ (fun l => if l = j_s then s else if l = j_r then r else 0)

lemma toReal_twoFacePt {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (j_s j_r : Fin d) (s r : ℤ) :
    toReal (twoFacePt L σ j_s j_r s r) = twoFacePtR L σ j_s j_r (s : ℝ) (r : ℝ) := by
  unfold twoFacePt twoFacePtR
  rw [toReal_chartPt']
  congr 1
  ext l
  split_ifs <;> simp

private lemma twoFacePtR_swap {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {j_s j_r : Fin d} (hne : j_s ≠ j_r) (s r : ℝ) :
    twoFacePtR L σ j_r j_s r s = twoFacePtR L σ j_s j_r s r := by
  unfold twoFacePtR
  congr 1
  ext l
  by_cases h1 : l = j_s
  · subst h1; simp [hne]
  · by_cases h2 : l = j_r
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Core one-sided smooth 2-face lifting and height-2 turning step:
    releasing `j_s` (edge length `B ≥ 1`, next facet slope `d_sl = -E(oppRay, e_{j_r})`) gives
    1. `[0, B + d_sl] × {1}` inside the 2-face, and
    2. whenever `(1, 2)` lies in the 2-face, a point `(s, 2)` in the 2-face with
       `s ≥ B + 2*d_sl - 1`. -/
private lemma smooth_twoface_strip_and_turn {d : ℕ} {F : SmoothFanD d}
    (L : SmoothPolytopeD F) (σ : F.ConeIdx) {j_s j_r : Fin d} (hne : j_s ≠ j_r) :
    let B := L.edgeLength σ j_s
    let d_sl := -E F (oppRay' F σ j_s) (F.edgeStep σ j_r)
    (∀ s : ℝ, 0 ≤ s → s ≤ ((B + d_sl : ℤ) : ℝ) → twoFacePtR L σ j_s j_r s 1 ∈ L.toSet) ∧
    (twoFacePtR L σ j_s j_r 1 2 ∈ L.toSet →
      ∃ s : ℝ, ((B + 2 * d_sl - 1 : ℤ) : ℝ) ≤ s ∧ twoFacePtR L σ j_s j_r s 2 ∈ L.toSet) := by
  intro B d_sl
  set τ := F.adj σ j_s
  set r_opp := oppRay' F σ j_s
  obtain ⟨m_r, hm_r⟩ := F.adj_shares σ j_s j_r hne.symm
  have hE_r : E F (F.coneRays σ j_r) (F.edgeStep τ m_r) = -1 := by
    rw [← hm_r]; simpa [E] using F.intPairing_coneRay_edgeStep τ m_r m_r
  have hE_other : ∀ l : Fin d, l ≠ j_s → l ≠ j_r →
      E F (F.coneRays σ l) (F.edgeStep τ m_r) = 0 := by
    intro l hls hlr
    obtain ⟨m_l, hm_l⟩ := F.adj_shares σ j_s l hls
    have hm_ne : m_l ≠ m_r := by
      intro heq; rw [heq, hm_r] at hm_l
      exact hlr (F.coneRays_injective σ hm_l.symm)
    rw [← hm_l]; simpa [E, hm_ne] using F.intPairing_coneRay_edgeStep τ m_l m_r
  have hm_opp_ne : oppIdx' F σ j_s ≠ m_r := by
    intro heq
    have h1 : F.coneRays σ j_r = r_opp := by rw [← hm_r, ← heq]; rfl
    exact oppRay'_ne_coneRays F σ j_s j_r h1
  have hE_opp : E F r_opp (F.edgeStep τ m_r) = 0 := by
    change intPairing (F.ray (F.coneRays τ (oppIdx' F σ j_s))) (F.edgeStep τ m_r) = 0
    simpa [hm_opp_ne] using F.intPairing_coneRay_edgeStep τ (oppIdx' F σ j_s) m_r
  have hτ_s : D L (F.coneRays σ j_s) (L.vertex τ) = B := by
    rw [L.vertex_adj_eq σ j_s, D_add, D_tight, E_smul]
    have h1 := F.intPairing_coneRay_edgeStep σ j_s j_s
    simp only [ite_true] at h1
    change 0 - B * intPairing (F.ray (F.coneRays σ j_s)) (F.edgeStep σ j_s) = B
    rw [h1]; ring
  have hτ_other : ∀ l : Fin d, l ≠ j_s → D L (F.coneRays σ l) (L.vertex τ) = 0 := by
    intro l hls
    obtain ⟨m_l, hm_l⟩ := F.adj_shares σ j_s l hls
    rw [← hm_l, D_tight]
  have hE_s : E F (F.coneRays σ j_s) (F.edgeStep τ m_r) = -d_sl := by
    have h0 : D L r_opp (L.vertex τ + F.edgeStep τ m_r) = 0 := by
      rw [D_add, hE_opp, sub_zero]
      exact D_tight L τ (oppIdx' F σ j_s)
    rw [D_oppRay'_eq L σ j_s] at h0
    have hs1 : D L (F.coneRays σ j_s) (L.vertex τ + F.edgeStep τ m_r)
        = B - E F (F.coneRays σ j_s) (F.edgeStep τ m_r) := by
      rw [D_add, hτ_s]
    have hsum : ∑ l ∈ Finset.univ.erase j_s,
        (-E F r_opp (F.edgeStep σ l)) * D L (F.coneRays σ l) (L.vertex τ + F.edgeStep τ m_r)
        = d_sl := by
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
    rw [hs1, hsum] at h0
    change B - (B - E F (F.coneRays σ j_s) (F.edgeStep τ m_r)) + d_sl = 0 at h0
    linarith
  have hedge_pt : ∀ t : ℝ, 0 ≤ t → t ≤ (L.edgeLength τ m_r : ℝ) →
      twoFacePtR L σ j_s j_r ((B : ℝ) + t * (d_sl : ℝ)) t ∈ L.toSet := by
    intro t ht0 htle
    have hmem := edge_point_mem' L τ m_r ht0 htle
    have heq : toReal (L.vertex τ) + t • toReal (F.edgeStep τ m_r)
        = twoFacePtR L σ j_s j_r ((B : ℝ) + t * (d_sl : ℝ)) t := by
      rw [← chartPtR_coords' L σ (toReal (L.vertex τ) + t • toReal (F.edgeStep τ m_r))]
      unfold twoFacePtR
      congr 1
      ext l
      rw [DR_add_smul_int', DR_toReal']
      by_cases hls : l = j_s
      · subst l; simp only [ite_true, hτ_s, hE_s]; push_cast; ring
      · by_cases hlr : l = j_r
        · subst l; simp only [hls, ite_false, ite_true, hτ_other j_r hne.symm, hE_r]; push_cast; ring
        · simp only [hls, hlr, ite_false, hτ_other l hls, hE_other l hls hlr]; push_cast; ring
    rwa [← heq]
  have hstrip : ∀ s : ℝ, 0 ≤ s → s ≤ ((B + d_sl : ℤ) : ℝ) →
      twoFacePtR L σ j_s j_r s 1 ∈ L.toSet := by
    have h01 : twoFacePtR L σ j_s j_r 0 1 ∈ L.toSet := by
      have hlenA : (1 : ℝ) ≤ (L.edgeLength σ j_r : ℝ) := by exact_mod_cast L.edgeLength_pos σ j_r
      have hmem := edge_point_mem' L σ j_r zero_le_one hlenA
      have heq : toReal (L.vertex σ) + (1 : ℝ) • toReal (F.edgeStep σ j_r)
          = twoFacePtR L σ j_s j_r 0 1 := by
        rw [← chartPtR_coords' L σ (toReal (L.vertex σ) + (1 : ℝ) • toReal (F.edgeStep σ j_r))]
        unfold twoFacePtR
        congr 1
        ext l
        rw [DR_add_smul_int', DR_tight']
        dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep σ l j_r]
        by_cases hls : l = j_s
        · subst hls; simp [hne]
        · by_cases hlr : l = j_r
          · subst hlr; simp [hne.symm]
          · simp [hls, hlr]
      rwa [← heq]
    have h11 : twoFacePtR L σ j_s j_r ((B + d_sl : ℤ) : ℝ) 1 ∈ L.toSet := by
      have hlen1 : (1 : ℝ) ≤ (L.edgeLength τ m_r : ℝ) := by exact_mod_cast L.edgeLength_pos τ m_r
      have h := hedge_pt 1 zero_le_one hlen1
      push_cast at h ⊢
      simpa using h
    intro s hs0 hsle
    rcases hs0.eq_or_lt with rfl | hpos_s
    · exact h01
    · have hbd_pos : (0 : ℝ) < ((B + d_sl : ℤ) : ℝ) := by linarith
      have hne0 : ((B + d_sl : ℤ) : ℝ) ≠ 0 := ne_of_gt hbd_pos
      let lam : ℝ := s / ((B + d_sl : ℤ) : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hpos_s) (le_of_lt hbd_pos)
      have hlam1 : 0 ≤ 1 - lam := by
        have : lam ≤ 1 := (div_le_one hbd_pos).mpr hsle
        linarith
      have hconv := chartPtR_convex' h01 h11 hlam1 hlam0 (by ring)
      convert hconv using 1
      unfold twoFacePtR
      congr 1
      ext l
      split_ifs
      · dsimp only [lam]; field_simp [hne0]; ring
      · ring
      · ring
  refine ⟨hstrip, fun h12 => ?_⟩
  set ℓ := L.edgeLength τ m_r
  have hℓ_pos : 1 ≤ ℓ := L.edgeLength_pos τ m_r
  by_cases hℓ2 : 2 ≤ ℓ
  · refine ⟨((B + 2 * d_sl : ℤ) : ℝ), ?_, ?_⟩
    · have : (B + 2 * d_sl - 1 : ℤ) ≤ B + 2 * d_sl := by omega
      exact_mod_cast this
    · have h2le : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
      have h := hedge_pt 2 (by norm_num) h2le
      push_cast at h ⊢
      simpa [mul_comm] using h
  · have hℓ1 : ℓ = 1 := by omega
    set ρ := F.adj τ m_r
    obtain ⟨m_opp, hm_opp⟩ := F.adj_shares τ m_r (oppIdx' F σ j_s) hm_opp_ne
    change F.coneRays ρ m_opp = r_opp at hm_opp
    set e_next := F.edgeStep ρ m_opp
    have hρ_eq : L.vertex ρ = L.vertex τ + F.edgeStep τ m_r := by
      simpa [ρ, ℓ, hℓ1] using L.vertex_adj_eq τ m_r
    have hρ_s : D L (F.coneRays σ j_s) (L.vertex ρ) = B + d_sl := by
      rw [hρ_eq, D_add, hτ_s, hE_s]; ring
    have hρ_r : D L (F.coneRays σ j_r) (L.vertex ρ) = 1 := by
      rw [hρ_eq, D_add, hτ_other j_r hne.symm, hE_r]; ring
    have hρ_other : ∀ l : Fin d, l ≠ j_s → l ≠ j_r → D L (F.coneRays σ l) (L.vertex ρ) = 0 := by
      intro l hls hlr
      rw [hρ_eq, D_add, hτ_other l hls, hE_other l hls hlr]; ring
    have hEn_other : ∀ l : Fin d, l ≠ j_s → l ≠ j_r → E F (F.coneRays σ l) e_next = 0 := by
      intro l hls hlr
      obtain ⟨m_l, hm_l⟩ := F.adj_shares σ j_s l hls
      have hm_ne : m_l ≠ m_r := by
        intro heq; rw [heq, hm_r] at hm_l
        exact hlr (F.coneRays_injective σ hm_l.symm)
      obtain ⟨n_l, hn_l⟩ := F.adj_shares τ m_r m_l hm_ne
      have hn_eq : F.coneRays ρ n_l = F.coneRays σ l := hn_l.trans hm_l
      have hn_ne : n_l ≠ m_opp := by
        intro heq
        have h1 : F.coneRays σ l = r_opp := by rw [← hn_eq, heq, hm_opp]
        exact oppRay'_ne_coneRays F σ j_s l h1
      rw [← hn_eq]; simpa [E, e_next, hn_ne] using F.intPairing_coneRay_edgeStep ρ n_l m_opp
    set a' : ℤ := -E F (F.coneRays σ j_s) e_next
    set b' : ℤ := -E F (F.coneRays σ j_r) e_next
    have hdet : d_sl * b' - a' = 1 := by
      have h1 : D L r_opp (L.vertex ρ + e_next) = 1 := by
        rw [← hm_opp, D_add, D_tight]
        have he := F.intPairing_coneRay_edgeStep ρ m_opp m_opp
        simp only [ite_true] at he
        change 0 - intPairing (F.ray (F.coneRays ρ m_opp)) (F.edgeStep ρ m_opp) = 1
        rw [he]; ring
      rw [D_oppRay'_eq L σ j_s] at h1
      have hs' : D L (F.coneRays σ j_s) (L.vertex ρ + e_next) = B + d_sl + a' := by
        rw [D_add, hρ_s]; dsimp only [a']; ring
      have hsum : ∑ l ∈ Finset.univ.erase j_s,
          (-E F r_opp (F.edgeStep σ l)) * D L (F.coneRays σ l) (L.vertex ρ + e_next)
          = d_sl * (1 + b') := by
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
      change B - (B + d_sl + a') + d_sl * (1 + b') = 1 at h1
      linarith
    have hb'_pos : 1 ≤ b' := by
      set pt12 := twoFacePtR L σ j_s j_r 1 2
      have hexp := DR_expand_at_cone' L ρ (F.coneRays σ j_r) pt12
      have hlhs : DR L (F.coneRays σ j_r) pt12 = 2 := by
        dsimp only [pt12, twoFacePtR]
        rw [DR_chartPtR_coneRay']
        simp [hne.symm]
      rw [hlhs, hρ_r] at hexp
      have hterm_le : ∀ k : Fin d,
          (-(E F (F.coneRays σ j_r) (F.edgeStep ρ k)) : ℝ) * DR L (F.coneRays ρ k) pt12
            ≤ if k = m_opp then (b' : ℝ) * DR L r_opp pt12 else 0 := by
        intro k
        by_cases hk_opp : k = m_opp
        · subst k
          simp only [ite_true, hm_opp]
          dsimp only [b', e_next]
          push_cast; exact le_rfl
        · simp only [hk_opp, ite_false]
          rcases adj_coneRays_eq_opp_or_shared' F τ m_r k with rfl | ⟨m, hm_ne, hkm⟩
          · have hret : F.edgeStep ρ (oppIdx' F τ m_r) = -F.edgeStep τ m_r :=
              edgeStep_adj_oppIdx' L τ m_r
            have hE_ret : E F (F.coneRays σ j_r) (F.edgeStep ρ (oppIdx' F τ m_r)) = 1 := by
              rw [hret]
              change intPairing (F.ray (F.coneRays σ j_r)) (-F.edgeStep τ m_r) = 1
              rw [intPairing_neg_right]
              have := hE_r; unfold E at this; omega
            rw [hE_ret]
            have hnn : 0 ≤ DR L (F.coneRays ρ (oppIdx' F τ m_r)) pt12 :=
              mem_toSet_iff_DR.mp h12 _
            push_cast; linarith
          · rcases adj_coneRays_eq_opp_or_shared' F σ j_s m with rfl | ⟨l, hls, hml⟩
            · exfalso
              have h1 : F.coneRays ρ k = F.coneRays ρ m_opp := by rw [hkm, hm_opp]; rfl
              exact hk_opp (F.coneRays_injective ρ h1)
            · have hlr : l ≠ j_r := by
                intro heq; subst heq
                have : F.coneRays τ m = F.coneRays τ m_r := hml.trans hm_r.symm
                exact hm_ne (F.coneRays_injective τ this)
              have hzero : DR L (F.coneRays ρ k) pt12 = 0 := by
                rw [hkm, hml]
                dsimp only [pt12, twoFacePtR]
                rw [DR_chartPtR_coneRay']
                simp [hls, hlr]
              rw [hzero, mul_zero]
      have hsum_le : ∑ k : Fin d,
            (-(E F (F.coneRays σ j_r) (F.edgeStep ρ k)) : ℝ) * DR L (F.coneRays ρ k) pt12
          ≤ (b' : ℝ) * DR L r_opp pt12 := by
        calc ∑ k : Fin d,
              (-(E F (F.coneRays σ j_r) (F.edgeStep ρ k)) : ℝ) * DR L (F.coneRays ρ k) pt12
            ≤ ∑ k : Fin d, (if k = m_opp then (b' : ℝ) * DR L r_opp pt12 else 0) :=
              Finset.sum_le_sum fun k _ => hterm_le k
          _ = (b' : ℝ) * DR L r_opp pt12 := by simp
      have hprod_ge : (1 : ℝ) ≤ (b' : ℝ) * DR L r_opp pt12 := by
        push_cast at hexp; linarith
      have hropp_nn : 0 ≤ DR L r_opp pt12 := mem_toSet_iff_DR.mp h12 r_opp
      have hb'_r : (0 : ℝ) < (b' : ℝ) := by nlinarith
      have hb'_int : (0 : ℤ) < b' := by exact_mod_cast hb'_r
      omega
    have hb'_r : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'_pos
    have hb'_pos_r : (0 : ℝ) < (b' : ℝ) := by linarith
    have hb'_ne : (b' : ℝ) ≠ 0 := ne_of_gt hb'_pos_r
    let t : ℝ := 1 / (b' : ℝ)
    have ht0 : 0 ≤ t := div_nonneg zero_le_one (le_of_lt hb'_pos_r)
    have ht1 : t ≤ 1 := (div_le_one hb'_pos_r).mpr hb'_r
    have hlen_next : (1 : ℝ) ≤ (L.edgeLength ρ m_opp : ℝ) := by
      exact_mod_cast L.edgeLength_pos ρ m_opp
    have hpt_mem : toReal (L.vertex ρ) + t • toReal e_next ∈ L.toSet :=
      edge_point_mem' L ρ m_opp ht0 (ht1.trans hlen_next)
    have hpt_eq : toReal (L.vertex ρ) + t • toReal e_next
        = twoFacePtR L σ j_s j_r ((B : ℝ) + 2 * (d_sl : ℝ) - 1 / (b' : ℝ)) 2 := by
      rw [← chartPtR_coords' L σ (toReal (L.vertex ρ) + t • toReal e_next)]
      unfold twoFacePtR
      congr 1
      ext l
      rw [DR_add_smul_int', DR_toReal']
      by_cases hls : l = j_s
      · subst l
        simp only [ite_true, hρ_s]
        have ha_eq : E F (F.coneRays σ j_s) e_next = 1 - d_sl * b' := by
          dsimp only [a'] at hdet; omega
        rw [ha_eq]
        dsimp only [t]
        push_cast
        field_simp [hb'_ne]
        ring
      · by_cases hlr : l = j_r
        · subst l
          simp only [hls, ite_false, ite_true, hρ_r]
          have hb_eq : E F (F.coneRays σ j_r) e_next = -b' := by dsimp only [b']; ring
          rw [hb_eq]
          dsimp only [t]
          push_cast
          field_simp [hb'_ne]
          ring
        · simp only [hls, hlr, ite_false, hρ_other l hls hlr, hEn_other l hls hlr]
          push_cast; ring
    refine ⟨(B : ℝ) + 2 * (d_sl : ℝ) - 1 / (b' : ℝ), ?_, hpt_eq ▸ hpt_mem⟩
    push_cast
    linarith [ht1]

/-- **Lemma `polysq` directly on any smooth 2-face of `SmoothPolytopeD F` (arbitrary dimension `d`):**
    At a cone `σ` with distinct coordinate indices `j_s, j_r`, if the next facet slopes
    `d_sl = -E(oppRay(σ, j_s), e_{j_r}) ≥ 1` and `c_sl = -E(oppRay(σ, j_r), e_{j_s}) ≥ 1`,
    then the 2-face contains:
    1. `[0, B + d_sl] × {1}`,
    2. `{1} × [0, A + c_sl]`,
    3. a point `(s, 2)` with `s ≥ B + 2*d_sl - 1`,
    4. a point `(2, r)` with `r ≥ A + 2*c_sl - 1`,
    5. the entire square `[1, 2]^2` (and all four lattice points `{1, 2} × {1, 2}` via `InP`),
    6. and when `c_sl ≥ 2`, the point `(2, 3)` (both real and integer `InP`). -/
theorem smooth_twoface_polysq {d : ℕ} {F : SmoothFanD d}
    (L : SmoothPolytopeD F) (σ : F.ConeIdx) {j_s j_r : Fin d} (hne : j_s ≠ j_r)
    (hd : 1 ≤ -E F (oppRay' F σ j_s) (F.edgeStep σ j_r))
    (hc : 1 ≤ -E F (oppRay' F σ j_r) (F.edgeStep σ j_s)) :
    let B := L.edgeLength σ j_s
    let A := L.edgeLength σ j_r
    let d_sl := -E F (oppRay' F σ j_s) (F.edgeStep σ j_r)
    let c_sl := -E F (oppRay' F σ j_r) (F.edgeStep σ j_s)
    (∀ s : ℝ, 0 ≤ s → s ≤ ((B + d_sl : ℤ) : ℝ) → twoFacePtR L σ j_s j_r s 1 ∈ L.toSet) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ ((A + c_sl : ℤ) : ℝ) → twoFacePtR L σ j_s j_r 1 r ∈ L.toSet) ∧
    (∃ s : ℝ, ((B + 2 * d_sl - 1 : ℤ) : ℝ) ≤ s ∧ twoFacePtR L σ j_s j_r s 2 ∈ L.toSet) ∧
    (∃ r : ℝ, ((A + 2 * c_sl - 1 : ℤ) : ℝ) ≤ r ∧ twoFacePtR L σ j_s j_r 2 r ∈ L.toSet) ∧
    (∀ s r : ℝ, 1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 → twoFacePtR L σ j_s j_r s r ∈ L.toSet) ∧
    (∀ s r : ℤ, 1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 → InP L (twoFacePt L σ j_s j_r s r)) ∧
    (2 ≤ c_sl → twoFacePtR L σ j_s j_r 2 3 ∈ L.toSet ∧ InP L (twoFacePt L σ j_s j_r 2 3)) := by
  intro B A d_sl c_sl
  have hB : 1 ≤ B := L.edgeLength_pos σ j_s
  have hA : 1 ≤ A := L.edgeLength_pos σ j_r
  obtain ⟨hstrip_s, hturn_s_imp⟩ := smooth_twoface_strip_and_turn L σ hne
  obtain ⟨hstrip_r', hturn_r_imp'⟩ := smooth_twoface_strip_and_turn L σ hne.symm
  have hstrip_r : ∀ r : ℝ, 0 ≤ r → r ≤ ((A + c_sl : ℤ) : ℝ) →
      twoFacePtR L σ j_s j_r 1 r ∈ L.toSet := fun r hr0 hrle => by
    rw [← twoFacePtR_swap L σ hne 1 r]; exact hstrip_r' r hr0 hrle
  have h12 : twoFacePtR L σ j_s j_r 1 2 ∈ L.toSet :=
    hstrip_r 2 (by norm_num) (by exact_mod_cast (by omega : (2 : ℤ) ≤ A + c_sl))
  have h21 : twoFacePtR L σ j_s j_r 2 1 ∈ L.toSet :=
    hstrip_s 2 (by norm_num) (by exact_mod_cast (by omega : (2 : ℤ) ≤ B + d_sl))
  have hturn_s : ∃ s : ℝ, ((B + 2 * d_sl - 1 : ℤ) : ℝ) ≤ s ∧ twoFacePtR L σ j_s j_r s 2 ∈ L.toSet :=
    hturn_s_imp h12
  have hturn_r : ∃ r : ℝ, ((A + 2 * c_sl - 1 : ℤ) : ℝ) ≤ r ∧ twoFacePtR L σ j_s j_r 2 r ∈ L.toSet := by
    obtain ⟨r, hr, hrm⟩ := hturn_r_imp' (by rw [twoFacePtR_swap L σ hne]; exact h21)
    exact ⟨r, hr, by rw [← twoFacePtR_swap L σ hne]; exact hrm⟩
  let K : Set (ℝ × ℝ) := {p | twoFacePtR L σ j_s j_r p.1 p.2 ∈ L.toSet}
  have hK_conv : Convex ℝ K := by
    rintro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ a b ha hb hab
    have hconv := chartPtR_convex' h₁ h₂ ha hb hab
    change twoFacePtR L σ j_s j_r (a * s₁ + b * s₂) (a * r₁ + b * r₂) ∈ L.toSet
    convert hconv using 1
    unfold twoFacePtR
    congr 1
    ext l
    split_ifs <;> ring
  have hsq : ∀ s r : ℝ, 1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 → twoFacePtR L σ j_s j_r s r ∈ L.toSet :=
    polysq_square_of_turning hK_conv hA hB hc hd hstrip_s hstrip_r hturn_s
  refine ⟨hstrip_s, hstrip_r, hturn_s, hturn_r, hsq, fun s r hs1 hs2 hr1 hr2 => ?_, fun hc2 => ?_⟩
  · rw [inP_iff, toReal_twoFacePt]
    exact hsq (s : ℝ) (r : ℝ) (by exact_mod_cast hs1) (by exact_mod_cast hs2)
      (by exact_mod_cast hr1) (by exact_mod_cast hr2)
  · have h23 : twoFacePtR L σ j_s j_r 2 3 ∈ L.toSet :=
      polysq_two_three_of_c_ge_two hK_conv hA hc2
        (hsq 2 2 (by norm_num) le_rfl (by norm_num) le_rfl) hturn_r
    refine ⟨h23, ?_⟩
    rw [inP_iff, toReal_twoFacePt]
    simpa using h23

end PolySq

/-! ### 2. Lemma `fourpoly` (Four-Polygon Rectangles, Section 8) -/

section FourPoly

/-- 2-endpoint segment interpolation in 4D incident slack coordinates `(s, u, r, v)`,
    fixing `(s, r, v)` and varying `u ∈ [0, u_max]`. -/
lemma fourpoly_seg_u {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {s r v u_max u : ℝ}
    (h0 : chartPtR L σ ![s, 0, r, v] ∈ L.toSet)
    (h1 : chartPtR L σ ![s, u_max, r, v] ∈ L.toSet)
    (hu0 : 0 ≤ u) (hule : u ≤ u_max) :
    chartPtR L σ ![s, u, r, v] ∈ L.toSet := by
  rcases hu0.eq_or_lt with rfl | hpos
  · exact h0
  · have hmax_pos : 0 < u_max := by linarith
    have hne : u_max ≠ 0 := ne_of_gt hmax_pos
    let lam : ℝ := u / u_max
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hpos) (le_of_lt hmax_pos)
    have hlam1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one hmax_pos).mpr hule
      linarith
    have hconv := chartPtR_convex' h0 h1 hlam1 hlam0 (by ring)
    convert hconv using 1
    congr 1
    ext j
    fin_cases j <;> simp
    · ring
    · dsimp only [lam]; field_simp [hne]
    · ring
    · ring

/-- 2-endpoint segment interpolation in 4D incident slack coordinates `(s, u, r, v)`,
    fixing `(s, u, r)` and varying `v ∈ [0, v_max]`. -/
lemma fourpoly_seg_v {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {s u r v_max v : ℝ}
    (h0 : chartPtR L σ ![s, u, r, 0] ∈ L.toSet)
    (h1 : chartPtR L σ ![s, u, r, v_max] ∈ L.toSet)
    (hv0 : 0 ≤ v) (hvle : v ≤ v_max) :
    chartPtR L σ ![s, u, r, v] ∈ L.toSet := by
  rcases hv0.eq_or_lt with rfl | hpos
  · exact h0
  · have hmax_pos : 0 < v_max := by linarith
    have hne : v_max ≠ 0 := ne_of_gt hmax_pos
    let lam : ℝ := v / v_max
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hpos) (le_of_lt hmax_pos)
    have hlam1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one hmax_pos).mpr hvle
      linarith
    have hconv := chartPtR_convex' h0 h1 hlam1 hlam0 (by ring)
    convert hconv using 1
    congr 1
    ext j
    fin_cases j <;> simp
    · ring
    · ring
    · ring
    · dsimp only [lam]; field_simp [hne]

/-- **Lemma `fourpoly` (Four-polygon rectangle interpolation, Eq. (rect)):**
    In 4D incident slack coordinates `(s, u, r, v)` with `U = A + c*s - r - v` and
    `V = B + d*r - s - u`, if at `(s, r)` all four extreme corners
    `(s, 0, r, 0)`, `(s, B+d*r-s, r, 0)`, `(s, 0, r, A+c*s-r)`, `(s, B+d*r-s, r, A+c*s-r)`
    lie in `L.toSet`, then EVERY `(s, u, r, v)` with `0 ≤ u ≤ B + d*r - s` and
    `0 ≤ v ≤ A + c*s - r` lies in `L.toSet`. -/
theorem fourpoly_rect {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {A B c d s r u v : ℝ}
    (h00 : chartPtR L σ ![s, 0, r, 0] ∈ L.toSet)
    (h10 : chartPtR L σ ![s, B + d * r - s, r, 0] ∈ L.toSet)
    (h01 : chartPtR L σ ![s, 0, r, A + c * s - r] ∈ L.toSet)
    (h11 : chartPtR L σ ![s, B + d * r - s, r, A + c * s - r] ∈ L.toSet)
    (hu0 : 0 ≤ u) (hule : u ≤ B + d * r - s)
    (hv0 : 0 ≤ v) (hvle : v ≤ A + c * s - r) :
    chartPtR L σ ![s, u, r, v] ∈ L.toSet := by
  have hbot : chartPtR L σ ![s, u, r, 0] ∈ L.toSet :=
    fourpoly_seg_u L σ h00 h10 hu0 hule
  have htop : chartPtR L σ ![s, u, r, A + c * s - r] ∈ L.toSet :=
    fourpoly_seg_u L σ h01 h11 hu0 hule
  exact fourpoly_seg_v L σ hbot htop hv0 hvle

/-- Integer lattice-point version of `fourpoly_rect`. -/
theorem fourpoly_rect_int {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {A B c d s r u v : ℤ}
    (h00 : InP L (chartPt L σ ![s, 0, r, 0]))
    (h10 : InP L (chartPt L σ ![s, B + d * r - s, r, 0]))
    (h01 : InP L (chartPt L σ ![s, 0, r, A + c * s - r]))
    (h11 : InP L (chartPt L σ ![s, B + d * r - s, r, A + c * s - r]))
    (hu0 : 0 ≤ u) (hule : u ≤ B + d * r - s)
    (hv0 : 0 ≤ v) (hvle : v ≤ A + c * s - r) :
    InP L (chartPt L σ ![s, u, r, v]) := by
  rw [inP_iff, toReal_chartPt']
  have hc00 : chartPtR L σ ![(s : ℝ), 0, (r : ℝ), 0] ∈ L.toSet := by
    have h := inP_iff.mp h00; rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext j; fin_cases j <;> simp
  have hc10 : chartPtR L σ ![(s : ℝ), (B : ℝ) + (d : ℝ) * (r : ℝ) - (s : ℝ), (r : ℝ), 0] ∈ L.toSet := by
    have h := inP_iff.mp h10; rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext j; fin_cases j <;> simp
  have hc01 : chartPtR L σ ![(s : ℝ), 0, (r : ℝ), (A : ℝ) + (c : ℝ) * (s : ℝ) - (r : ℝ)] ∈ L.toSet := by
    have h := inP_iff.mp h01; rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext j; fin_cases j <;> simp
  have hc11 : chartPtR L σ ![(s : ℝ), (B : ℝ) + (d : ℝ) * (r : ℝ) - (s : ℝ),
      (r : ℝ), (A : ℝ) + (c : ℝ) * (s : ℝ) - (r : ℝ)] ∈ L.toSet := by
    have h := inP_iff.mp h11; rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext j; fin_cases j <;> simp
  have hmem := fourpoly_rect L σ
    (A := (A : ℝ)) (B := (B : ℝ)) (c := (c : ℝ)) (d := (d : ℝ))
    (s := (s : ℝ)) (r := (r : ℝ)) (u := (u : ℝ)) (v := (v : ℝ))
    hc00 hc10 hc01 hc11
    (by exact_mod_cast hu0) (by exact_mod_cast hule)
    (by exact_mod_cast hv0) (by exact_mod_cast hvle)
  convert hmem using 1
  congr 1; ext j; fin_cases j <;> simp

private lemma identify_twoface_opp {F : SmoothFanD 4} (L : SmoothPolytopeD F) (τ : F.ConeIdx)
    {k k_other : Fin 4} (hne : k ≠ k_other) (r_far : F.RayIdx) (len slope : ℤ)
    (hlen_pos : 1 ≤ len)
    (hformula : ∀ p : Fin 4 → ℤ,
      (∀ l : Fin 4, l ≠ k → l ≠ k_other → D L (F.coneRays τ l) p = 0) →
      D L r_far p = len + slope * D L (F.coneRays τ k_other) p - D L (F.coneRays τ k) p)
    (hend : InP L (chartPt L τ (fun l => if l = k then len else 0))) :
    L.edgeLength τ k = len ∧ oppRay' F τ k = r_far ∧
      -E F (oppRay' F τ k) (F.edgeStep τ k_other) = slope := by
  have hlen_ge : len ≤ L.edgeLength τ k := by
    have hnn : 0 ≤ D L (oppRay' F τ k) (chartPt L τ (fun l => if l = k then len else 0)) :=
      hend (oppRay' F τ k)
    have heq : chartPt L τ (fun l => if l = k then len else 0) = L.vertex τ + len • F.edgeStep τ k := by
      simp [chartPt]
    rw [heq, D_add, E_smul, D_oppRay'_eq_edgeLength, E_oppRay'_edgeStep, mul_one] at hnn
    omega
  have hadj_other : ∀ l : Fin 4, l ≠ k → D L (F.coneRays τ l) (L.vertex (F.adj τ k)) = 0 := by
    intro l hlk
    obtain ⟨m, hm⟩ := F.adj_shares τ k l hlk
    rw [← hm, D_tight]
  have hadj_k : D L (F.coneRays τ k) (L.vertex (F.adj τ k)) = L.edgeLength τ k := by
    rw [L.vertex_adj_eq τ k, D_add, D_tight, E_smul]
    have h1 := F.intPairing_coneRay_edgeStep τ k k
    simp only [ite_true] at h1
    change 0 - L.edgeLength τ k * intPairing (F.ray (F.coneRays τ k)) (F.edgeStep τ k) = _
    rw [h1]; ring
  have hfar_adj : D L r_far (L.vertex (F.adj τ k)) = len - L.edgeLength τ k := by
    have h := hformula (L.vertex (F.adj τ k)) (fun l hlk _ => hadj_other l hlk)
    rw [hadj_other k_other hne.symm, hadj_k] at h
    linarith
  have hfar_nn : 0 ≤ D L r_far (L.vertex (F.adj τ k)) := InP.vert L (F.adj τ k) r_far
  have hlen_eq : L.edgeLength τ k = len := by omega
  have hfar_vert : D L r_far (L.vertex τ) = len := by
    have h := hformula (L.vertex τ) (fun l _ _ => D_tight L τ l)
    rw [D_tight L τ k_other, D_tight L τ k] at h
    linarith
  have hfar_zero : D L r_far (L.vertex (F.adj τ k)) = 0 := by omega
  have hopp_eq : oppRay' F τ k = r_far :=
    (eq_oppRay'_of_tight_adj (by omega : 0 < D L r_far (L.vertex τ)) hfar_zero).symm
  have hslope_eq : -E F (oppRay' F τ k) (F.edgeStep τ k_other) = slope := by
    rw [hopp_eq]
    let p1 := L.vertex τ + F.edgeStep τ k_other
    have hp1_slacks : ∀ l : Fin 4, D L (F.coneRays τ l) p1 = if l = k_other then 1 else 0 := by
      intro l
      dsimp only [p1]
      rw [D_add, D_tight]
      change 0 - intPairing (F.ray (F.coneRays τ l)) (F.edgeStep τ k_other) = _
      rw [F.intPairing_coneRay_edgeStep τ l k_other]
      split_ifs <;> ring
    have h1 := hformula p1 (fun l _ hlko => by simp [hp1_slacks l, hlko])
    simp only [hp1_slacks, ite_true, hne, ite_false] at h1
    have h2 : D L r_far p1 = len - E F r_far (F.edgeStep τ k_other) := by
      dsimp only [p1]; rw [D_add, hfar_vert]
    linarith
  exact ⟨hlen_eq, hopp_eq, hslope_eq⟩

private lemma fourpoly_real_linear_eq {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ : F.ConeIdx) (r : F.RayIdx) (c0 : ℤ) (w : Fin 4 → ℤ)
    (hlin : ∀ p : Fin 4 → ℤ, D L r p = c0 + ∑ l : Fin 4, w l * D L (F.coneRays σ l) p)
    (x : Fin 4 → ℝ) :
    DR L r x = (c0 : ℝ) + ∑ l : Fin 4, (w l : ℝ) * DR L (F.coneRays σ l) x := by
  rw [DR_expand_at_cone' L σ r x]
  have h0 : D L r (L.vertex σ) = c0 := by
    have h := hlin (L.vertex σ)
    simp only [D_tight, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact h
  have hE : ∀ l : Fin 4, -E F r (F.edgeStep σ l) = w l := by
    intro l
    let p1 := L.vertex σ + F.edgeStep σ l
    have hp1 : ∀ m : Fin 4, D L (F.coneRays σ m) p1 = if m = l then 1 else 0 := by
      intro m; dsimp only [p1]; rw [D_add, D_tight]
      change 0 - intPairing (F.ray (F.coneRays σ m)) (F.edgeStep σ l) = _
      rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> ring
    have h1 := hlin p1
    have h2 : D L r p1 = c0 - E F r (F.edgeStep σ l) := by dsimp only [p1]; rw [D_add, h0]
    have hsum : ∑ m : Fin 4, w m * D L (F.coneRays σ m) p1 = w l := by
      have hterm : ∀ m : Fin 4, w m * D L (F.coneRays σ m) p1 = if m = l then w l else 0 := by
        intro m; rw [hp1 m]; split_ifs with hm
        · subst m; ring
        · ring
      rw [Finset.sum_congr rfl fun m _ => hterm m]
      simp
    rw [hsum] at h1
    linarith
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hEr : (-(E F r (F.edgeStep σ l)) : ℝ) = (w l : ℝ) := by exact_mod_cast hE l
  rw [hEr]

private lemma fourpoly_chart_eq_of_slacks {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (τ : F.ConeIdx) (coords p : Fin 4 → ℤ)
    (h : ∀ l : Fin 4, D L (F.coneRays τ l) p = coords l) :
    chartPt L τ coords = p := by
  have hc' := chartPt_coords L τ p
  have hfun : (fun l => D L (F.coneRays τ l) p) = coords := funext h
  rwa [hfun] at hc'

private lemma D_chartPt_four {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {r0 r1 r2 r3 : F.RayIdx} (hσ : F.coneRays σ = ![r0, r1, r2, r3]) (a0 a1 a2 a3 : ℤ) :
    D L r0 (chartPt L σ ![a0, a1, a2, a3]) = a0 ∧
    D L r1 (chartPt L σ ![a0, a1, a2, a3]) = a1 ∧
    D L r2 (chartPt L σ ![a0, a1, a2, a3]) = a2 ∧
    D L r3 (chartPt L σ ![a0, a1, a2, a3]) = a3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hσ] using D_chartPt_coneRay L σ ![a0, a1, a2, a3] 0
  · simpa [hσ] using D_chartPt_coneRay L σ ![a0, a1, a2, a3] 1
  · simpa [hσ] using D_chartPt_coneRay L σ ![a0, a1, a2, a3] 2
  · simpa [hσ] using D_chartPt_coneRay L σ ![a0, a1, a2, a3] 3

private lemma DR_twoFacePtR_four {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {r0 r1 r2 r3 : F.RayIdx} (hσ : F.coneRays σ = ![r0, r1, r2, r3]) (s r : ℝ) :
    DR L r0 (twoFacePtR L σ 0 2 s r) = s ∧
    DR L r1 (twoFacePtR L σ 0 2 s r) = 0 ∧
    DR L r2 (twoFacePtR L σ 0 2 s r) = r ∧
    DR L r3 (twoFacePtR L σ 0 2 s r) = 0 := by
  unfold twoFacePtR
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hσ] using DR_chartPtR_coneRay' L σ (fun l => if l = (0 : Fin 4) then s else if l = 2 then r else 0) 0
  · simpa [hσ] using DR_chartPtR_coneRay' L σ (fun l => if l = (0 : Fin 4) then s else if l = 2 then r else 0) 1
  · simpa [hσ] using DR_chartPtR_coneRay' L σ (fun l => if l = (0 : Fin 4) then s else if l = 2 then r else 0) 2
  · simpa [hσ] using DR_chartPtR_coneRay' L σ (fun l => if l = (0 : Fin 4) then s else if l = 2 then r else 0) 3

private lemma fourpoly_cone_eq_chartPt {F : SmoothFanD 4} (L : SmoothPolytopeD F) (τ : F.ConeIdx)
    {r0 r1 r2 r3 : F.RayIdx} (hτ : F.coneRays τ = ![r0, r1, r2, r3])
    (a0 a1 a2 a3 : ℤ) (p : Fin 4 → ℤ)
    (h0 : D L r0 p = a0) (h1 : D L r1 p = a1) (h2 : D L r2 p = a2) (h3 : D L r3 p = a3) :
    chartPt L τ ![a0, a1, a2, a3] = p := by
  apply fourpoly_chart_eq_of_slacks L τ ![a0, a1, a2, a3] p
  intro l
  fin_cases l
  · simpa [hτ] using h0
  · simpa [hτ] using h1
  · simpa [hτ] using h2
  · simpa [hτ] using h3

private lemma fourpoly_cone_eq_chartPtR {F : SmoothFanD 4} (L : SmoothPolytopeD F) (τ : F.ConeIdx)
    {r0 r1 r2 r3 : F.RayIdx} (hτ : F.coneRays τ = ![r0, r1, r2, r3])
    (a0 a1 a2 a3 : ℝ) (x : Fin 4 → ℝ)
    (h0 : DR L r0 x = a0) (h1 : DR L r1 x = a1) (h2 : DR L r2 x = a2) (h3 : DR L r3 x = a3) :
    x = chartPtR L τ ![a0, a1, a2, a3] := by
  rw [← chartPtR_coords' L τ x]
  congr 1; ext l
  fin_cases l
  · simpa [hτ] using h0
  · simpa [hτ] using h1
  · simpa [hτ] using h2
  · simpa [hτ] using h3

private lemma fourpoly_if_zero_eq (x : ℤ) :
    (fun l : Fin 4 => if l = (0 : Fin 4) then x else 0) = ![x, 0, 0, 0] := by
  ext l; fin_cases l <;> rfl

private lemma fourpoly_if_two_eq (x : ℤ) :
    (fun l : Fin 4 => if l = (2 : Fin 4) then x else 0) = ![0, 0, x, 0] := by
  ext l; fin_cases l <;> rfl

/-- **Full smooth-cone Lemma `fourpoly` (combining `smooth_twoface_polysq` and `fourpoly_rect`):**
    In the setting of Eq. `(double)` (`U = A + c*s - r - v`, `V = B + d*r - s - u`,
    `A, B, c, d ≥ 1`), given the four base cones `σ00, σ10, σ01, σ11` over `(s, r) = (0, 0)`
    cutting out the four 2-faces (`u=0/V=0`, `v=0/U=0`) and the four strip-end points
    `(B,0,0,0), (0,0,A,0), (B,0,0,A+c*B), (0,B+d*A,A,0)` in `L`, all four 2-faces satisfy
    Lemma `polysq`, so:
    1. for every `(s, r) ∈ [1, 2]^2` and `0 ≤ u ≤ B + d*r - s`, `0 ≤ v ≤ A + c*s - r`,
       `chartPtR L σ00 ![s, u, r, v] ∈ L.toSet`,
    2. when `2 ≤ c`, for `(s, r) = (2, 3)` and `0 ≤ u ≤ B + 3*d - 2`, `0 ≤ v ≤ A + 2*c - 3`,
       `chartPtR L σ00 ![2, u, 3, v] ∈ L.toSet`. -/
theorem fourpoly_rect_of_four_cones {F : SmoothFanD 4} (L : SmoothPolytopeD F)
    (σ00 σ10 σ01 σ11 : F.ConeIdx)
    (sRay uRay rRay vRay U_ray V_ray : F.RayIdx)
    {A B c d : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hσ00 : F.coneRays σ00 = ![sRay, uRay, rRay, vRay])
    (hσ10 : F.coneRays σ10 = ![sRay, V_ray, rRay, vRay])
    (hσ01 : F.coneRays σ01 = ![sRay, uRay, rRay, U_ray])
    (hσ11 : F.coneRays σ11 = ![sRay, V_ray, rRay, U_ray])
    (hU : ∀ p : Fin 4 → ℤ, D L U_ray p = A + c * D L sRay p - D L rRay p - D L vRay p)
    (hV : ∀ p : Fin 4 → ℤ, D L V_ray p = B + d * D L rRay p - D L sRay p - D L uRay p)
    (hB000 : InP L (chartPt L σ00 ![B, 0, 0, 0]))
    (h00A0 : InP L (chartPt L σ00 ![0, 0, A, 0]))
    (hB00A : InP L (chartPt L σ00 ![B, 0, 0, A + c * B]))
    (h0BA0 : InP L (chartPt L σ00 ![0, B + d * A, A, 0])) :
    (∀ s r u v : ℝ, 1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 →
      0 ≤ u → u ≤ (B : ℝ) + (d : ℝ) * r - s →
      0 ≤ v → v ≤ (A : ℝ) + (c : ℝ) * s - r →
      chartPtR L σ00 ![s, u, r, v] ∈ L.toSet) ∧
    (2 ≤ c → ∀ u v : ℝ,
      0 ≤ u → u ≤ (B : ℝ) + 3 * (d : ℝ) - 2 →
      0 ≤ v → v ≤ (A : ℝ) + 2 * (c : ℝ) - 3 →
      chartPtR L σ00 ![2, u, 3, v] ∈ L.toSet) := by
  have hU_R : ∀ x : Fin 4 → ℝ,
      DR L U_ray x = (A : ℝ) + (c : ℝ) * DR L sRay x - DR L rRay x - DR L vRay x := by
    intro x
    have h := fourpoly_real_linear_eq L σ00 U_ray A ![c, 0, -1, -1] (fun p => by
      rw [Fin.sum_univ_four, hσ00]; simp [hU]; ring) x
    rw [Fin.sum_univ_four, hσ00] at h
    simp at h; linarith
  have hV_R : ∀ x : Fin 4 → ℝ,
      DR L V_ray x = (B : ℝ) + (d : ℝ) * DR L rRay x - DR L sRay x - DR L uRay x := by
    intro x
    have h := fourpoly_real_linear_eq L σ00 V_ray B ![-1, -1, d, 0] (fun p => by
      rw [Fin.sum_univ_four, hσ00]; simp [hV]; ring) x
    rw [Fin.sum_univ_four, hσ00] at h
    simp at h; linarith
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h00_s := identify_twoface_opp L σ00 h02 V_ray B d hB
    (fun p hp => by
      have h1 : D L uRay p = 0 := by simpa [hσ00] using hp 1 (by decide) (by decide)
      have h0 : F.coneRays σ00 0 = sRay := by rw [hσ00]; rfl
      have h2 : F.coneRays σ00 2 = rRay := by rw [hσ00]; rfl
      rw [h0, h2]; linarith [hV p])
    (by rw [fourpoly_if_zero_eq]; exact hB000)
  have h00_r := identify_twoface_opp L σ00 h02.symm U_ray A c hA
    (fun p hp => by
      have h3 : D L vRay p = 0 := by simpa [hσ00] using hp 3 (by decide) (by decide)
      have h0 : F.coneRays σ00 0 = sRay := by rw [hσ00]; rfl
      have h2 : F.coneRays σ00 2 = rRay := by rw [hσ00]; rfl
      rw [h0, h2]; linarith [hU p])
    (by rw [fourpoly_if_two_eq]; exact h00A0)
  have h10_s := identify_twoface_opp L σ10 h02 uRay B d hB
    (fun p hp => by
      have h1 : D L V_ray p = 0 := by simpa [hσ10] using hp 1 (by decide) (by decide)
      have h0 : F.coneRays σ10 0 = sRay := by rw [hσ10]; rfl
      have h2 : F.coneRays σ10 2 = rRay := by rw [hσ10]; rfl
      rw [h0, h2]; linarith [hV p])
    (by
      rw [fourpoly_if_zero_eq]
      obtain ⟨hs, hu, hr, hv⟩ := D_chartPt_four L σ00 hσ00 B 0 0 0
      rw [fourpoly_cone_eq_chartPt L σ10 hσ10 B 0 0 0 (chartPt L σ00 ![B, 0, 0, 0])
        hs (by rw [hV, hs, hu, hr]; ring) hr hv]
      exact hB000)
  have h10_r := identify_twoface_opp L σ10 h02.symm U_ray A c hA
    (fun p hp => by
      have h3 : D L vRay p = 0 := by simpa [hσ10] using hp 3 (by decide) (by decide)
      have h0 : F.coneRays σ10 0 = sRay := by rw [hσ10]; rfl
      have h2 : F.coneRays σ10 2 = rRay := by rw [hσ10]; rfl
      rw [h0, h2]; linarith [hU p])
    (by
      rw [fourpoly_if_two_eq]
      obtain ⟨hs, hu, hr, hv⟩ := D_chartPt_four L σ00 hσ00 0 (B + d * A) A 0
      rw [fourpoly_cone_eq_chartPt L σ10 hσ10 0 0 A 0 (chartPt L σ00 ![0, B + d * A, A, 0])
        hs (by rw [hV, hs, hu, hr]; ring) hr hv]
      exact h0BA0)
  have h01_s := identify_twoface_opp L σ01 h02 V_ray B d hB
    (fun p hp => by
      have h1 : D L uRay p = 0 := by simpa [hσ01] using hp 1 (by decide) (by decide)
      have h0 : F.coneRays σ01 0 = sRay := by rw [hσ01]; rfl
      have h2 : F.coneRays σ01 2 = rRay := by rw [hσ01]; rfl
      rw [h0, h2]; linarith [hV p])
    (by
      rw [fourpoly_if_zero_eq]
      obtain ⟨hs, hu, hr, hv⟩ := D_chartPt_four L σ00 hσ00 B 0 0 (A + c * B)
      rw [fourpoly_cone_eq_chartPt L σ01 hσ01 B 0 0 0 (chartPt L σ00 ![B, 0, 0, A + c * B])
        hs hu hr (by rw [hU, hs, hr, hv]; ring)]
      exact hB00A)
  have h01_r := identify_twoface_opp L σ01 h02.symm vRay A c hA
    (fun p hp => by
      have h3 : D L U_ray p = 0 := by simpa [hσ01] using hp 3 (by decide) (by decide)
      have h0 : F.coneRays σ01 0 = sRay := by rw [hσ01]; rfl
      have h2 : F.coneRays σ01 2 = rRay := by rw [hσ01]; rfl
      rw [h0, h2]; linarith [hU p])
    (by
      rw [fourpoly_if_two_eq]
      obtain ⟨hs, hu, hr, hv⟩ := D_chartPt_four L σ00 hσ00 0 0 A 0
      rw [fourpoly_cone_eq_chartPt L σ01 hσ01 0 0 A 0 (chartPt L σ00 ![0, 0, A, 0])
        hs hu hr (by rw [hU, hs, hr, hv]; ring)]
      exact h00A0)
  have h11_s := identify_twoface_opp L σ11 h02 uRay B d hB
    (fun p hp => by
      have h1 : D L V_ray p = 0 := by simpa [hσ11] using hp 1 (by decide) (by decide)
      have h0 : F.coneRays σ11 0 = sRay := by rw [hσ11]; rfl
      have h2 : F.coneRays σ11 2 = rRay := by rw [hσ11]; rfl
      rw [h0, h2]; linarith [hV p])
    (by
      rw [fourpoly_if_zero_eq]
      obtain ⟨hs, hu, hr, hv⟩ := D_chartPt_four L σ00 hσ00 B 0 0 (A + c * B)
      rw [fourpoly_cone_eq_chartPt L σ11 hσ11 B 0 0 0 (chartPt L σ00 ![B, 0, 0, A + c * B])
        hs (by rw [hV, hs, hu, hr]; ring) hr (by rw [hU, hs, hr, hv]; ring)]
      exact hB00A)
  have h11_r := identify_twoface_opp L σ11 h02.symm vRay A c hA
    (fun p hp => by
      have h3 : D L U_ray p = 0 := by simpa [hσ11] using hp 3 (by decide) (by decide)
      have h0 : F.coneRays σ11 0 = sRay := by rw [hσ11]; rfl
      have h2 : F.coneRays σ11 2 = rRay := by rw [hσ11]; rfl
      rw [h0, h2]; linarith [hU p])
    (by
      rw [fourpoly_if_two_eq]
      obtain ⟨hs, hu, hr, hv⟩ := D_chartPt_four L σ00 hσ00 0 (B + d * A) A 0
      rw [fourpoly_cone_eq_chartPt L σ11 hσ11 0 0 A 0 (chartPt L σ00 ![0, B + d * A, A, 0])
        hs (by rw [hV, hs, hu, hr]; ring) hr (by rw [hU, hs, hr, hv]; ring)]
      exact h0BA0)
  have hp00 := smooth_twoface_polysq L σ00 h02 (by rw [h00_s.2.2]; exact hd) (by rw [h00_r.2.2]; exact hc)
  have hp10 := smooth_twoface_polysq L σ10 h02 (by rw [h10_s.2.2]; exact hd) (by rw [h10_r.2.2]; exact hc)
  have hp01 := smooth_twoface_polysq L σ01 h02 (by rw [h01_s.2.2]; exact hd) (by rw [h01_r.2.2]; exact hc)
  have hp11 := smooth_twoface_polysq L σ11 h02 (by rw [h11_s.2.2]; exact hd) (by rw [h11_r.2.2]; exact hc)
  have hmap00 : ∀ s r : ℝ, twoFacePtR L σ00 0 2 s r = chartPtR L σ00 ![s, 0, r, 0] := fun s r => by
    unfold twoFacePtR; congr 1; ext j; fin_cases j <;> rfl
  have hmap10 : ∀ s r : ℝ, twoFacePtR L σ10 0 2 s r
      = chartPtR L σ00 ![s, (B : ℝ) + (d : ℝ) * r - s, r, 0] := fun s r => by
    obtain ⟨hs, hV0, hr, hv⟩ := DR_twoFacePtR_four L σ10 hσ10 s r
    have hu : DR L uRay (twoFacePtR L σ10 0 2 s r) = (B : ℝ) + (d : ℝ) * r - s := by
      have h := hV_R (twoFacePtR L σ10 0 2 s r)
      rw [hV0, hr, hs] at h; linarith
    exact fourpoly_cone_eq_chartPtR L σ00 hσ00 s _ r 0 _ hs hu hr hv
  have hmap01 : ∀ s r : ℝ, twoFacePtR L σ01 0 2 s r
      = chartPtR L σ00 ![s, 0, r, (A : ℝ) + (c : ℝ) * s - r] := fun s r => by
    obtain ⟨hs, hu, hr, hU0⟩ := DR_twoFacePtR_four L σ01 hσ01 s r
    have hv : DR L vRay (twoFacePtR L σ01 0 2 s r) = (A : ℝ) + (c : ℝ) * s - r := by
      have h := hU_R (twoFacePtR L σ01 0 2 s r)
      rw [hU0, hs, hr] at h; linarith
    exact fourpoly_cone_eq_chartPtR L σ00 hσ00 s 0 r _ _ hs hu hr hv
  have hmap11 : ∀ s r : ℝ, twoFacePtR L σ11 0 2 s r
      = chartPtR L σ00 ![s, (B : ℝ) + (d : ℝ) * r - s, r, (A : ℝ) + (c : ℝ) * s - r] := fun s r => by
    obtain ⟨hs, hV0, hr, hU0⟩ := DR_twoFacePtR_four L σ11 hσ11 s r
    have hu : DR L uRay (twoFacePtR L σ11 0 2 s r) = (B : ℝ) + (d : ℝ) * r - s := by
      have h := hV_R (twoFacePtR L σ11 0 2 s r)
      rw [hV0, hr, hs] at h; linarith
    have hv : DR L vRay (twoFacePtR L σ11 0 2 s r) = (A : ℝ) + (c : ℝ) * s - r := by
      have h := hU_R (twoFacePtR L σ11 0 2 s r)
      rw [hU0, hs, hr] at h; linarith
    exact fourpoly_cone_eq_chartPtR L σ00 hσ00 s _ r _ _ hs hu hr hv
  constructor
  · intro s r u v hs1 hs2 hr1 hr2 hu0 hule hv0 hvle
    exact fourpoly_rect L σ00
      (by rw [← hmap00]; exact hp00.2.2.2.2.1 s r hs1 hs2 hr1 hr2)
      (by rw [← hmap10]; exact hp10.2.2.2.2.1 s r hs1 hs2 hr1 hr2)
      (by rw [← hmap01]; exact hp01.2.2.2.2.1 s r hs1 hs2 hr1 hr2)
      (by rw [← hmap11]; exact hp11.2.2.2.2.1 s r hs1 hs2 hr1 hr2)
      hu0 hule hv0 hvle
  · intro hc2 u v hu0 hule hv0 hvle
    have h23_00 : chartPtR L σ00 ![2, 0, 3, 0] ∈ L.toSet := by
      rw [← hmap00]; exact (hp00.2.2.2.2.2.2 (by rw [h00_r.2.2]; exact hc2)).1
    have h23_10 : chartPtR L σ00 ![2, (B : ℝ) + (d : ℝ) * 3 - 2, 3, 0] ∈ L.toSet := by
      rw [← hmap10]; exact (hp10.2.2.2.2.2.2 (by rw [h10_r.2.2]; exact hc2)).1
    have h23_01 : chartPtR L σ00 ![2, 0, 3, (A : ℝ) + (c : ℝ) * 2 - 3] ∈ L.toSet := by
      rw [← hmap01]; exact (hp01.2.2.2.2.2.2 (by rw [h01_r.2.2]; exact hc2)).1
    have h23_11 : chartPtR L σ00 ![2, (B : ℝ) + (d : ℝ) * 3 - 2, 3, (A : ℝ) + (c : ℝ) * 2 - 3] ∈ L.toSet := by
      rw [← hmap11]; exact (hp11.2.2.2.2.2.2 (by rw [h11_r.2.2]; exact hc2)).1
    exact fourpoly_rect L σ00 h23_00 h23_10 h23_01 h23_11 hu0 (by linarith) hv0 (by linarith)

end FourPoly

/-! ### 3. Lemma `incline` & Lemma `strip` (First Strip & `H_t ≥ 3`, Sections 4.1 & 8) -/

section FirstStrip

/-- Normalization remark in Lemma `incline`: using `y₀ + y₁ + y₂ = a_L + c * t`,
    subtracting `d j₀` from every `d j` shifts `B_L ↦ B_L + d j₀ * a_L` and `p ↦ p + d j₀ * c`
    while normalizing `d j₀` to `0`. -/
lemma incline_normalize_d {a_L c B_L p t : ℤ} {d y : Fin 3 → ℤ} (j₀ : Fin 3)
    (hsum : ∑ j : Fin 3, y j = a_L + c * t) :
    B_L + p * t + ∑ j : Fin 3, d j * y j
      = (B_L + d j₀ * a_L) + (p + d j₀ * c) * t + ∑ j : Fin 3, (d j - d j₀) * y j := by
  have h1 : ∑ j : Fin 3, (d j - d j₀) * y j
      = (∑ j : Fin 3, d j * y j) - d j₀ * (∑ j : Fin 3, y j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hsum]
  ring

/-- Nonnegativity of the affine capacity `B_L + p * t + ∑ d_j y_j` from nonnegativity at
    the three pure vertices `y = (a_L + c * t) e_j` (pure integer arithmetic). -/
lemma first_strip_cap_nonneg {a_L c B_L p t : ℤ} {d y : Fin 3 → ℤ}
    (ha : 1 ≤ a_L) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hy0 : ∀ j : Fin 3, 0 ≤ y j) (hysum : ∑ j : Fin 3, y j = a_L + c * t)
    (hcap : ∀ j : Fin 3, 0 ≤ B_L + p * t + d j * (a_L + c * t)) :
    0 ≤ B_L + p * t + ∑ j : Fin 3, d j * y j := by
  have htot_pos : 0 < a_L + c * t := by nlinarith
  have hweighted : 0 ≤ ∑ j : Fin 3, y j * (B_L + p * t + d j * (a_L + c * t)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hy0 j) (hcap j)
  have hrewrite : ∑ j : Fin 3, y j * (B_L + p * t + d j * (a_L + c * t))
      = (a_L + c * t) * (B_L + p * t + ∑ j : Fin 3, d j * y j) := by
    have hsplit : ∑ j : Fin 3, y j * (B_L + p * t + d j * (a_L + c * t))
        = (∑ j : Fin 3, y j) * (B_L + p * t) + (a_L + c * t) * (∑ j : Fin 3, d j * y j) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hysum]; ring
  rw [hrewrite] at hweighted
  nlinarith

/-- **Geometric strip characterization (Lemma `incline`, Sec. 4.1):**
    In 4D chart coordinates `![t, y₁, y₂, x]` at base cone `σ₀`, if the six vertices at `t = 0`
    (`(0, a_L e_j, 0)` and `(0, a_L e_j, B_L + d_j a_L)`) lift along `t` to the six points at
    `t = 1` (`(1, (a_L + c) e_j, 0)` and `(1, (a_L + c) e_j, B_L + p + d_j (a_L + c))`),
    then by convexity EVERY point `(t, y₁, y₂, x)` in the entire strip `0 ≤ t ≤ 1` satisfying
    `y_j ≥ 0`, `∑ y_j = a_L + c * t`, and `0 ≤ x ≤ B_L + p * t + ∑ d_j y_j` belongs to `L.toSet`. -/
theorem first_strip_mem_of_vertices {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ₀ : F.ConeIdx)
    {a_L c B_L p : ℤ} {d : Fin 3 → ℤ} (ha : 1 ≤ a_L) (hc : 0 ≤ c)
    (hlo0 : ∀ j : Fin 3, chartPtR L σ₀
      ![0, if j = 1 then (a_L : ℝ) else 0, if j = 2 then (a_L : ℝ) else 0, 0] ∈ L.toSet)
    (hhi0 : ∀ j : Fin 3, chartPtR L σ₀
      ![0, if j = 1 then (a_L : ℝ) else 0, if j = 2 then (a_L : ℝ) else 0,
        (B_L : ℝ) + (d j : ℝ) * (a_L : ℝ)] ∈ L.toSet)
    (hlo1 : ∀ j : Fin 3, chartPtR L σ₀
      ![1, if j = 1 then ((a_L + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + c : ℤ) : ℝ) else 0, 0] ∈ L.toSet)
    (hhi1 : ∀ j : Fin 3, chartPtR L σ₀
      ![1, if j = 1 then ((a_L + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + c : ℤ) : ℝ) else 0,
        (B_L : ℝ) + (p : ℝ) + (d j : ℝ) * ((a_L + c : ℤ) : ℝ)] ∈ L.toSet)
    {t x : ℝ} {y : Fin 3 → ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hy0 : ∀ j : Fin 3, 0 ≤ y j)
    (hysum : ∑ j : Fin 3, y j = (a_L : ℝ) + (c : ℝ) * t)
    (hx0 : 0 ≤ x)
    (hxle : x ≤ (B_L : ℝ) + (p : ℝ) * t + ∑ j : Fin 3, (d j : ℝ) * y j) :
    chartPtR L σ₀ ![t, y 1, y 2, x] ∈ L.toSet := by
  have hlo_t : ∀ j : Fin 3, chartPtR L σ₀
      ![t, if j = 1 then (a_L : ℝ) + (c : ℝ) * t else 0,
        if j = 2 then (a_L : ℝ) + (c : ℝ) * t else 0, 0] ∈ L.toSet := fun j => by
    have hconv := chartPtR_convex' (hlo0 j) (hlo1 j) (sub_nonneg.mpr ht1) ht0 (by ring)
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp
    · split_ifs <;> ring
    · split_ifs <;> ring
  have hhi_t : ∀ j : Fin 3, chartPtR L σ₀
      ![t, if j = 1 then (a_L : ℝ) + (c : ℝ) * t else 0,
        if j = 2 then (a_L : ℝ) + (c : ℝ) * t else 0,
        (B_L : ℝ) + (p : ℝ) * t + (d j : ℝ) * ((a_L : ℝ) + (c : ℝ) * t)] ∈ L.toSet := fun j => by
    have hconv := chartPtR_convex' (hhi0 j) (hhi1 j) (sub_nonneg.mpr ht1) ht0 (by ring)
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp
    · split_ifs <;> ring
    · split_ifs <;> ring
    · ring
  set M : ℝ := (a_L : ℝ) + (c : ℝ) * t
  have hM_pos : 0 < M := by
    have ha_r : (1 : ℝ) ≤ (a_L : ℝ) := by exact_mod_cast ha
    have hc_r : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    dsimp only [M]; nlinarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  let w : Fin 3 → ℝ := fun j => y j / M
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w j :=
    fun j _ => div_nonneg (hy0 j) (le_of_lt hM_pos)
  have hw1 : ∑ j : Fin 3, w j = 1 := by
    dsimp only [w]; rw [← Finset.sum_div, hysum, div_self hM_ne]
  have hbot : chartPtR L σ₀ ![t, y 1, y 2, 0] ∈ L.toSet := by
    have hconv := chartPtR_sum_convex' Finset.univ w _ hw0 hw1 (fun j _ => hlo_t j)
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp
    · rw [← Finset.sum_mul, hw1, one_mul]
    · dsimp only [w]; rw [div_mul_cancel₀ _ hM_ne]
    · dsimp only [w]; rw [div_mul_cancel₀ _ hM_ne]
  set cap : ℝ := (B_L : ℝ) + (p : ℝ) * t + ∑ j : Fin 3, (d j : ℝ) * y j
  have htop : chartPtR L σ₀ ![t, y 1, y 2, cap] ∈ L.toSet := by
    have hconv := chartPtR_sum_convex' Finset.univ w _ hw0 hw1 (fun j _ => hhi_t j)
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp
    · rw [← Finset.sum_mul, hw1, one_mul]
    · dsimp only [w]; rw [div_mul_cancel₀ _ hM_ne]
    · dsimp only [w]; rw [div_mul_cancel₀ _ hM_ne]
    · dsimp only [cap]
      have hterm : ∀ j : Fin 3,
          w j * ((B_L : ℝ) + (p : ℝ) * t + (d j : ℝ) * M)
            = w j * ((B_L : ℝ) + (p : ℝ) * t) + (d j : ℝ) * y j := by
        intro j; dsimp only [w]
        have hm : y j / M * ((d j : ℝ) * M) = (d j : ℝ) * y j := by field_simp [hM_ne]
        linarith [mul_add (y j / M) ((B_L : ℝ) + (p : ℝ) * t) ((d j : ℝ) * M)]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.sum_mul,
        hw1, one_mul]
  exact fourpoly_seg_v L σ₀ hbot htop hx0 hxle

/-- Integer specialization of `first_strip_mem_of_vertices`. -/
lemma first_strip_inP_of_vertices {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ₀ : F.ConeIdx)
    {a_L c B_L p : ℤ} {d : Fin 3 → ℤ} (ha : 1 ≤ a_L) (hc : 0 ≤ c)
    (hlo0 : ∀ j : Fin 3, chartPtR L σ₀
      ![0, if j = 1 then (a_L : ℝ) else 0, if j = 2 then (a_L : ℝ) else 0, 0] ∈ L.toSet)
    (hhi0 : ∀ j : Fin 3, chartPtR L σ₀
      ![0, if j = 1 then (a_L : ℝ) else 0, if j = 2 then (a_L : ℝ) else 0,
        (B_L : ℝ) + (d j : ℝ) * (a_L : ℝ)] ∈ L.toSet)
    (hlo1 : ∀ j : Fin 3, chartPtR L σ₀
      ![1, if j = 1 then ((a_L + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + c : ℤ) : ℝ) else 0, 0] ∈ L.toSet)
    (hhi1 : ∀ j : Fin 3, chartPtR L σ₀
      ![1, if j = 1 then ((a_L + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + c : ℤ) : ℝ) else 0,
        (B_L : ℝ) + (p : ℝ) + (d j : ℝ) * ((a_L + c : ℤ) : ℝ)] ∈ L.toSet)
    {t x : ℤ} {y : Fin 3 → ℤ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hy0 : ∀ j : Fin 3, 0 ≤ y j)
    (hysum : ∑ j : Fin 3, y j = a_L + c * t)
    (hx0 : 0 ≤ x)
    (hxle : x ≤ B_L + p * t + ∑ j : Fin 3, d j * y j) :
    InP L (chartPt L σ₀ ![t, y 1, y 2, x]) := by
  rw [inP_iff, toReal_chartPt']
  have hmem := first_strip_mem_of_vertices L σ₀ ha hc hlo0 hhi0 hlo1 hhi1
    (t := (t : ℝ)) (x := (x : ℝ)) (y := fun j => (y j : ℝ))
    (by exact_mod_cast ht0) (by exact_mod_cast ht1)
    (fun j => by exact_mod_cast hy0 j)
    (by exact_mod_cast hysum)
    (by exact_mod_cast hx0)
    (by exact_mod_cast hxle)
  convert hmem using 1
  congr 1; ext k; fin_cases k <;> simp

/-- **Automatic lifting of the 6 base vertices at `t = 0` via `L.first_step_mem`:**
    Given the 3 lower cones and 3 upper cones on `{t = 0}` (with `WRay` giving the affine upper
    bound `B_L + p*t + ∑ d_j y_j - x`), `L.first_step_mem` lifts all 6 vertices to `t = 1`,
    automatically certifies nonnegative capacities at `t ∈ {0, 1}`, and gives the full strip
    `0 ≤ t ≤ 1`. -/
theorem first_strip_from_base_cones {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ₀ : F.ConeIdx)
    (yRay : Fin 3 → F.RayIdx) (WRay : F.RayIdx)
    {a_L c B_L p : ℤ} {d : Fin 3 → ℤ} (ha : 1 ≤ a_L) (hc : 0 ≤ c)
    (hσ₀_1 : F.coneRays σ₀ 1 = yRay 1) (hσ₀_2 : F.coneRays σ₀ 2 = yRay 2)
    (hmass : ∀ q : Fin 4 → ℤ, ∑ j : Fin 3, D L (yRay j) q = a_L + c * D L (F.coneRays σ₀ 0) q)
    (hW : ∀ q : Fin 4 → ℤ,
      D L WRay q = B_L + p * D L (F.coneRays σ₀ 0) q + ∑ j : Fin 3, d j * D L (yRay j) q
        - D L (F.coneRays σ₀ 3) q)
    (loCone hiCone : Fin 3 → F.ConeIdx) (loT hiT : Fin 3 → Fin 4)
    (hloT : ∀ j : Fin 3, F.coneRays (loCone j) (loT j) = F.coneRays σ₀ 0)
    (hhiT : ∀ j : Fin 3, F.coneRays (hiCone j) (hiT j) = F.coneRays σ₀ 0)
    (hloX : ∀ j : Fin 3, ∃ m, F.coneRays (loCone j) m = F.coneRays σ₀ 3)
    (hhiW : ∀ j : Fin 3, ∃ m, F.coneRays (hiCone j) m = WRay)
    (hloY : ∀ j i : Fin 3, i ≠ j → ∃ m, F.coneRays (loCone j) m = yRay i)
    (hhiY : ∀ j i : Fin 3, i ≠ j → ∃ m, F.coneRays (hiCone j) m = yRay i) :
    (∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ j : Fin 3, 0 ≤ B_L + p * t + d j * (a_L + c * t)) ∧
    (∀ (t x : ℝ) (y : Fin 3 → ℝ), 0 ≤ t → t ≤ 1 →
      (∀ j : Fin 3, 0 ≤ y j) → (∑ j : Fin 3, y j = (a_L : ℝ) + (c : ℝ) * t) →
      0 ≤ x → x ≤ (B_L : ℝ) + (p : ℝ) * t + ∑ j : Fin 3, (d j : ℝ) * y j →
      chartPtR L σ₀ ![t, y 1, y 2, x] ∈ L.toSet) := by
  have hy_ne_t : ∀ i : Fin 3, yRay i ≠ F.coneRays σ₀ 0 := by
    intro i heq
    fin_cases i
    · dsimp at heq
      have hm := hmass (L.vertex σ₀)
      rw [Fin.sum_univ_three] at hm
      have h0 : D L (yRay 0) (L.vertex σ₀) = 0 := by rw [heq, D_tight]
      have h1 : D L (yRay 1) (L.vertex σ₀) = 0 := by rw [← hσ₀_1, D_tight]
      have h2 : D L (yRay 2) (L.vertex σ₀) = 0 := by rw [← hσ₀_2, D_tight]
      rw [h0, h1, h2, D_tight] at hm
      omega
    · dsimp at heq
      exact (by decide : (1 : Fin 4) ≠ 0) (F.coneRays_injective σ₀ (hσ₀_1.trans heq))
    · dsimp at heq
      exact (by decide : (2 : Fin 4) ≠ 0) (F.coneRays_injective σ₀ (hσ₀_2.trans heq))
  have hx_ne_t : F.coneRays σ₀ 3 ≠ F.coneRays σ₀ 0 := fun h =>
    (by decide : (3 : Fin 4) ≠ 0) (F.coneRays_injective σ₀ h)
  have hW_ne_t : WRay ≠ F.coneRays σ₀ 0 := by
    intro heq
    let q1 := L.vertex σ₀ + F.edgeStep σ₀ 3
    have hq1 : ∀ l : Fin 4, D L (F.coneRays σ₀ l) q1 = if l = 3 then 1 else 0 := by
      intro l; dsimp only [q1]; rw [D_add, D_tight]
      change 0 - intPairing (F.ray (F.coneRays σ₀ l)) (F.edgeStep σ₀ 3) = _
      rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> ring
    have hm0 := hmass (L.vertex σ₀)
    have hm1 := hmass q1
    rw [Fin.sum_univ_three] at hm0 hm1
    have hy10 : D L (yRay 1) (L.vertex σ₀) = 0 := by rw [← hσ₀_1, D_tight]
    have hy20 : D L (yRay 2) (L.vertex σ₀) = 0 := by rw [← hσ₀_2, D_tight]
    have hy11 : D L (yRay 1) q1 = 0 := by rw [← hσ₀_1, hq1 1]; decide
    have hy21 : D L (yRay 2) q1 = 0 := by rw [← hσ₀_2, hq1 2]; decide
    have ht0 : D L (F.coneRays σ₀ 0) (L.vertex σ₀) = 0 := D_tight L σ₀ 0
    have ht1 : D L (F.coneRays σ₀ 0) q1 = 0 := by rw [hq1 0]; decide
    have hx0 : D L (F.coneRays σ₀ 3) (L.vertex σ₀) = 0 := D_tight L σ₀ 3
    have hx1 : D L (F.coneRays σ₀ 3) q1 = 1 := by rw [hq1 3]; decide
    have hy0_eq : D L (yRay 0) q1 = D L (yRay 0) (L.vertex σ₀) := by
      rw [hy10, hy20, ht0] at hm0
      rw [hy11, hy21, ht1] at hm1
      linarith
    have hW0 := hW (L.vertex σ₀)
    have hW1 := hW q1
    rw [Fin.sum_univ_three] at hW0 hW1
    rw [heq, ht0, hx0, hy10, hy20] at hW0
    rw [heq, ht1, hx1, hy11, hy21, hy0_eq] at hW1
    linarith
  -- Compute coordinates of `L.vertex (loCone j) + t • F.edgeStep (loCone j) (loT j)` for `t ∈ {0, 1}`.
  have hlo_pt : ∀ (j : Fin 3) (t : ℤ), (t = 0 ∨ t = 1) →
      InP L (chartPt L σ₀ ![t, if j = 1 then a_L + c * t else 0,
        if j = 2 then a_L + c * t else 0, 0]) := by
    intro j t ht
    let q := L.vertex (loCone j) + t • F.edgeStep (loCone j) (loT j)
    have hq_inP : InP L q := by
      rcases ht with rfl | rfl
      · simpa [q] using InP.vert L (loCone j)
      · simpa [q] using InP.step L (loCone j) (loT j)
    have hq_t : D L (F.coneRays σ₀ 0) q = t := by
      dsimp only [q]; rw [← hloT j, D_add, D_tight, E_smul]
      change 0 - t * intPairing (F.ray (F.coneRays (loCone j) (loT j))) (F.edgeStep (loCone j) (loT j)) = t
      rw [F.intPairing_coneRay_edgeStep]; simp
    have hq_x : D L (F.coneRays σ₀ 3) q = 0 := by
      obtain ⟨mx, hmx⟩ := hloX j
      have hne : mx ≠ loT j := fun heq => hx_ne_t (hmx.symm.trans (heq ▸ hloT j))
      dsimp only [q]; rw [← hmx, D_add, D_tight, E_smul]
      change 0 - t * intPairing (F.ray (F.coneRays (loCone j) mx)) (F.edgeStep (loCone j) (loT j)) = 0
      rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hq_yi : ∀ i : Fin 3, i ≠ j → D L (yRay i) q = 0 := by
      intro i hij
      obtain ⟨mi, hmi⟩ := hloY j i hij
      have hne : mi ≠ loT j := fun heq => hy_ne_t i (hmi.symm.trans (heq ▸ hloT j))
      dsimp only [q]; rw [← hmi, D_add, D_tight, E_smul]
      change 0 - t * intPairing (F.ray (F.coneRays (loCone j) mi)) (F.edgeStep (loCone j) (loT j)) = 0
      rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hq_yj : D L (yRay j) q = a_L + c * t := by
      have hm := hmass q
      rw [hq_t, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hm
      have hrest : ∑ i ∈ Finset.univ.erase j, D L (yRay i) q = 0 :=
        Finset.sum_eq_zero fun i hi => hq_yi i (Finset.mem_erase.mp hi).1
      linarith
    have hq_eq : chartPt L σ₀ ![t, if j = 1 then a_L + c * t else 0,
        if j = 2 then a_L + c * t else 0, 0] = q := by
      rw [← chartPt_coords L σ₀ q]
      congr 1; ext k
      fin_cases k <;> simp
      · exact hq_t.symm
      · rw [hσ₀_1]; by_cases h : j = 1
        · subst h; simpa using hq_yj.symm
        · simp [h, hq_yi 1 (Ne.symm h)]
      · rw [hσ₀_2]; by_cases h : j = 2
        · subst h; simpa using hq_yj.symm
        · simp [h, hq_yi 2 (Ne.symm h)]
      · exact hq_x.symm
    rwa [hq_eq]
  -- Compute coordinates of `L.vertex (hiCone j) + t • F.edgeStep (hiCone j) (hiT j)` for `t ∈ {0, 1}`.
  have hhi_pt : ∀ (j : Fin 3) (t : ℤ), (t = 0 ∨ t = 1) →
      InP L (chartPt L σ₀ ![t, if j = 1 then a_L + c * t else 0,
        if j = 2 then a_L + c * t else 0, B_L + p * t + d j * (a_L + c * t)]) ∧
      0 ≤ B_L + p * t + d j * (a_L + c * t) := by
    intro j t ht
    let q := L.vertex (hiCone j) + t • F.edgeStep (hiCone j) (hiT j)
    have hq_inP : InP L q := by
      rcases ht with rfl | rfl
      · simpa [q] using InP.vert L (hiCone j)
      · simpa [q] using InP.step L (hiCone j) (hiT j)
    have hq_t : D L (F.coneRays σ₀ 0) q = t := by
      dsimp only [q]; rw [← hhiT j, D_add, D_tight, E_smul]
      change 0 - t * intPairing (F.ray (F.coneRays (hiCone j) (hiT j))) (F.edgeStep (hiCone j) (hiT j)) = t
      rw [F.intPairing_coneRay_edgeStep]; simp
    have hq_W : D L WRay q = 0 := by
      obtain ⟨mW, hmW⟩ := hhiW j
      have hne : mW ≠ hiT j := fun heq => hW_ne_t (hmW.symm.trans (heq ▸ hhiT j))
      dsimp only [q]; rw [← hmW, D_add, D_tight, E_smul]
      change 0 - t * intPairing (F.ray (F.coneRays (hiCone j) mW)) (F.edgeStep (hiCone j) (hiT j)) = 0
      rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hq_yi : ∀ i : Fin 3, i ≠ j → D L (yRay i) q = 0 := by
      intro i hij
      obtain ⟨mi, hmi⟩ := hhiY j i hij
      have hne : mi ≠ hiT j := fun heq => hy_ne_t i (hmi.symm.trans (heq ▸ hhiT j))
      dsimp only [q]; rw [← hmi, D_add, D_tight, E_smul]
      change 0 - t * intPairing (F.ray (F.coneRays (hiCone j) mi)) (F.edgeStep (hiCone j) (hiT j)) = 0
      rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hq_yj : D L (yRay j) q = a_L + c * t := by
      have hm := hmass q
      rw [hq_t, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hm
      have hrest : ∑ i ∈ Finset.univ.erase j, D L (yRay i) q = 0 :=
        Finset.sum_eq_zero fun i hi => hq_yi i (Finset.mem_erase.mp hi).1
      linarith
    have hq_x : D L (F.coneRays σ₀ 3) q = B_L + p * t + d j * (a_L + c * t) := by
      have hWq := hW q
      rw [hq_W, hq_t, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hq_yj] at hWq
      have hrest : ∑ i ∈ Finset.univ.erase j, d i * D L (yRay i) q = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hq_yi i (Finset.mem_erase.mp hi).1, mul_zero]
      linarith
    have hq_eq : chartPt L σ₀ ![t, if j = 1 then a_L + c * t else 0,
        if j = 2 then a_L + c * t else 0, B_L + p * t + d j * (a_L + c * t)] = q := by
      rw [← chartPt_coords L σ₀ q]
      congr 1; ext k
      fin_cases k <;> simp
      · exact hq_t.symm
      · rw [hσ₀_1]; by_cases h : j = 1
        · subst h; simpa using hq_yj.symm
        · simp [h, hq_yi 1 (Ne.symm h)]
      · rw [hσ₀_2]; by_cases h : j = 2
        · subst h; simpa using hq_yj.symm
        · simp [h, hq_yi 2 (Ne.symm h)]
      · exact hq_x.symm
    refine ⟨hq_eq.symm ▸ hq_inP, ?_⟩
    rw [← hq_x]
    exact hq_inP (F.coneRays σ₀ 3)
  refine ⟨fun t ht j => (hhi_pt j t ht).2, fun t x y ht0 ht1 hy0 hysum hx0 hxle => ?_⟩
  refine first_strip_mem_of_vertices L σ₀ ha hc ?_ ?_ ?_ ?_ ht0 ht1 hy0 hysum hx0 hxle
  · intro j; have h := inP_iff.mp (hlo_pt j 0 (Or.inl rfl)); rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext k; fin_cases k <;> simp
  · intro j; have h := inP_iff.mp (hhi_pt j 0 (Or.inl rfl)).1; rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext k; fin_cases k <;> simp
  · intro j; have h := inP_iff.mp (hlo_pt j 1 (Or.inr rfl)); rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext k; fin_cases k <;> simp
  · intro j; have h := inP_iff.mp (hhi_pt j 1 (Or.inr rfl)).1; rw [toReal_chartPt'] at h
    convert h using 1; congr 1; ext k; fin_cases k <;> simp

/-- **Lemma `incline` (First-strip split for `H_t ≤ 2`, Sec. 4.1):**
    If on both `P` and `Q`, for `t ∈ {0, 1}`, every integer `(t, y₀, y₁, y₂, x)` with `y_j ≥ 0`,
    `y₀ + y₁ + y₂ = a_L + c * t`, and `0 ≤ x ≤ B_L + p * t + ∑ d_j y_j` belongs to `L`
    (with nonnegative vertex capacities), and at target `z ∈ (P + Q) ∩ ℤ^4` we have `H_t ≤ 2`
    and `H_x ≤ (B_P + B_Q) + p * H_t + ∑ d_j H_{y_j}`, then **`Split P Q z`**! -/
theorem first_strip_split_of_Ht_le_2 {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (σ₀ : F.ConeIdx) (y0Ray : F.RayIdx) (z : Fin 4 → ℤ) (hz : InP (P.add Q) z)
    {a_P a_Q c B_P B_Q p : ℤ} {d : Fin 3 → ℤ}
    (haP : 1 ≤ a_P) (haQ : 1 ≤ a_Q) (hc : 0 ≤ c)
    (hcapP : ∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ j : Fin 3, 0 ≤ B_P + p * t + d j * (a_P + c * t))
    (hcapQ : ∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ j : Fin 3, 0 ≤ B_Q + p * t + d j * (a_Q + c * t))
    (hstripP : ∀ (t : ℤ), (t = 0 ∨ t = 1) → ∀ (y : Fin 3 → ℤ),
      (∀ j, 0 ≤ y j) → (∑ j : Fin 3, y j = a_P + c * t) →
      ∀ x : ℤ, 0 ≤ x → x ≤ B_P + p * t + ∑ j : Fin 3, d j * y j →
      InP P (chartPt P σ₀ ![t, y 1, y 2, x]))
    (hstripQ : ∀ (t : ℤ), (t = 0 ∨ t = 1) → ∀ (y : Fin 3 → ℤ),
      (∀ j, 0 ≤ y j) → (∑ j : Fin 3, y j = a_Q + c * t) →
      ∀ x : ℤ, 0 ≤ x → x ≤ B_Q + p * t + ∑ j : Fin 3, d j * y j →
      InP Q (chartPt Q σ₀ ![t, y 1, y 2, x]))
    (hmass_z : D (P.add Q) y0Ray z + D (P.add Q) (F.coneRays σ₀ 1) z + D (P.add Q) (F.coneRays σ₀ 2) z
      = (a_P + a_Q) + c * D (P.add Q) (F.coneRays σ₀ 0) z)
    (hx_z : D (P.add Q) (F.coneRays σ₀ 3) z ≤
      (B_P + B_Q) + p * D (P.add Q) (F.coneRays σ₀ 0) z +
      d 0 * D (P.add Q) y0Ray z + d 1 * D (P.add Q) (F.coneRays σ₀ 1) z +
      d 2 * D (P.add Q) (F.coneRays σ₀ 2) z)
    (hHt : D (P.add Q) (F.coneRays σ₀ 0) z ≤ 2) :
    Split P Q z := by
  set Ht := D (P.add Q) (F.coneRays σ₀ 0) z
  set Hx := D (P.add Q) (F.coneRays σ₀ 3) z
  let Hy : Fin 3 → ℤ := ![D (P.add Q) y0Ray z, D (P.add Q) (F.coneRays σ₀ 1) z,
    D (P.add Q) (F.coneRays σ₀ 2) z]
  have hHt0 : 0 ≤ Ht := hz (F.coneRays σ₀ 0)
  have hHx0 : 0 ≤ Hx := hz (F.coneRays σ₀ 3)
  have hHy0 : ∀ j : Fin 3, 0 ≤ Hy j := fun j => by
    fin_cases j
    · exact hz y0Ray
    · exact hz (F.coneRays σ₀ 1)
    · exact hz (F.coneRays σ₀ 2)
  have hHy_sum : ∑ j : Fin 3, Hy j = (a_P + a_Q) + c * Ht := by
    rw [Fin.sum_univ_three]; exact hmass_z
  -- Step 1: Split `Ht = tP + tQ` with `tP, tQ ∈ {0, 1}`.
  let tP : ℤ := min Ht 1
  let tQ : ℤ := Ht - tP
  have htP_01 : tP = 0 ∨ tP = 1 := by dsimp only [tP]; omega
  have htQ_01 : tQ = 0 ∨ tQ = 1 := by dsimp only [tQ, tP]; omega
  have htP0 : 0 ≤ tP := by omega
  have htQ0 : 0 ≤ tQ := by omega
  have ht_sum : tP + tQ = Ht := by dsimp only [tQ]; ring
  -- Step 2: Distribute masses `Hy = yP + yQ` integrally via `greedy_int_alloc`.
  have htotP0 : 0 ≤ a_P + c * tP := by nlinarith
  have htotQ0 : 0 ≤ a_Q + c * tQ := by nlinarith
  have htot_le : a_P + c * tP ≤ ∑ j : Fin 3, Hy j := by rw [hHy_sum, ← ht_sum]; linarith
  obtain ⟨yP, hyP_bd, hyP_sum⟩ :=
    greedy_int_alloc Finset.univ Hy (fun j _ => hHy0 j) (a_P + c * tP) htotP0 htot_le
  let yQ : Fin 3 → ℤ := fun j => Hy j - yP j
  have hyP0 : ∀ j : Fin 3, 0 ≤ yP j := fun j => (hyP_bd j (Finset.mem_univ j)).1
  have hyQ0 : ∀ j : Fin 3, 0 ≤ yQ j := fun j => by
    dsimp only [yQ]; linarith [(hyP_bd j (Finset.mem_univ j)).2]
  have hyQ_sum : ∑ j : Fin 3, yQ j = a_Q + c * tQ := by
    dsimp only [yQ]; rw [Finset.sum_sub_distrib, hHy_sum, hyP_sum, ← ht_sum]; ring
  -- Step 3: Split `Hx = xP + xQ` between the two nonnegative integral capacities.
  let capP : ℤ := B_P + p * tP + ∑ j : Fin 3, d j * yP j
  let capQ : ℤ := B_Q + p * tQ + ∑ j : Fin 3, d j * yQ j
  have hcapP0 : 0 ≤ capP :=
    first_strip_cap_nonneg haP hc htP0 hyP0 hyP_sum (hcapP tP htP_01)
  have hcapQ0 : 0 ≤ capQ :=
    first_strip_cap_nonneg haQ hc htQ0 hyQ0 hyQ_sum (hcapQ tQ htQ_01)
  have hcap_sum : capP + capQ = (B_P + B_Q) + p * Ht + ∑ j : Fin 3, d j * Hy j := by
    dsimp only [capP, capQ, yQ]
    have hys : (∑ j : Fin 3, d j * yP j) + (∑ j : Fin 3, d j * (Hy j - yP j))
        = ∑ j : Fin 3, d j * Hy j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hpt : p * tP + p * tQ = p * Ht := by rw [← ht_sum]; ring
    linarith
  have hHx_le : Hx ≤ capP + capQ := by
    rw [hcap_sum, Fin.sum_univ_three]
    simp only [Hy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hx_z]
  let xP : ℤ := min Hx capP
  let xQ : ℤ := Hx - xP
  have hxP0 : 0 ≤ xP := le_min hHx0 hcapP0
  have hxPle : xP ≤ capP := min_le_right _ _
  have hxQ0 : 0 ≤ xQ := by dsimp only [xQ, xP]; omega
  have hxQle : xQ ≤ capQ := by dsimp only [xQ, xP]; omega
  -- Step 4: Construct `p_pt ∈ P ∩ ℤ^4` and `q_pt ∈ Q ∩ ℤ^4` with `p_pt + q_pt = z`.
  refine ⟨chartPt P σ₀ ![tP, yP 1, yP 2, xP], chartPt Q σ₀ ![tQ, yQ 1, yQ 2, xQ],
    hstripP tP htP_01 yP hyP0 hyP_sum xP hxP0 hxPle,
    hstripQ tQ htQ_01 yQ hyQ0 hyQ_sum xQ hxQ0 hxQle, ?_⟩
  rw [chartPt_add', ← chartPt_coords (P.add Q) σ₀ z]
  congr 1; ext k
  fin_cases k <;> simp
  · exact ht_sum
  · dsimp only [yQ, Hy]; simp
  · dsimp only [yQ, Hy]; simp
  · dsimp only [xQ, Hx]; ring

/-- **Lemma `strip` (Geometric strip characterization, Sec. 8):**
    In 4D incident slacks `![x₁, x₂, y₁, r]` with `V = B_L + d*r - x₁ - x₂` and
    `U = A_L - r + b₁*x₁ + b₂*x₂ - y₁` (`A_L, B_L, d ≥ 1`, `b₁, b₂ ≥ 0`), if the six vertices
    at `r = 0` and their six lifts at `r = 1` belong to `L.toSet`, then EVERY `(x₁, x₂, y₁, r)`
    with `0 ≤ r ≤ 1`, `0 ≤ x₁, x₂`, `x₁ + x₂ ≤ B_L + d*r`, and
    `0 ≤ y₁ ≤ A_L - r + b₁*x₁ + b₂*x₂` belongs to `L.toSet`. -/
theorem strip_mem_of_vertices {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ₀ : F.ConeIdx)
    {A_L B_L b₁ b₂ d : ℤ} (hB : 1 ≤ B_L) (hd : 0 ≤ d)
    (hlo0_0 : chartPtR L σ₀ ![0, 0, 0, 0] ∈ L.toSet)
    (hlo0_1 : chartPtR L σ₀ ![(B_L : ℝ), 0, 0, 0] ∈ L.toSet)
    (hlo0_2 : chartPtR L σ₀ ![0, (B_L : ℝ), 0, 0] ∈ L.toSet)
    (hhi0_0 : chartPtR L σ₀ ![0, 0, (A_L : ℝ), 0] ∈ L.toSet)
    (hhi0_1 : chartPtR L σ₀ ![(B_L : ℝ), 0, (A_L : ℝ) + (b₁ : ℝ) * (B_L : ℝ), 0] ∈ L.toSet)
    (hhi0_2 : chartPtR L σ₀ ![0, (B_L : ℝ), (A_L : ℝ) + (b₂ : ℝ) * (B_L : ℝ), 0] ∈ L.toSet)
    (hlo1_0 : chartPtR L σ₀ ![0, 0, 0, 1] ∈ L.toSet)
    (hlo1_1 : chartPtR L σ₀ ![((B_L + d : ℤ) : ℝ), 0, 0, 1] ∈ L.toSet)
    (hlo1_2 : chartPtR L σ₀ ![0, ((B_L + d : ℤ) : ℝ), 0, 1] ∈ L.toSet)
    (hhi1_0 : chartPtR L σ₀ ![0, 0, (A_L : ℝ) - 1, 1] ∈ L.toSet)
    (hhi1_1 : chartPtR L σ₀ ![((B_L + d : ℤ) : ℝ), 0,
      (A_L : ℝ) - 1 + (b₁ : ℝ) * ((B_L + d : ℤ) : ℝ), 1] ∈ L.toSet)
    (hhi1_2 : chartPtR L σ₀ ![0, ((B_L + d : ℤ) : ℝ),
      (A_L : ℝ) - 1 + (b₂ : ℝ) * ((B_L + d : ℤ) : ℝ), 1] ∈ L.toSet)
    {x₁ x₂ y₁ r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂) (hXle : x₁ + x₂ ≤ (B_L : ℝ) + (d : ℝ) * r)
    (hy10 : 0 ≤ y₁) (hy1le : y₁ ≤ (A_L : ℝ) - r + (b₁ : ℝ) * x₁ + (b₂ : ℝ) * x₂) :
    chartPtR L σ₀ ![x₁, x₂, y₁, r] ∈ L.toSet := by
  set M : ℝ := (B_L : ℝ) + (d : ℝ) * r
  have hM_pos : 0 < M := by
    have hBr : (1 : ℝ) ≤ (B_L : ℝ) := by exact_mod_cast hB
    have hdr : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [M]; nlinarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  -- Interpolate the 6 vertices linearly along `r ∈ [0, 1]`.
  have hlo_0 : chartPtR L σ₀ ![0, 0, 0, r] ∈ L.toSet := by
    have h := chartPtR_convex' hlo0_0 hlo1_0 (sub_nonneg.mpr hr1) hr0 (by ring)
    convert h using 1; congr 1; ext k; fin_cases k <;> simp
  have hlo_1 : chartPtR L σ₀ ![M, 0, 0, r] ∈ L.toSet := by
    have h := chartPtR_convex' hlo0_1 hlo1_1 (sub_nonneg.mpr hr1) hr0 (by ring)
    convert h using 1; congr 1; ext k; fin_cases k <;> simp [M]; ring
  have hlo_2 : chartPtR L σ₀ ![0, M, 0, r] ∈ L.toSet := by
    have h := chartPtR_convex' hlo0_2 hlo1_2 (sub_nonneg.mpr hr1) hr0 (by ring)
    convert h using 1; congr 1; ext k; fin_cases k <;> simp [M]; ring
  have hhi_0 : chartPtR L σ₀ ![0, 0, (A_L : ℝ) - r, r] ∈ L.toSet := by
    have h := chartPtR_convex' hhi0_0 hhi1_0 (sub_nonneg.mpr hr1) hr0 (by ring)
    convert h using 1; congr 1; ext k; fin_cases k <;> simp; ring
  have hhi_1 : chartPtR L σ₀ ![M, 0, (A_L : ℝ) - r + (b₁ : ℝ) * M, r] ∈ L.toSet := by
    have h := chartPtR_convex' hhi0_1 hhi1_1 (sub_nonneg.mpr hr1) hr0 (by ring)
    convert h using 1; congr 1; ext k; fin_cases k <;> simp [M] <;> ring
  have hhi_2 : chartPtR L σ₀ ![0, M, (A_L : ℝ) - r + (b₂ : ℝ) * M, r] ∈ L.toSet := by
    have h := chartPtR_convex' hhi0_2 hhi1_2 (sub_nonneg.mpr hr1) hr0 (by ring)
    convert h using 1; congr 1; ext k; fin_cases k <;> simp [M] <;> ring
  -- Simplex convex combination over `j : Fin 3` with weights `((M - x₁ - x₂)/M, x₁/M, x₂/M)`.
  let w : Fin 3 → ℝ := ![(M - x₁ - x₂) / M, x₁ / M, x₂ / M]
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w j := fun j _ => by
    fin_cases j
    · exact div_nonneg (by linarith) (le_of_lt hM_pos)
    · exact div_nonneg hx1 (le_of_lt hM_pos)
    · exact div_nonneg hx2 (le_of_lt hM_pos)
  have hw1 : ∑ j : Fin 3, w j = 1 := by
    rw [Fin.sum_univ_three]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hM_ne]; ring
  have hbot : chartPtR L σ₀ ![x₁, x₂, 0, r] ∈ L.toSet := by
    let c : Fin 3 → Fin 4 → ℝ := ![
      ![0, 0, 0, r],
      ![M, 0, 0, r],
      ![0, M, 0, r]]
    have hconv := chartPtR_sum_convex' Finset.univ w c hw0 hw1 fun j _ => by
      fin_cases j
      · exact hlo_0
      · exact hlo_1
      · exact hlo_2
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp [Fin.sum_univ_three, w, c]
    · rw [div_mul_cancel₀ _ hM_ne]
    · rw [div_mul_cancel₀ _ hM_ne]
    · field_simp [hM_ne]; ring
  set cap : ℝ := (A_L : ℝ) - r + (b₁ : ℝ) * x₁ + (b₂ : ℝ) * x₂
  have htop : chartPtR L σ₀ ![x₁, x₂, cap, r] ∈ L.toSet := by
    let c : Fin 3 → Fin 4 → ℝ := ![
      ![0, 0, (A_L : ℝ) - r, r],
      ![M, 0, (A_L : ℝ) - r + (b₁ : ℝ) * M, r],
      ![0, M, (A_L : ℝ) - r + (b₂ : ℝ) * M, r]]
    have hconv := chartPtR_sum_convex' Finset.univ w c hw0 hw1 fun j _ => by
      fin_cases j
      · exact hhi_0
      · exact hhi_1
      · exact hhi_2
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp [Fin.sum_univ_three, w, c]
    · rw [div_mul_cancel₀ _ hM_ne]
    · rw [div_mul_cancel₀ _ hM_ne]
    · dsimp only [cap]; field_simp [hM_ne]; ring
    · field_simp [hM_ne]; ring
  -- Interpolate `y₁ ∈ [0, cap]`.
  rcases hy10.eq_or_lt with rfl | hpos
  · exact hbot
  · have hcap_pos : 0 < cap := by linarith
    have hcap_ne : cap ≠ 0 := ne_of_gt hcap_pos
    let lam : ℝ := y₁ / cap
    have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hpos) (le_of_lt hcap_pos)
    have hlam1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one hcap_pos).mpr hy1le
      linarith
    have hconv := chartPtR_convex' hbot htop hlam1 hlam0 (by ring)
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp
    · ring
    · ring
    · dsimp only [lam]; field_simp [hcap_ne]
    · ring

/-- **Lemma `strip` (`H_r ≤ 2` split, Sec. 8):**
    Direct specialization of Lemma `incline` in coordinates `![x₁, x₂, y₁, r]`.
    Notice that nonnegativity of all upper capacities `A_L - r + b₁*x₁ + b₂*x₂` is automatic
    from `A_L ≥ 1`, `b₁, b₂ ≥ 0`, `r ∈ {0, 1}`. -/
theorem strip_split_of_Hr_le_2 {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (σ₀ : F.ConeIdx) (z : Fin 4 → ℤ) (hz : InP (P.add Q) z)
    {A_P A_Q B_P B_Q b₁ b₂ d : ℤ}
    (hAP : 1 ≤ A_P) (hAQ : 1 ≤ A_Q) (hBP : 1 ≤ B_P) (hBQ : 1 ≤ B_Q)
    (hb1 : 0 ≤ b₁) (hb2 : 0 ≤ b₂) (hd : 0 ≤ d)
    (hstripP : ∀ r : ℤ, (r = 0 ∨ r = 1) → ∀ x₁ x₂ y₁ : ℤ,
      0 ≤ x₁ → 0 ≤ x₂ → x₁ + x₂ ≤ B_P + d * r →
      0 ≤ y₁ → y₁ ≤ A_P - r + b₁ * x₁ + b₂ * x₂ →
      InP P (chartPt P σ₀ ![x₁, x₂, y₁, r]))
    (hstripQ : ∀ r : ℤ, (r = 0 ∨ r = 1) → ∀ x₁ x₂ y₁ : ℤ,
      0 ≤ x₁ → 0 ≤ x₂ → x₁ + x₂ ≤ B_Q + d * r →
      0 ≤ y₁ → y₁ ≤ A_Q - r + b₁ * x₁ + b₂ * x₂ →
      InP Q (chartPt Q σ₀ ![x₁, x₂, y₁, r]))
    (hX_z : D (P.add Q) (F.coneRays σ₀ 0) z + D (P.add Q) (F.coneRays σ₀ 1) z
      ≤ (B_P + B_Q) + d * D (P.add Q) (F.coneRays σ₀ 3) z)
    (hU_z : D (P.add Q) (F.coneRays σ₀ 2) z
      ≤ (A_P + A_Q) - D (P.add Q) (F.coneRays σ₀ 3) z
        + b₁ * D (P.add Q) (F.coneRays σ₀ 0) z + b₂ * D (P.add Q) (F.coneRays σ₀ 1) z)
    (hHr : D (P.add Q) (F.coneRays σ₀ 3) z ≤ 2) :
    Split P Q z := by
  set Hx1 := D (P.add Q) (F.coneRays σ₀ 0) z
  set Hx2 := D (P.add Q) (F.coneRays σ₀ 1) z
  set Hy1 := D (P.add Q) (F.coneRays σ₀ 2) z
  set Hr := D (P.add Q) (F.coneRays σ₀ 3) z
  have hHx1_0 : 0 ≤ Hx1 := hz (F.coneRays σ₀ 0)
  have hHx2_0 : 0 ≤ Hx2 := hz (F.coneRays σ₀ 1)
  have hHy1_0 : 0 ≤ Hy1 := hz (F.coneRays σ₀ 2)
  have hHr0 : 0 ≤ Hr := hz (F.coneRays σ₀ 3)
  let rP : ℤ := min Hr 1
  let rQ : ℤ := Hr - rP
  have hrP_01 : rP = 0 ∨ rP = 1 := by dsimp only [rP]; omega
  have hrQ_01 : rQ = 0 ∨ rQ = 1 := by dsimp only [rQ, rP]; omega
  have hrP0 : 0 ≤ rP := by omega
  have hrQ0 : 0 ≤ rQ := by omega
  have hr_sum : rP + rQ = Hr := by dsimp only [rQ]; ring
  let HV : ℤ := (B_P + B_Q) + d * Hr - Hx1 - Hx2
  have hHV0 : 0 ≤ HV := by dsimp only [HV]; linarith
  let Hvec : Fin 3 → ℤ := ![HV, Hx1, Hx2]
  have hHvec0 : ∀ j : Fin 3, 0 ≤ Hvec j := fun j => by
    fin_cases j
    · exact hHV0
    · exact hHx1_0
    · exact hHx2_0
  have hHvec_sum : ∑ j : Fin 3, Hvec j = (B_P + d * rP) + (B_Q + d * rQ) := by
    rw [Fin.sum_univ_three]
    simp only [Hvec, HV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hr_sum]
  have hBP_tot : 0 ≤ B_P + d * rP := by nlinarith
  have hBQ_tot : 0 ≤ B_Q + d * rQ := by nlinarith
  obtain ⟨vP, hvP_bd, hvP_sum⟩ :=
    greedy_int_alloc Finset.univ Hvec (fun j _ => hHvec0 j) (B_P + d * rP) hBP_tot (by linarith)
  let x1P := vP 1
  let x2P := vP 2
  let x1Q := Hx1 - x1P
  let x2Q := Hx2 - x2P
  have hvP0 : ∀ j : Fin 3, 0 ≤ vP j := fun j => (hvP_bd j (Finset.mem_univ j)).1
  have hvPle : ∀ j : Fin 3, vP j ≤ Hvec j := fun j => (hvP_bd j (Finset.mem_univ j)).2
  have hx1P0 : 0 ≤ x1P := hvP0 1
  have hx2P0 : 0 ≤ x2P := hvP0 2
  have hx1Q0 : 0 ≤ x1Q := by dsimp only [x1Q, x1P]; have := hvPle 1; simpa [Hvec] using this
  have hx2Q0 : 0 ≤ x2Q := by dsimp only [x2Q, x2P]; have := hvPle 2; simpa [Hvec] using this
  have hXP_le : x1P + x2P ≤ B_P + d * rP := by
    rw [Fin.sum_univ_three] at hvP_sum
    have := hvP0 0
    dsimp only [x1P, x2P]; omega
  have hXQ_le : x1Q + x2Q ≤ B_Q + d * rQ := by
    rw [Fin.sum_univ_three] at hvP_sum
    have h0 := hvPle 0
    simp only [Hvec, HV, Matrix.cons_val_zero] at h0
    dsimp only [x1Q, x2Q, x1P, x2P]
    linarith [hr_sum]
  have hrP1 : rP ≤ 1 := by omega
  have hrQ1 : rQ ≤ 1 := by omega
  let capP : ℤ := A_P - rP + b₁ * x1P + b₂ * x2P
  let capQ : ℤ := A_Q - rQ + b₁ * x1Q + b₂ * x2Q
  have hcapP0 : 0 ≤ capP := by dsimp only [capP]; nlinarith
  have hcapQ0 : 0 ≤ capQ := by dsimp only [capQ]; nlinarith
  have hHy1_le : Hy1 ≤ capP + capQ := by
    dsimp only [capP, capQ, x1Q, x2Q]
    have h1 : b₁ * x1P + b₁ * (Hx1 - x1P) = b₁ * Hx1 := by ring
    have h2 : b₂ * x2P + b₂ * (Hx2 - x2P) = b₂ * Hx2 := by ring
    linarith [hU_z, hr_sum]
  let y1P : ℤ := min Hy1 capP
  let y1Q : ℤ := Hy1 - y1P
  have hy1P0 : 0 ≤ y1P := le_min hHy1_0 hcapP0
  have hy1Ple : y1P ≤ capP := min_le_right _ _
  have hy1Q0 : 0 ≤ y1Q := by dsimp only [y1Q, y1P]; omega
  have hy1Qle : y1Q ≤ capQ := by dsimp only [y1Q, y1P]; omega
  refine ⟨chartPt P σ₀ ![x1P, x2P, y1P, rP], chartPt Q σ₀ ![x1Q, x2Q, y1Q, rQ],
    hstripP rP hrP_01 x1P x2P y1P hx1P0 hx2P0 hXP_le hy1P0 hy1Ple,
    hstripQ rQ hrQ_01 x1Q x2Q y1Q hx1Q0 hx2Q0 hXQ_le hy1Q0 hy1Qle, ?_⟩
  rw [chartPt_add', ← chartPt_coords (P.add Q) σ₀ z]
  congr 1; ext k
  fin_cases k <;> simp
  · dsimp only [x1Q, Hx1]; ring
  · dsimp only [x2Q, Hx2]; ring
  · dsimp only [y1Q, Hy1]; ring
  · exact hr_sum

end FirstStrip

/-! ### 4. Lemma `smallmax` (Small-Maximum Prism Split, Section 9) -/

section SmallMax

/-- **Geometric lifting step for Lemma `smallmax` (Sec. 9):**
    In 4D chart coordinates `![x, t, y₁, y₂]` at base cone `σ₀`, if the end triangles at
    `(x = 0, t = 0)` and `(x = D_L, t = 0)` lift to `(x = 0, t = 1)` and `(x = D_L + p, t = 1)`,
    then full mass triangles (`y_j ≥ 0`, `∑ y_j = a_L + b*x + c*t`) occur for EVERY real
    `t ∈ [0, 1]` and EVERY `0 ≤ x ≤ D_L + p * t` (in particular, at `t ∈ {0, 1}`). -/
theorem smallmax_strip_of_end_triangles {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ₀ : F.ConeIdx)
    {a_L b c D_L p : ℤ} (ha : 1 ≤ a_L) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD0 : 0 ≤ D_L) (hD1 : 0 ≤ D_L + p)
    (h0_start : ∀ j : Fin 3, chartPtR L σ₀
      ![0, 0, if j = 1 then (a_L : ℝ) else 0, if j = 2 then (a_L : ℝ) else 0] ∈ L.toSet)
    (h0_end : ∀ j : Fin 3, chartPtR L σ₀
      ![(D_L : ℝ), 0, if j = 1 then ((a_L + b * D_L : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + b * D_L : ℤ) : ℝ) else 0] ∈ L.toSet)
    (h1_start : ∀ j : Fin 3, chartPtR L σ₀
      ![0, 1, if j = 1 then ((a_L + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + c : ℤ) : ℝ) else 0] ∈ L.toSet)
    (h1_end : ∀ j : Fin 3, chartPtR L σ₀
      ![((D_L + p : ℤ) : ℝ), 1, if j = 1 then ((a_L + b * (D_L + p) + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + b * (D_L + p) + c : ℤ) : ℝ) else 0] ∈ L.toSet)
    {x t : ℝ} {y : Fin 3 → ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : 0 ≤ x) (hxle : x ≤ (D_L : ℝ) + (p : ℝ) * t)
    (hy0 : ∀ j : Fin 3, 0 ≤ y j)
    (hysum : ∑ j : Fin 3, y j = (a_L : ℝ) + (b : ℝ) * x + (c : ℝ) * t) :
    chartPtR L σ₀ ![x, t, y 1, y 2] ∈ L.toSet := by
  -- Step 1: Interpolate the start and end triangles linearly in `t ∈ [0, 1]`.
  set X_max : ℝ := (D_L : ℝ) + (p : ℝ) * t
  have hX_nonneg : 0 ≤ X_max := by
    have h0r : (0 : ℝ) ≤ (D_L : ℝ) := by exact_mod_cast hD0
    have h1r : (0 : ℝ) ≤ (D_L : ℝ) + (p : ℝ) := by exact_mod_cast hD1
    dsimp only [X_max]; nlinarith
  have hstart_t : ∀ j : Fin 3, chartPtR L σ₀
      ![0, t, if j = 1 then (a_L : ℝ) + (c : ℝ) * t else 0,
        if j = 2 then (a_L : ℝ) + (c : ℝ) * t else 0] ∈ L.toSet := fun j => by
    have hconv := chartPtR_convex' (h0_start j) (h1_start j) (sub_nonneg.mpr ht1) ht0 (by ring)
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp
    · split_ifs <;> ring
    · split_ifs <;> ring
  have hend_t : ∀ j : Fin 3, chartPtR L σ₀
      ![X_max, t, if j = 1 then (a_L : ℝ) + (b : ℝ) * X_max + (c : ℝ) * t else 0,
        if j = 2 then (a_L : ℝ) + (b : ℝ) * X_max + (c : ℝ) * t else 0] ∈ L.toSet := fun j => by
    have hconv := chartPtR_convex' (h0_end j) (h1_end j) (sub_nonneg.mpr ht1) ht0 (by ring)
    convert hconv using 1
    congr 1; ext k
    fin_cases k <;> simp
    · dsimp only [X_max]; ring
    · dsimp only [X_max]; split_ifs <;> ring
    · dsimp only [X_max]; split_ifs <;> ring
  -- Step 2: Interpolate each pure vertex linearly in `x ∈ [0, X_max]`.
  set M : ℝ := (a_L : ℝ) + (b : ℝ) * x + (c : ℝ) * t
  have hpure_xt : ∀ j : Fin 3, chartPtR L σ₀
      ![x, t, if j = 1 then M else 0, if j = 2 then M else 0] ∈ L.toSet := fun j => by
    rcases hx0.eq_or_lt with rfl | hx_pos
    · convert hstart_t j using 1; congr 1; ext k; fin_cases k <;> simp [M]
    · have hX_pos : 0 < X_max := by linarith
      have hX_ne : X_max ≠ 0 := ne_of_gt hX_pos
      let lam : ℝ := x / X_max
      have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hx_pos) (le_of_lt hX_pos)
      have hlam1 : 0 ≤ 1 - lam := by
        have : lam ≤ 1 := (div_le_one hX_pos).mpr hxle
        linarith
      have hconv := chartPtR_convex' (hstart_t j) (hend_t j) hlam1 hlam0 (by ring)
      convert hconv using 1
      congr 1; ext k
      fin_cases k <;> simp
      · dsimp only [lam]; field_simp [hX_ne]
      · ring
      · split_ifs
        · dsimp only [lam, M]; field_simp [hX_ne]; ring
        · ring
      · split_ifs
        · dsimp only [lam, M]; field_simp [hX_ne]; ring
        · ring
  -- Step 3: Take the simplex convex combination over `j : Fin 3` with weights `y j / M`.
  have hM_pos : 0 < M := by
    have ha_r : (1 : ℝ) ≤ (a_L : ℝ) := by exact_mod_cast ha
    have hb_r : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hc_r : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    dsimp only [M]; nlinarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  let w : Fin 3 → ℝ := fun j => y j / M
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w j :=
    fun j _ => div_nonneg (hy0 j) (le_of_lt hM_pos)
  have hw1 : ∑ j : Fin 3, w j = 1 := by
    dsimp only [w]; rw [← Finset.sum_div, hysum, div_self hM_ne]
  have hconv := chartPtR_sum_convex' Finset.univ w _ hw0 hw1 (fun j _ => hpure_xt j)
  convert hconv using 1
  congr 1; ext k
  fin_cases k <;> simp
  · rw [← Finset.sum_mul, hw1, one_mul]
  · rw [← Finset.sum_mul, hw1, one_mul]
  · dsimp only [w]; rw [div_mul_cancel₀ _ hM_ne]
  · dsimp only [w]; rw [div_mul_cancel₀ _ hM_ne]

/-- Integer specialization of `smallmax_strip_of_end_triangles` at `t ∈ {0, 1}`. -/
lemma smallmax_inP_of_end_triangles {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ₀ : F.ConeIdx)
    {a_L b c D_L p : ℤ} (ha : 1 ≤ a_L) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD0 : 0 ≤ D_L) (hD1 : 0 ≤ D_L + p)
    (h0_start : ∀ j : Fin 3, chartPtR L σ₀
      ![0, 0, if j = 1 then (a_L : ℝ) else 0, if j = 2 then (a_L : ℝ) else 0] ∈ L.toSet)
    (h0_end : ∀ j : Fin 3, chartPtR L σ₀
      ![(D_L : ℝ), 0, if j = 1 then ((a_L + b * D_L : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + b * D_L : ℤ) : ℝ) else 0] ∈ L.toSet)
    (h1_start : ∀ j : Fin 3, chartPtR L σ₀
      ![0, 1, if j = 1 then ((a_L + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + c : ℤ) : ℝ) else 0] ∈ L.toSet)
    (h1_end : ∀ j : Fin 3, chartPtR L σ₀
      ![((D_L + p : ℤ) : ℝ), 1, if j = 1 then ((a_L + b * (D_L + p) + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + b * (D_L + p) + c : ℤ) : ℝ) else 0] ∈ L.toSet)
    {x t : ℤ} {y : Fin 3 → ℤ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : 0 ≤ x) (hxle : x ≤ D_L + p * t)
    (hy0 : ∀ j : Fin 3, 0 ≤ y j)
    (hysum : ∑ j : Fin 3, y j = a_L + b * x + c * t) :
    InP L (chartPt L σ₀ ![x, t, y 1, y 2]) := by
  rw [inP_iff, toReal_chartPt']
  have hmem := smallmax_strip_of_end_triangles L σ₀ ha hb hc hD0 hD1 h0_start h0_end h1_start h1_end
    (x := (x : ℝ)) (t := (t : ℝ)) (y := fun j => (y j : ℝ))
    (by exact_mod_cast ht0) (by exact_mod_cast ht1)
    (by exact_mod_cast hx0) (by exact_mod_cast hxle)
    (fun j => by exact_mod_cast hy0 j) (by exact_mod_cast hysum)
  convert hmem using 1
  congr 1; ext k; fin_cases k <;> simp

/-- **No collapse in the `t`-direction under Lemma `smallmax`:**
    When `D_L ≥ 1` and `p ≥ 1`, every pure label `j : Fin 3` attains `(x, t) = (2, 1)` inside `L`
    (contradicting any collapse whose pure edge at `t = 1` ends at `(1, 1)`). -/
lemma smallmax_pure_reaches_two {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ₀ : F.ConeIdx)
    {a_L b c D_L p : ℤ} (ha : 1 ≤ a_L) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD : 1 ≤ D_L) (hp : 1 ≤ p)
    (h0_start : ∀ j : Fin 3, chartPtR L σ₀
      ![0, 0, if j = 1 then (a_L : ℝ) else 0, if j = 2 then (a_L : ℝ) else 0] ∈ L.toSet)
    (h0_end : ∀ j : Fin 3, chartPtR L σ₀
      ![(D_L : ℝ), 0, if j = 1 then ((a_L + b * D_L : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + b * D_L : ℤ) : ℝ) else 0] ∈ L.toSet)
    (h1_start : ∀ j : Fin 3, chartPtR L σ₀
      ![0, 1, if j = 1 then ((a_L + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + c : ℤ) : ℝ) else 0] ∈ L.toSet)
    (h1_end : ∀ j : Fin 3, chartPtR L σ₀
      ![((D_L + p : ℤ) : ℝ), 1, if j = 1 then ((a_L + b * (D_L + p) + c : ℤ) : ℝ) else 0,
        if j = 2 then ((a_L + b * (D_L + p) + c : ℤ) : ℝ) else 0] ∈ L.toSet)
    (j : Fin 3) :
    InP L (chartPt L σ₀ ![2, 1,
      if j = 1 then a_L + 2 * b + c else 0,
      if j = 2 then a_L + 2 * b + c else 0]) := by
  let y : Fin 3 → ℤ := fun i => if i = j then a_L + 2 * b + c else 0
  have hy0 : ∀ i : Fin 3, 0 ≤ y i := fun i => by
    dsimp only [y]; split_ifs <;> omega
  have hysum : ∑ i : Fin 3, y i = a_L + b * 2 + c * 1 := by
    dsimp only [y]; rw [Finset.sum_ite_eq' Finset.univ j]; simp; ring
  have h := smallmax_inP_of_end_triangles L σ₀ ha hb hc (by omega) (by omega)
    h0_start h0_end h1_start h1_end
    (x := 2) (t := 1) (y := y) zero_le_one le_rfl (by omega) (by omega) hy0 hysum
  convert h using 1
  congr 1; ext k; fin_cases k <;> simp [y]
  · by_cases h1 : j = 1 <;> simp [h1, eq_comm]
  · by_cases h2 : j = 2 <;> simp [h2, eq_comm]

/-- **Lemma `smallmax` (Small-maximum prism split for `H_t ≤ 2`, Sec. 9):**
    If for `t ∈ {0, 1}` on both `P` and `Q`, every integer `(x, t, y₀, y₁, y₂)` with
    `0 ≤ x ≤ D_L + p * t`, `y_j ≥ 0`, `∑ y_j = a_L + b*x + c*t` belongs to `L`, and at target
    `z ∈ (P + Q) ∩ ℤ^4` we have `H_t ≤ 2` and `H_x ≤ D_P + D_Q + p * H_t`, then **`Split P Q z`**! -/
theorem smallmax_split_of_Ht_le_2 {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (σ₀ : F.ConeIdx) (y0Ray : F.RayIdx) (z : Fin 4 → ℤ) (hz : InP (P.add Q) z)
    {a_P a_Q b c D_P D_Q p : ℤ}
    (haP : 1 ≤ a_P) (haQ : 1 ≤ a_Q) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hDP0 : 0 ≤ D_P) (hDP1 : 0 ≤ D_P + p)
    (hDQ0 : 0 ≤ D_Q) (hDQ1 : 0 ≤ D_Q + p)
    (hprismP : ∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ x : ℤ, 0 ≤ x → x ≤ D_P + p * t →
      ∀ y : Fin 3 → ℤ, (∀ j, 0 ≤ y j) → (∑ j : Fin 3, y j = a_P + b * x + c * t) →
      InP P (chartPt P σ₀ ![x, t, y 1, y 2]))
    (hprismQ : ∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ x : ℤ, 0 ≤ x → x ≤ D_Q + p * t →
      ∀ y : Fin 3 → ℤ, (∀ j, 0 ≤ y j) → (∑ j : Fin 3, y j = a_Q + b * x + c * t) →
      InP Q (chartPt Q σ₀ ![x, t, y 1, y 2]))
    (hmass_z : D (P.add Q) y0Ray z + D (P.add Q) (F.coneRays σ₀ 2) z + D (P.add Q) (F.coneRays σ₀ 3) z
      = (a_P + a_Q) + b * D (P.add Q) (F.coneRays σ₀ 0) z + c * D (P.add Q) (F.coneRays σ₀ 1) z)
    (hHx_z : D (P.add Q) (F.coneRays σ₀ 0) z
      ≤ (D_P + D_Q) + p * D (P.add Q) (F.coneRays σ₀ 1) z)
    (hHt : D (P.add Q) (F.coneRays σ₀ 1) z ≤ 2) :
    Split P Q z := by
  set Hx := D (P.add Q) (F.coneRays σ₀ 0) z
  set Ht := D (P.add Q) (F.coneRays σ₀ 1) z
  let Hy : Fin 3 → ℤ := ![D (P.add Q) y0Ray z, D (P.add Q) (F.coneRays σ₀ 2) z,
    D (P.add Q) (F.coneRays σ₀ 3) z]
  have hHx0 : 0 ≤ Hx := hz (F.coneRays σ₀ 0)
  have hHt0 : 0 ≤ Ht := hz (F.coneRays σ₀ 1)
  have hHy0 : ∀ j : Fin 3, 0 ≤ Hy j := fun j => by
    fin_cases j
    · exact hz y0Ray
    · exact hz (F.coneRays σ₀ 2)
    · exact hz (F.coneRays σ₀ 3)
  have hHy_sum : ∑ j : Fin 3, Hy j = (a_P + a_Q) + b * Hx + c * Ht := by
    rw [Fin.sum_univ_three]; exact hmass_z
  -- Step 1: Split `Ht = tP + tQ` with `tP, tQ ∈ {0, 1}`.
  let tP : ℤ := min Ht 1
  let tQ : ℤ := Ht - tP
  have htP_01 : tP = 0 ∨ tP = 1 := by dsimp only [tP]; omega
  have htQ_01 : tQ = 0 ∨ tQ = 1 := by dsimp only [tQ, tP]; omega
  have htP0 : 0 ≤ tP := by omega
  have htQ0 : 0 ≤ tQ := by omega
  have ht_sum : tP + tQ = Ht := by dsimp only [tQ]; ring
  -- Step 2: Split `Hx = xP + xQ` between `D_P + p * tP` and `D_Q + p * tQ`.
  have hcapP0 : 0 ≤ D_P + p * tP := by rcases htP_01 with h | h <;> simp [h] <;> omega
  have hcapQ0 : 0 ≤ D_Q + p * tQ := by rcases htQ_01 with h | h <;> simp [h] <;> omega
  have hHx_le : Hx ≤ (D_P + p * tP) + (D_Q + p * tQ) := by linarith [hHx_z, ht_sum]
  let xP : ℤ := min Hx (D_P + p * tP)
  let xQ : ℤ := Hx - xP
  have hxP0 : 0 ≤ xP := le_min hHx0 hcapP0
  have hxPle : xP ≤ D_P + p * tP := min_le_right _ _
  have hxQ0 : 0 ≤ xQ := by dsimp only [xQ, xP]; omega
  have hxQle : xQ ≤ D_Q + p * tQ := by dsimp only [xQ, xP]; omega
  have hx_sum : xP + xQ = Hx := by dsimp only [xQ]; ring
  -- Step 3: Split masses `Hy = yP + yQ` via `greedy_int_alloc`.
  have htotP0 : 0 ≤ a_P + b * xP + c * tP := by nlinarith
  have htotQ0 : 0 ≤ a_Q + b * xQ + c * tQ := by nlinarith
  have htot_le : a_P + b * xP + c * tP ≤ ∑ j : Fin 3, Hy j := by
    rw [hHy_sum, ← hx_sum, ← ht_sum]; linarith
  obtain ⟨yP, hyP_bd, hyP_sum⟩ :=
    greedy_int_alloc Finset.univ Hy (fun j _ => hHy0 j) (a_P + b * xP + c * tP) htotP0 htot_le
  let yQ : Fin 3 → ℤ := fun j => Hy j - yP j
  have hyP0 : ∀ j : Fin 3, 0 ≤ yP j := fun j => (hyP_bd j (Finset.mem_univ j)).1
  have hyQ0 : ∀ j : Fin 3, 0 ≤ yQ j := fun j => by
    dsimp only [yQ]; linarith [(hyP_bd j (Finset.mem_univ j)).2]
  have hyQ_sum : ∑ j : Fin 3, yQ j = a_Q + b * xQ + c * tQ := by
    dsimp only [yQ]; rw [Finset.sum_sub_distrib, hHy_sum, hyP_sum, ← hx_sum, ← ht_sum]; ring
  -- Step 4: Reconstruct `p_pt ∈ P ∩ ℤ^4`, `q_pt ∈ Q ∩ ℤ^4` with `p_pt + q_pt = z`.
  refine ⟨chartPt P σ₀ ![xP, tP, yP 1, yP 2], chartPt Q σ₀ ![xQ, tQ, yQ 1, yQ 2],
    hprismP tP htP_01 xP hxP0 hxPle yP hyP0 hyP_sum,
    hprismQ tQ htQ_01 xQ hxQ0 hxQle yQ hyQ0 hyQ_sum, ?_⟩
  rw [chartPt_add', ← chartPt_coords (P.add Q) σ₀ z]
  congr 1; ext k
  fin_cases k <;> simp
  · exact hx_sum
  · exact ht_sum
  · dsimp only [yQ, Hy]; simp
  · dsimp only [yQ, Hy]; simp

end SmallMax

/-! ### 5. General Lemma `bundle` (Bundle Projection & Fiber Splitting, Section 3.3) -/

section Bundle

variable {d s : ℕ} {F : SmoothFanD d}

/-- **Bundle-over-simplex hypothesis (`Lemma bundle`, Sec. 3.3):**
    `s + 1` distinct primitive rays `yRay : Fin (s + 1) → F.RayIdx` sum to `0`
    (so their facet slacks sum to a constant `bundleTotal L yRay`), and every vertex of `L`
    projects to a pure vertex of `(bundleTotal L yRay) Δ_s`. -/
structure IsBundleSimplex (L : SmoothPolytopeD F) (yRay : Fin (s + 1) → F.RayIdx) : Prop where
  ray_inj : Function.Injective yRay
  ray_sum : ∑ i : Fin (s + 1), F.ray (yRay i) = 0
  vertex_pure : ∀ σ : F.ConeIdx, ∃ lab : Fin (s + 1),
    ∀ i : Fin (s + 1), i ≠ lab → D L (yRay i) (L.vertex σ) = 0

/-- Constant mass sum `A_L = ∑_{i=0}^s h_L(yRay i)` on a bundle-over-simplex polytope `L`. -/
def bundleTotal (L : SmoothPolytopeD F) (yRay : Fin (s + 1) → F.RayIdx) : ℤ :=
  ∑ i : Fin (s + 1), L.h (yRay i)

lemma bundleTotal_add (P Q : SmoothPolytopeD F) (yRay : Fin (s + 1) → F.RayIdx) :
    bundleTotal (P.add Q) yRay = bundleTotal P yRay + bundleTotal Q yRay := by
  simp [bundleTotal, SmoothPolytopeD.add, Finset.sum_add_distrib]

lemma sum_D_bundle (L : SmoothPolytopeD F) {yRay : Fin (s + 1) → F.RayIdx}
    (hsum : ∑ i : Fin (s + 1), F.ray (yRay i) = 0) (p : Fin d → ℤ) :
    ∑ i : Fin (s + 1), D L (yRay i) p = bundleTotal L yRay := by
  unfold D bundleTotal
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin (s + 1), intPairing (F.ray (yRay i)) p = 0 := by
    unfold intPairing
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul]
    have hk := congrFun hsum k
    simp only [Finset.sum_apply, Pi.zero_apply] at hk
    rw [hk, zero_mul]
  rw [hpair, sub_zero]

lemma sum_DR_bundle (L : SmoothPolytopeD F) {yRay : Fin (s + 1) → F.RayIdx}
    (hsum : ∑ i : Fin (s + 1), F.ray (yRay i) = 0) (x : Fin d → ℝ) :
    ∑ i : Fin (s + 1), DR L (yRay i) x = (bundleTotal L yRay : ℝ) := by
  unfold DR bundleTotal
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin (s + 1), pairing (toReal (F.ray (yRay i))) x = 0 := by
    rw [← pairing_sum_left, ← toReal_sum, hsum, toReal_zero]
    simp [pairing]
  rw [hpair, sub_zero, Int.cast_sum]

/-- Automatic positivity `1 ≤ bundleTotal L yRay`: since the `s + 1` distinct rays sum to `0`,
    they cannot all belong to the unimodular cone `σ`. -/
lemma bundleTotal_pos (L : SmoothPolytopeD F) {yRay : Fin (s + 1) → F.RayIdx}
    (hinj : Function.Injective yRay) (hsum : ∑ i : Fin (s + 1), F.ray (yRay i) = 0) :
    1 ≤ bundleTotal L yRay := by
  obtain ⟨σ⟩ := F.coneNonempty
  have hpos : ∃ i : Fin (s + 1), 0 < D L (yRay i) (L.vertex σ) := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i : Fin (s + 1), D L (yRay i) (L.vertex σ) = 0 := fun i =>
      le_antisymm (hall i) (InP.vert L σ (yRay i))
    have hex : ∀ i : Fin (s + 1), ∃ j : Fin d, F.coneRays σ j = yRay i :=
      fun i => exists_coneRay_of_D_eq_zero' (hzero i)
    choose idx hidx using hex
    have hidx_inj : Function.Injective idx := fun i₁ i₂ h =>
      hinj ((hidx i₁).symm.trans ((congrArg (F.coneRays σ) h).trans (hidx i₂)))
    have hpair0 : ∑ i : Fin (s + 1), intPairing (F.ray (yRay i)) (F.edgeStep σ (idx 0)) = 0 := by
      unfold intPairing
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_mul]
      have hk := congrFun hsum k
      simp only [Finset.sum_apply, Pi.zero_apply] at hk
      rw [hk, zero_mul]
    have hpair1 : ∑ i : Fin (s + 1), intPairing (F.ray (yRay i)) (F.edgeStep σ (idx 0)) = -1 := by
      have hterm : ∀ i : Fin (s + 1),
          intPairing (F.ray (yRay i)) (F.edgeStep σ (idx 0)) = if i = 0 then -1 else 0 := by
        intro i
        rw [← hidx i, F.intPairing_coneRay_edgeStep]
        by_cases hi : i = 0
        · subst hi; simp
        · have hne : idx i ≠ idx 0 := fun h => hi (hidx_inj h)
          simp [hi, hne]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp
    omega
  obtain ⟨i, hi⟩ := hpos
  have hle : D L (yRay i) (L.vertex σ) ≤ ∑ k : Fin (s + 1), D L (yRay k) (L.vertex σ) :=
    Finset.single_le_sum (fun k _ => InP.vert L σ (yRay k)) (Finset.mem_univ i)
  rw [sum_D_bundle L hsum] at hle
  omega

/-- Common-fan transfer of `IsBundleSimplex` from `P` to any `Q : SmoothPolytopeD F`. -/
lemma IsBundleSimplex.transfer {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (Q : SmoothPolytopeD F) :
    IsBundleSimplex Q yRay where
  ray_inj := hP.ray_inj
  ray_sum := hP.ray_sum
  vertex_pure σ := by
    obtain ⟨lab, hlab⟩ := hP.vertex_pure σ
    exact ⟨lab, fun i hi => tight_transfer (hlab i hi) Q⟩

/-- The pure label of a vertex `σ` is uniquely determined and carries the full mass `bundleTotal`. -/
lemma IsBundleSimplex.vertex_lab_val {L : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hL : IsBundleSimplex L yRay) {σ : F.ConeIdx} {lab : Fin (s + 1)}
    (hlab : ∀ i : Fin (s + 1), i ≠ lab → D L (yRay i) (L.vertex σ) = 0) :
    D L (yRay lab) (L.vertex σ) = bundleTotal L yRay := by
  have hsum := sum_D_bundle L hL.ray_sum (L.vertex σ)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lab)] at hsum
  have hrest : ∑ i ∈ Finset.univ.erase lab, D L (yRay i) (L.vertex σ) = 0 :=
    Finset.sum_eq_zero fun i hi => hlab i (Finset.mem_erase.mp hi).1
  linarith

/-- Every label `i : Fin (s + 1)` is automatically represented by a vertex of `L`. -/
lemma IsBundleSimplex.label_represented {L : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hL : IsBundleSimplex L yRay) (i : Fin (s + 1)) :
    ∃ σ : F.ConeIdx, ∀ j : Fin (s + 1), j ≠ i → D L (yRay j) (L.vertex σ) = 0 := by
  obtain ⟨τ, k, hk⟩ := F.ray_in_cone (yRay i)
  let σ := F.adj τ k
  obtain ⟨lab, hlab⟩ := hL.vertex_pure σ
  have hi_pos : 1 ≤ D L (yRay i) (L.vertex σ) := by
    rw [← hk]; exact L.edgeLength_pos τ k
  have hli : lab = i := by
    by_contra hne
    have h0 := hlab i (Ne.symm hne)
    omega
  subst hli
  exact ⟨σ, hlab⟩

/-- Cones belonging to the base face `B_0 = {y_1 = ... = y_s = 0}`. -/
abbrev BaseCone (P : SmoothPolytopeD F) (yRay : Fin (s + 1) → F.RayIdx) : Type :=
  {σ : F.ConeIdx // ∀ i : Fin s, D P (yRay i.succ) (P.vertex σ) = 0}

lemma baseCone_nonempty {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) : Nonempty (BaseCone P yRay) := by
  obtain ⟨σ, hσ⟩ := hP.label_represented 0
  exact ⟨⟨σ, fun i => hσ i.succ (Fin.succ_ne_zero i)⟩⟩

/-- Slot in cone `σ ∈ B_0` holding ray `yRay i.succ` (`i : Fin s`). -/
def baseMassIdx {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (_hP : IsBundleSimplex P yRay) (σ : BaseCone P yRay) (i : Fin s) : Fin d :=
  Classical.choose (exists_coneRay_of_D_eq_zero' (σ.2 i))

lemma coneRays_baseMassIdx {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ : BaseCone P yRay) (i : Fin s) :
    F.coneRays σ.1 (baseMassIdx hP σ i) = yRay i.succ :=
  Classical.choose_spec (exists_coneRay_of_D_eq_zero' (σ.2 i))

lemma baseMassIdx_injective {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ : BaseCone P yRay) :
    Function.Injective (baseMassIdx hP σ) := by
  intro i₁ i₂ h
  have h1 : yRay i₁.succ = yRay i₂.succ := by
    rw [← coneRays_baseMassIdx hP σ i₁, ← coneRays_baseMassIdx hP σ i₂, h]
  exact Fin.succ_injective _ (hP.ray_inj h1)

/-- Pure fan-invariant connecting primitive step `g_i(σ)` from `B_0` to `B_{i+1}` at `σ ∈ B_0`. -/
def bundleStep {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ : BaseCone P yRay) (i : Fin s) : Fin d → ℤ :=
  F.edgeStep σ.1 (baseMassIdx hP σ i)

/-- Every connecting edge from `B_0` to `B_{i+1}` on ANY polytope `L` on `F` has length
    `bundleTotal L yRay`. -/
lemma bundleEdgeLength_eq {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) (σ : BaseCone P yRay) (i : Fin s) :
    L.edgeLength σ.1 (baseMassIdx hP σ i) = bundleTotal L yRay := by
  have hL := hP.transfer L
  set τ := F.adj σ.1 (baseMassIdx hP σ i)
  obtain ⟨lab, hlab⟩ := hL.vertex_pure τ
  have hi_pos : 1 ≤ D L (yRay i.succ) (L.vertex τ) := by
    rw [← coneRays_baseMassIdx hP σ i]
    exact L.edgeLength_pos σ.1 (baseMassIdx hP σ i)
  have hli : lab = i.succ := by
    by_contra hne
    have h0 := hlab i.succ (Ne.symm hne)
    omega
  subst hli
  have hval := hL.vertex_lab_val hlab
  have hlen : L.edgeLength σ.1 (baseMassIdx hP σ i) = D L (yRay i.succ) (L.vertex τ) := by
    unfold SmoothPolytopeD.edgeLength D
    rw [coneRays_baseMassIdx hP σ i]
  rw [hlen, hval]

/-- Shifted real fiber vertex `v_σ(L, y) = L.vertex σ + ∑_{i=1}^s y_i g_i(σ)`. -/
def bundleVertR {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) (y : Fin (s + 1) → ℝ)
    (σ : BaseCone P yRay) : Fin d → ℝ :=
  toReal (L.vertex σ.1) + ∑ i : Fin s, y i.succ • toReal (bundleStep hP σ i)

/-- Shifted integer fiber vertex `v_σ(L, y) = L.vertex σ + ∑_{i=1}^s y_i g_i(σ)`. -/
def bundleVert {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) (y : Fin (s + 1) → ℤ)
    (σ : BaseCone P yRay) : Fin d → ℤ :=
  L.vertex σ.1 + ∑ i : Fin s, y i.succ • bundleStep hP σ i

lemma toReal_bundleVert {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) (y : Fin (s + 1) → ℤ)
    (σ : BaseCone P yRay) :
    toReal (bundleVert hP L y σ) = bundleVertR hP L (toReal y) σ := by
  unfold bundleVert bundleVertR
  rw [toReal_add, toReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => toReal_smul _ _

lemma bundleVert_add {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (Q : SmoothPolytopeD F) (a b : Fin (s + 1) → ℤ)
    (σ : BaseCone P yRay) :
    bundleVert hP P a σ + bundleVert hP Q b σ = bundleVert hP (P.add Q) (a + b) σ := by
  unfold bundleVert SmoothPolytopeD.add
  have hsum : (∑ i : Fin s, a i.succ • bundleStep hP σ i) +
      (∑ i : Fin s, b i.succ • bundleStep hP σ i)
      = ∑ i : Fin s, (a i.succ + b i.succ) • bundleStep hP σ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  calc P.vertex σ.1 + (∑ i : Fin s, a i.succ • bundleStep hP σ i) +
        (Q.vertex σ.1 + ∑ i : Fin s, b i.succ • bundleStep hP σ i)
      = (P.vertex σ.1 + Q.vertex σ.1) +
        ((∑ i : Fin s, a i.succ • bundleStep hP σ i) +
          ∑ i : Fin s, b i.succ • bundleStep hP σ i) := by abel
    _ = (P.vertex σ.1 + Q.vertex σ.1) + ∑ i : Fin s, (a + b) i.succ • bundleStep hP σ i := by
        rw [hsum]; rfl

lemma bundleVertR_add {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (Q : SmoothPolytopeD F) (a b : Fin (s + 1) → ℝ)
    (σ : BaseCone P yRay) :
    bundleVertR hP P a σ + bundleVertR hP Q b σ = bundleVertR hP (P.add Q) (a + b) σ := by
  unfold bundleVertR SmoothPolytopeD.add
  rw [toReal_add]
  have hsum : (∑ i : Fin s, a i.succ • toReal (bundleStep hP σ i)) +
      (∑ i : Fin s, b i.succ • toReal (bundleStep hP σ i))
      = ∑ i : Fin s, (a i.succ + b i.succ) • toReal (bundleStep hP σ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  calc toReal (P.vertex σ.1) + (∑ i : Fin s, a i.succ • toReal (bundleStep hP σ i)) +
        (toReal (Q.vertex σ.1) + ∑ i : Fin s, b i.succ • toReal (bundleStep hP σ i))
      = (toReal (P.vertex σ.1) + toReal (Q.vertex σ.1)) +
        ((∑ i : Fin s, a i.succ • toReal (bundleStep hP σ i)) +
          ∑ i : Fin s, b i.succ • toReal (bundleStep hP σ i)) := by abel
    _ = (toReal (P.vertex σ.1) + toReal (Q.vertex σ.1)) +
          ∑ i : Fin s, (a + b) i.succ • toReal (bundleStep hP σ i) := by
        rw [hsum]; rfl

/-- The fiber of `L` over mass vector `y : Fin (s + 1) → ℝ`. -/
def bundleFiber (L : SmoothPolytopeD F) (yRay : Fin (s + 1) → F.RayIdx)
    (y : Fin (s + 1) → ℝ) : Set (Fin d → ℝ) :=
  {x ∈ L.toSet | ∀ i : Fin (s + 1), DR L (yRay i) x = y i}

lemma bundleFiber_convex (L : SmoothPolytopeD F) (yRay : Fin (s + 1) → F.RayIdx)
    (y : Fin (s + 1) → ℝ) : Convex ℝ (bundleFiber L yRay y) := by
  rintro x ⟨hxL, hxy⟩ z ⟨hzL, hzy⟩ a b ha hb hab
  refine ⟨L.convex_toSet hxL hzL ha hb hab, fun i => ?_⟩
  unfold DR at hxy hzy ⊢
  rw [pairing_add_right, pairing_smul_right, pairing_smul_right]
  have hpx : pairing (toReal (F.ray (yRay i))) x = (L.h (yRay i) : ℝ) - y i := by linarith [hxy i]
  have hpz : pairing (toReal (F.ray (yRay i))) z = (L.h (yRay i) : ℝ) - y i := by linarith [hzy i]
  rw [hpx, hpz, ← add_mul, hab, one_mul]
  ring

lemma DR_bundleVertR_coneRay {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) (y : Fin (s + 1) → ℝ)
    (σ : BaseCone P yRay) (l : Fin d) :
    DR L (F.coneRays σ.1 l) (bundleVertR hP L y σ)
      = ∑ i : Fin s, if l = baseMassIdx hP σ i then y i.succ else 0 := by
  unfold bundleVertR bundleStep DR
  rw [pairing_add_right, pairing_toReal, L.vertex_tight σ.1 l, pairing_sum_right]
  have hsum : ∑ i : Fin s, pairing (toReal (F.ray (F.coneRays σ.1 l)))
        (y i.succ • toReal (F.edgeStep σ.1 (baseMassIdx hP σ i)))
      = -(∑ i : Fin s, if l = baseMassIdx hP σ i then y i.succ else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep]
    split_ifs <;> simp
  rw [hsum]; ring

lemma bundleVertR_mem {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) {y : Fin (s + 1) → ℝ}
    (hy0 : ∀ i : Fin (s + 1), 0 ≤ y i)
    (hysum : ∑ i : Fin (s + 1), y i = (bundleTotal L yRay : ℝ))
    (σ : BaseCone P yRay) :
    bundleVertR hP L y σ ∈ bundleFiber L yRay y := by
  set A : ℝ := (bundleTotal L yRay : ℝ)
  have hA_pos : 0 < A := by
    have h1 := bundleTotal_pos L hP.ray_inj hP.ray_sum
    have h1r : (1 : ℝ) ≤ (bundleTotal L yRay : ℝ) := by exact_mod_cast h1
    dsimp only [A]; linarith
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  let w : Fin (s + 1) → ℝ := fun i => y i / A
  let pts : Fin (s + 1) → Fin d → ℝ :=
    Fin.cases (toReal (L.vertex σ.1))
      (fun i => toReal (L.vertex (F.adj σ.1 (baseMassIdx hP σ i))))
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin (s + 1))), 0 ≤ w i :=
    fun i _ => div_nonneg (hy0 i) (le_of_lt hA_pos)
  have hw1 : ∑ i : Fin (s + 1), w i = 1 := by
    dsimp only [w]; rw [← Finset.sum_div, hysum, div_self hA_ne]
  have hpts_mem : ∀ i ∈ (Finset.univ : Finset (Fin (s + 1))), pts i ∈ L.toSet := fun i _ => by
    cases i using Fin.cases with
    | zero => exact L.vertex_mem σ.1
    | succ j => exact L.vertex_mem (F.adj σ.1 (baseMassIdx hP σ j))
  have hcomb : bundleVertR hP L y σ = ∑ i : Fin (s + 1), w i • pts i := by
    rw [Fin.sum_univ_succ]
    have hsucc : ∑ i : Fin s, w i.succ • pts i.succ
        = (∑ i : Fin s, w i.succ) • toReal (L.vertex σ.1)
          + ∑ i : Fin s, y i.succ • toReal (bundleStep hP σ i) := by
      have hterm : ∀ i : Fin s, w i.succ • pts i.succ
          = w i.succ • toReal (L.vertex σ.1) + y i.succ • toReal (bundleStep hP σ i) := by
        intro i
        simp only [pts, Fin.cases_succ]
        rw [L.vertex_adj_eq σ.1 (baseMassIdx hP σ i), bundleEdgeLength_eq hP L σ i,
          toReal_add, toReal_smul, smul_add, smul_smul]
        congr 1
        dsimp only [w, A, bundleStep]
        rw [div_mul_cancel₀ _ hA_ne]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hsucc, ← add_assoc]
    have hw0_eq : w 0 • pts 0 + (∑ i : Fin s, w i.succ) • toReal (L.vertex σ.1)
        = (w 0 + ∑ i : Fin s, w i.succ) • toReal (L.vertex σ.1) := by
      simp only [pts, Fin.cases_zero, add_smul]
    rw [hw0_eq]
    have hw_eq : w 0 + ∑ i : Fin s, w i.succ = 1 := by
      rw [← Fin.sum_univ_succ]; exact hw1
    rw [hw_eq, one_smul]
    rfl
  have hmemL : bundleVertR hP L y σ ∈ L.toSet := by
    rw [hcomb]; exact L.convex_toSet.sum_mem hw0 hw1 hpts_mem
  refine ⟨hmemL, fun i => ?_⟩
  cases i using Fin.cases with
  | succ j =>
    rw [← coneRays_baseMassIdx hP σ j, DR_bundleVertR_coneRay]
    have hterm : ∀ k : Fin s,
        (if baseMassIdx hP σ j = baseMassIdx hP σ k then y k.succ else 0)
          = if k = j then y j.succ else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : baseMassIdx hP σ j ≠ baseMassIdx hP σ k :=
          fun h => hkj (baseMassIdx_injective hP σ h).symm
        simp [hkj, hne]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp
  | zero =>
    have hsum_all := sum_DR_bundle L hP.ray_sum (bundleVertR hP L y σ)
    rw [Fin.sum_univ_succ] at hsum_all hysum
    have hrest : ∑ j : Fin s, DR L (yRay j.succ) (bundleVertR hP L y σ) = ∑ j : Fin s, y j.succ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← coneRays_baseMassIdx hP σ j, DR_bundleVertR_coneRay]
      have hterm : ∀ k : Fin s,
          (if baseMassIdx hP σ j = baseMassIdx hP σ k then y k.succ else 0)
            = if k = j then y j.succ else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : baseMassIdx hP σ j ≠ baseMassIdx hP σ k :=
            fun h => hkj (baseMassIdx_injective hP σ h).symm
          simp [hkj, hne]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      simp
    linarith

/-- Support-functional maximization on `bundleFiber L yRay y`: every linear functional `w`
    on `ℝ^d` is maximized over `bundleFiber L yRay y` at some shifted vertex `bundleVertR hP L y σ`. -/
lemma bundleFiber_support {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) {y : Fin (s + 1) → ℝ}
    {x : Fin d → ℝ} (hx : x ∈ bundleFiber L yRay y) (w : Fin d → ℝ) :
    ∃ σ : BaseCone P yRay, pairing w x ≤ pairing w (bundleVertR hP L y σ) := by
  obtain ⟨σ₀⟩ := baseCone_nonempty hP
  let M : ℝ := 1 + ∑ ρ : F.ConeIdx, |pairing w (toReal (P.vertex σ₀.1) - toReal (P.vertex ρ))|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ ρ : F.ConeIdx, |pairing w (toReal (P.vertex σ₀.1) - toReal (P.vertex ρ))| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M]; linarith
  let W : Fin d → ℝ := M • (∑ i : Fin s, toReal (F.ray (yRay i.succ))) + w
  obtain ⟨σ, c, hc_nonneg, hW_eq⟩ := F.complete W
  have hσ_base : ∀ i : Fin s, D P (yRay i.succ) (P.vertex σ) = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₀, hj₀_ne⟩ := hnot
    have hj₀_pos : 1 ≤ D P (yRay j₀.succ) (P.vertex σ) := by
      have := InP.vert P σ (yRay j₀.succ); omega
    have hle0 : pairing W (toReal (P.vertex σ₀.1) - toReal (P.vertex σ)) ≤ 0 := by
      rw [hW_eq, pairing_sum_left]
      refine Finset.sum_nonpos fun l _ => ?_
      rw [pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ l]
      have hle : (intPairing (F.ray (F.coneRays σ l)) (P.vertex σ₀.1) : ℝ)
          ≤ (P.h (F.coneRays σ l) : ℝ) := by exact_mod_cast P.vertex_le σ₀.1 (F.coneRays σ l)
      exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg l) (by linarith)
    have hgt0 : 0 < pairing W (toReal (P.vertex σ₀.1) - toReal (P.vertex σ)) := by
      dsimp only [W]
      rw [pairing_add_left, pairing_smul_left, pairing_sum_left]
      have hsum_ge : (1 : ℝ) ≤ ∑ i : Fin s,
          pairing (toReal (F.ray (yRay i.succ))) (toReal (P.vertex σ₀.1) - toReal (P.vertex σ)) := by
        have hterm : ∀ i : Fin s,
            pairing (toReal (F.ray (yRay i.succ))) (toReal (P.vertex σ₀.1) - toReal (P.vertex σ))
              = (D P (yRay i.succ) (P.vertex σ) : ℝ) := by
          intro i
          rw [pairing_sub_right, pairing_toReal, pairing_toReal]
          have h0 : intPairing (F.ray (yRay i.succ)) (P.vertex σ₀.1) = P.h (yRay i.succ) := by
            have := σ₀.2 i; unfold D at this; omega
          rw [h0]
          unfold D; push_cast; ring
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        have hsingle := Finset.single_le_sum (s := Finset.univ)
          (f := fun i : Fin s => (D P (yRay i.succ) (P.vertex σ) : ℝ))
          (fun i _ => by exact_mod_cast InP.vert P σ (yRay i.succ)) (Finset.mem_univ j₀)
        have hj₀_r : (1 : ℝ) ≤ (D P (yRay j₀.succ) (P.vertex σ) : ℝ) := by exact_mod_cast hj₀_pos
        linarith
      have habs_le : |pairing w (toReal (P.vertex σ₀.1) - toReal (P.vertex σ))| ≤ M - 1 := by
        have hle_sum := Finset.single_le_sum
          (f := fun ρ : F.ConeIdx => |pairing w (toReal (P.vertex σ₀.1) - toReal (P.vertex ρ))|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
        dsimp only [M]; linarith
      have hneg_le := neg_abs_le (pairing w (toReal (P.vertex σ₀.1) - toReal (P.vertex σ)))
      nlinarith
    linarith
  let σb : BaseCone P yRay := ⟨σ, hσ_base⟩
  have hW_le : pairing W x ≤ pairing W (bundleVertR hP L y σb) := by
    rw [hW_eq, pairing_sum_left, pairing_sum_left]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [pairing_smul_left, pairing_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (hc_nonneg l)
    by_cases hmass : ∃ i : Fin s, l = baseMassIdx hP σb i
    · obtain ⟨i, rfl⟩ := hmass
      have hx_eq : pairing (toReal (F.ray (F.coneRays σ (baseMassIdx hP σb i)))) x
          = (L.h (yRay i.succ) : ℝ) - y i.succ := by
        have := hx.2 i.succ
        rw [coneRays_baseMassIdx hP σb i]
        unfold DR at this; linarith
      have hv_eq : DR L (F.coneRays σ (baseMassIdx hP σb i)) (bundleVertR hP L y σb) = y i.succ := by
        rw [DR_bundleVertR_coneRay hP L y σb (baseMassIdx hP σb i)]
        have hterm : ∀ k : Fin s,
            (if baseMassIdx hP σb i = baseMassIdx hP σb k then y k.succ else 0)
              = if k = i then y i.succ else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp
          · have hne : baseMassIdx hP σb i ≠ baseMassIdx hP σb k :=
              fun h => hki (baseMassIdx_injective hP σb h).symm
            simp [hki, hne]
        rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
      have hv_pair : pairing (toReal (F.ray (F.coneRays σ (baseMassIdx hP σb i)))) (bundleVertR hP L y σb)
          = (L.h (yRay i.succ) : ℝ) - y i.succ := by
        rw [coneRays_baseMassIdx hP σb i] at hv_eq ⊢
        unfold DR at hv_eq; linarith
      linarith
    · push Not at hmass
      have hv_zero : DR L (F.coneRays σ l) (bundleVertR hP L y σb) = 0 := by
        rw [DR_bundleVertR_coneRay hP L y σb l]
        exact Finset.sum_eq_zero fun i _ => by simp [hmass i]
      have hv_pair : pairing (toReal (F.ray (F.coneRays σ l))) (bundleVertR hP L y σb)
          = (L.h (F.coneRays σ l) : ℝ) := by
        unfold DR at hv_zero; linarith
      rw [hv_pair]
      exact hx.1 (F.coneRays σ l)
  -- Cancel the `M • ∑ yRay i.succ` term, which agrees on `x` and `bundleVertR hP L y σb`.
  have hcancel : pairing (∑ i : Fin s, toReal (F.ray (yRay i.succ))) x
      = pairing (∑ i : Fin s, toReal (F.ray (yRay i.succ))) (bundleVertR hP L y σb) := by
    rw [pairing_sum_left, pairing_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx_i := hx.2 i.succ
    have hv_i : DR L (yRay i.succ) (bundleVertR hP L y σb) = y i.succ := by
      rw [← coneRays_baseMassIdx hP σb i, DR_bundleVertR_coneRay]
      have hterm : ∀ k : Fin s,
          (if baseMassIdx hP σb i = baseMassIdx hP σb k then y k.succ else 0)
            = if k = i then y i.succ else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp
        · have hne : baseMassIdx hP σb i ≠ baseMassIdx hP σb k :=
            fun h => hki (baseMassIdx_injective hP σb h).symm
          simp [hki, hne]
      rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
    unfold DR at hx_i hv_i
    linarith
  dsimp only [W] at hW_le
  rw [pairing_add_left, pairing_add_left, pairing_smul_left, pairing_smul_left, hcancel] at hW_le
  exact ⟨σb, by linarith⟩

/-- **Exact fiber convex hull (Lemma `bundle`, Sec. 3.3):**
    For every nonnegative mass vector `y` of total `bundleTotal L yRay`,
    `bundleFiber L yRay y = convexHull ℝ (Set.range (bundleVertR hP L y))`. -/
theorem bundleFiber_eq_convexHull {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (L : SmoothPolytopeD F) {y : Fin (s + 1) → ℝ}
    (hy0 : ∀ i : Fin (s + 1), 0 ≤ y i)
    (hysum : ∑ i : Fin (s + 1), y i = (bundleTotal L yRay : ℝ)) :
    bundleFiber L yRay y = convexHull ℝ (Set.range (bundleVertR hP L y)) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (bundleFiber_convex L yRay y))
  · intro z hz
    by_contra hnot
    have hcomp := (Set.finite_range (bundleVertR hP L y)).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f, u, hfu, hfz⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) hcomp.isClosed hnot
    let w : Fin d → ℝ := fun k => f (Pi.single k 1)
    have hf_eq : ∀ x : Fin d → ℝ, f x = pairing w x := by
      intro x
      have hx : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
    obtain ⟨σ, hσ⟩ := bundleFiber_support hP L hz w
    have hc := hfu (bundleVertR hP L y σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
    rw [hf_eq] at hc hfz
    exact (not_lt_of_ge hσ) (lt_trans hc hfz)
  · rintro _ ⟨σ, rfl⟩
    exact bundleVertR_mem hP L hy0 hysum σ

/-- **Minkowski additivity of bundle fibers (Lemma `bundle`, Sec. 3.3):**
    Because the connecting primitive steps `bundleStep hP σ i` are identical on `P` and `Q`,
    `bundleFiber P yRay a + bundleFiber Q yRay b = bundleFiber (P.add Q) yRay (a + b)`
    (in particular, `P_a + Q_b` depends only on `a + b`!). -/
theorem bundleFiber_add {P Q : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) {a b : Fin (s + 1) → ℝ}
    (ha0 : ∀ i : Fin (s + 1), 0 ≤ a i) (hasum : ∑ i : Fin (s + 1), a i = (bundleTotal P yRay : ℝ))
    (hb0 : ∀ i : Fin (s + 1), 0 ≤ b i) (hbsum : ∑ i : Fin (s + 1), b i = (bundleTotal Q yRay : ℝ)) :
    bundleFiber (P.add Q) yRay (a + b) = bundleFiber P yRay a + bundleFiber Q yRay b := by
  have hab0 : ∀ i : Fin (s + 1), 0 ≤ (a + b) i := fun i => add_nonneg (ha0 i) (hb0 i)
  have habsum : ∑ i : Fin (s + 1), (a + b) i = (bundleTotal (P.add Q) yRay : ℝ) := by
    rw [bundleTotal_add, Int.cast_add]
    change ∑ i, (a i + b i) = _
    rw [Finset.sum_add_distrib, hasum, hbsum]
  apply Set.Subset.antisymm
  · rw [bundleFiber_eq_convexHull hP (P.add Q) hab0 habsum]
    refine convexHull_min ?_ ((bundleFiber_convex P yRay a).add (bundleFiber_convex Q yRay b))
    rintro _ ⟨σ, rfl⟩
    exact ⟨bundleVertR hP P a σ, bundleVertR_mem hP P ha0 hasum σ,
      bundleVertR hP Q b σ, bundleVertR_mem hP Q hb0 hbsum σ,
      bundleVertR_add hP Q a b σ⟩
  · rintro _ ⟨x, ⟨hxP, hxa⟩, y, ⟨hyQ, hyb⟩, rfl⟩
    refine ⟨?_, fun i => ?_⟩
    · intro r
      rw [pairing_add_right]
      simp only [SmoothPolytopeD.add, Int.cast_add]
      exact add_le_add (hxP r) (hyQ r)
    · unfold DR SmoothPolytopeD.add
      rw [Int.cast_add, pairing_add_right]
      have hx' := hxa i; have hy' := hyb i
      unfold DR at hx' hy'
      change ((P.h (yRay i) : ℝ) + (Q.h (yRay i) : ℝ)) - _ = a i + b i
      linarith

/-! #### Kernel Lattice Coordinates and General `bundle_simplex_split` -/

private lemma bundle_s_le_d {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) : s ≤ d := by
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ (baseMassIdx_injective hP σ₀)

private def bundleKerEquiv {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) :
    {l : Fin d // l ∈ Finset.univ \ Finset.univ.image (baseMassIdx hP σ₀)} ≃ Fin (d - s) :=
  Finset.equivFinOfCardEq <| by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (baseMassIdx_injective hP σ₀), Finset.card_univ,
      Fintype.card_fin]

/-- Enumeration of the `d - s` non-mass (kernel) ray indices of base cone `σ₀ ∈ B_0`. -/
def bundleKerIdx {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) : Fin (d - s) → Fin d :=
  fun m => ((bundleKerEquiv hP σ₀).symm m).1

lemma bundleKerIdx_ne_mass {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (m : Fin (d - s)) (i : Fin s) :
    bundleKerIdx hP σ₀ m ≠ baseMassIdx hP σ₀ i := by
  have hmem := ((bundleKerEquiv hP σ₀).symm m).2
  intro heq
  have hnot := (Finset.mem_sdiff.mp hmem).2
  exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)

lemma bundleKerIdx_injective {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) :
    Function.Injective (bundleKerIdx hP σ₀) := by
  intro m₁ m₂ h
  exact (bundleKerEquiv hP σ₀).symm.injective (Subtype.ext h)

private lemma sum_univ_bundle_split {M : Type*} [AddCommMonoid M]
    {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (f : Fin d → M) :
    ∑ l : Fin d, f l =
      (∑ i : Fin s, f (baseMassIdx hP σ₀ i)) + (∑ m : Fin (d - s), f (bundleKerIdx hP σ₀ m)) := by
  let massSet : Finset (Fin d) := Finset.univ.image (baseMassIdx hP σ₀)
  have hsplit : ∑ l : Fin d, f l = (∑ l ∈ massSet, f l) + (∑ l ∈ Finset.univ \ massSet, f l) := by
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ massSet)).symm
  rw [hsplit]
  congr 1
  · exact Finset.sum_image fun _ _ _ _ h => baseMassIdx_injective hP σ₀ h
  · have h1 : ∑ l ∈ Finset.univ \ massSet, f l = ∑ x : {l // l ∈ Finset.univ \ massSet}, f x.1 :=
      (Finset.sum_coe_sort (Finset.univ \ massSet) f).symm
    rw [h1]
    exact (Equiv.sum_comp (bundleKerEquiv hP σ₀).symm (fun x => f x.1)).symm

/-- Lift an integer kernel coordinate `u : Fin (d - s) → ℤ` into the fiber of `L` over `y`. -/
def bundleKerLift {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    (y : Fin (s + 1) → ℤ) (u : Fin (d - s) → ℤ) : Fin d → ℤ :=
  bundleVert hP L y σ₀ + ∑ m : Fin (d - s), u m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)

/-- Lift a real kernel coordinate `u : Fin (d - s) → ℝ` into the fiber of `L` over `y`. -/
def bundleKerLiftR {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    (y : Fin (s + 1) → ℤ) (u : Fin (d - s) → ℝ) : Fin d → ℝ :=
  toReal (bundleVert hP L y σ₀) + ∑ m : Fin (d - s), u m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))

/-- Project an integer point `p ∈ ℤ^d` to its `d - s` kernel coordinates at `σ₀`. -/
def bundleKerProj {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    (p : Fin d → ℤ) : Fin (d - s) → ℤ :=
  fun m => D L (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ m)) p

/-- Project a real point `x ∈ ℝ^d` to its `d - s` kernel coordinates at `σ₀`. -/
def bundleKerProjR {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    (x : Fin d → ℝ) : Fin (d - s) → ℝ :=
  fun m => DR L (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ m)) x

/-- The fiber of `L` over integral mass vector `y`, pulled back to kernel coordinates `ℝ^{d-s}`. -/
def bundleFiberKer {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    (y : Fin (s + 1) → ℤ) : Set (Fin (d - s) → ℝ) :=
  {u | bundleKerLiftR hP σ₀ L y u ∈ L.toSet}

lemma toReal_bundleKerLift {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    (y : Fin (s + 1) → ℤ) (u : Fin (d - s) → ℤ) :
    toReal (bundleKerLift hP σ₀ L y u) = bundleKerLiftR hP σ₀ L y (toReal u) := by
  unfold bundleKerLift bundleKerLiftR
  rw [toReal_add, toReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => toReal_smul _ _

lemma bundleKerLift_add {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (Q : SmoothPolytopeD F)
    (a b : Fin (s + 1) → ℤ) (u v : Fin (d - s) → ℤ) :
    bundleKerLift hP σ₀ P a u + bundleKerLift hP σ₀ Q b v
      = bundleKerLift hP σ₀ (P.add Q) (a + b) (u + v) := by
  unfold bundleKerLift
  have hsum : (∑ m : Fin (d - s), u m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)) +
      (∑ m : Fin (d - s), v m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))
      = ∑ m : Fin (d - s), (u + v) m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => (add_smul _ _ _).symm
  calc bundleVert hP P a σ₀ + (∑ m, u m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)) +
        (bundleVert hP Q b σ₀ + ∑ m, v m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))
      = (bundleVert hP P a σ₀ + bundleVert hP Q b σ₀) +
        ((∑ m, u m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)) +
          ∑ m, v m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)) := by abel
    _ = bundleVert hP (P.add Q) (a + b) σ₀ +
          ∑ m, (u + v) m • F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m) := by
        rw [bundleVert_add, hsum]

lemma bundleKerLiftR_add {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (Q : SmoothPolytopeD F)
    (a b : Fin (s + 1) → ℤ) (u v : Fin (d - s) → ℝ) :
    bundleKerLiftR hP σ₀ P a u + bundleKerLiftR hP σ₀ Q b v
      = bundleKerLiftR hP σ₀ (P.add Q) (a + b) (u + v) := by
  unfold bundleKerLiftR
  have hv : toReal (bundleVert hP P a σ₀) + toReal (bundleVert hP Q b σ₀)
      = toReal (bundleVert hP (P.add Q) (a + b) σ₀) := by
    rw [← toReal_add, bundleVert_add]
  have hsum : (∑ m : Fin (d - s), u m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))) +
      (∑ m : Fin (d - s), v m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)))
      = ∑ m : Fin (d - s), (u + v) m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => (add_smul _ _ _).symm
  calc toReal (bundleVert hP P a σ₀) + (∑ m, u m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))) +
        (toReal (bundleVert hP Q b σ₀) + ∑ m, v m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)))
      = (toReal (bundleVert hP P a σ₀) + toReal (bundleVert hP Q b σ₀)) +
        ((∑ m, u m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))) +
          ∑ m, v m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))) := by abel
    _ = toReal (bundleVert hP (P.add Q) (a + b) σ₀) +
          ∑ m, (u + v) m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m)) := by
        rw [hv, hsum]

lemma bundleKerLift_proj {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    {y : Fin (s + 1) → ℤ} {p : Fin d → ℤ}
    (hy : ∀ i : Fin s, D L (yRay i.succ) p = y i.succ) :
    bundleKerLift hP σ₀ L y (bundleKerProj hP σ₀ L p) = p := by
  have hc := chartPt_coords L σ₀.1 p
  unfold chartPt at hc
  rw [sum_univ_bundle_split hP σ₀] at hc
  unfold bundleKerLift bundleVert bundleStep bundleKerProj
  rw [add_assoc]
  have h1 : ∑ i : Fin s, y i.succ • F.edgeStep σ₀.1 (baseMassIdx hP σ₀ i)
      = ∑ i : Fin s, D L (F.coneRays σ₀.1 (baseMassIdx hP σ₀ i)) p •
          F.edgeStep σ₀.1 (baseMassIdx hP σ₀ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coneRays_baseMassIdx hP σ₀ i, hy i]
  rw [h1]
  exact hc

lemma bundleKerLiftR_projR {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    {y : Fin (s + 1) → ℤ} {x : Fin d → ℝ}
    (hy : ∀ i : Fin s, DR L (yRay i.succ) x = (y i.succ : ℝ)) :
    bundleKerLiftR hP σ₀ L y (bundleKerProjR hP σ₀ L x) = x := by
  have hc := chartPtR_coords' L σ₀.1 x
  unfold chartPtR at hc
  rw [sum_univ_bundle_split hP σ₀] at hc
  unfold bundleKerLiftR bundleVert bundleStep bundleKerProjR
  rw [toReal_add, toReal_sum, add_assoc]
  have h1 : ∑ i : Fin s, toReal (y i.succ • F.edgeStep σ₀.1 (baseMassIdx hP σ₀ i))
      = ∑ i : Fin s, DR L (F.coneRays σ₀.1 (baseMassIdx hP σ₀ i)) x •
          toReal (F.edgeStep σ₀.1 (baseMassIdx hP σ₀ i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toReal_smul, coneRays_baseMassIdx hP σ₀ i, hy i]
  rw [h1]
  exact hc

lemma DR_yRay_bundleKerLiftR {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    {y : Fin (s + 1) → ℤ} (hysum : ∑ i : Fin (s + 1), y i = bundleTotal L yRay)
    (u : Fin (d - s) → ℝ) (i : Fin (s + 1)) :
    DR L (yRay i) (bundleKerLiftR hP σ₀ L y u) = (y i : ℝ) := by
  have hsucc : ∀ j : Fin s, DR L (yRay j.succ) (bundleKerLiftR hP σ₀ L y u) = (y j.succ : ℝ) := by
    intro j
    rw [← coneRays_baseMassIdx hP σ₀ j]
    unfold bundleKerLiftR DR
    rw [pairing_add_right, pairing_sum_right]
    have hker0 : ∑ m : Fin (d - s), pairing (toReal (F.ray (F.coneRays σ₀.1 (baseMassIdx hP σ₀ j))))
        (u m • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m))) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep]
      have hne : baseMassIdx hP σ₀ j ≠ bundleKerIdx hP σ₀ m := (bundleKerIdx_ne_mass hP σ₀ m j).symm
      simp [hne]
    rw [hker0, add_zero]
    change DR L (F.coneRays σ₀.1 (baseMassIdx hP σ₀ j)) (toReal (bundleVert hP L y σ₀)) = (y j.succ : ℝ)
    rw [toReal_bundleVert, DR_bundleVertR_coneRay]
    have hterm : ∀ k : Fin s,
        (if baseMassIdx hP σ₀ j = baseMassIdx hP σ₀ k then toReal y k.succ else 0)
          = if k = j then (y j.succ : ℝ) else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [toReal]
      · have hne : baseMassIdx hP σ₀ j ≠ baseMassIdx hP σ₀ k :=
          fun h => hkj (baseMassIdx_injective hP σ₀ h).symm
        simp [hkj, hne]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp
  cases i using Fin.cases with
  | succ j => exact hsucc j
  | zero =>
    have hsum_all := sum_DR_bundle L hP.ray_sum (bundleKerLiftR hP σ₀ L y u)
    rw [Fin.sum_univ_succ] at hsum_all
    have hsum_r : ∑ k : Fin (s + 1), (y k : ℝ) = (bundleTotal L yRay : ℝ) := by exact_mod_cast hysum
    rw [Fin.sum_univ_succ] at hsum_r
    have hrest : ∑ j : Fin s, DR L (yRay j.succ) (bundleKerLiftR hP σ₀ L y u)
        = ∑ j : Fin s, (y j.succ : ℝ) := Finset.sum_congr rfl fun j _ => hsucc j
    linarith

lemma bundleKerProjR_liftR {P : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) (L : SmoothPolytopeD F)
    (y : Fin (s + 1) → ℤ) (u : Fin (d - s) → ℝ) :
    bundleKerProjR hP σ₀ L (bundleKerLiftR hP σ₀ L y u) = u := by
  ext m
  unfold bundleKerProjR bundleKerLiftR DR
  rw [pairing_add_right, pairing_sum_right]
  have hv0 : pairing (toReal (F.ray (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ m))))
      (toReal (bundleVert hP L y σ₀)) = (L.h (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ m)) : ℝ) := by
    have h : DR L (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ m)) (toReal (bundleVert hP L y σ₀)) = 0 := by
      rw [toReal_bundleVert, DR_bundleVertR_coneRay]
      exact Finset.sum_eq_zero fun i _ => by simp [bundleKerIdx_ne_mass hP σ₀ m i]
    unfold DR at h; linarith
  have hker : ∑ k : Fin (d - s), pairing (toReal (F.ray (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ m))))
      (u k • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ k))) = -u m := by
    have hterm : ∀ k : Fin (d - s),
        pairing (toReal (F.ray (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ m))))
          (u k • toReal (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ k)))
        = if k = m then -u m else 0 := by
      intro k
      rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : bundleKerIdx hP σ₀ m ≠ bundleKerIdx hP σ₀ k :=
          fun h => hkm (bundleKerIdx_injective hP σ₀ h).symm
        simp [hkm, hne]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp
  rw [hv0, hker]; ring

/-- Minkowski additivity in kernel coordinates `ℝ^{d-s}`:
    `bundleFiberKer (P.add Q) (a + b) = bundleFiberKer P a + bundleFiberKer Q b`. -/
theorem bundleFiberKer_add {P Q : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay) {a b : Fin (s + 1) → ℤ}
    (ha0 : ∀ i : Fin (s + 1), 0 ≤ a i) (hasum : ∑ i : Fin (s + 1), a i = bundleTotal P yRay)
    (hb0 : ∀ i : Fin (s + 1), 0 ≤ b i) (hbsum : ∑ i : Fin (s + 1), b i = bundleTotal Q yRay) :
    bundleFiberKer hP σ₀ (P.add Q) (a + b)
      = bundleFiberKer hP σ₀ P a + bundleFiberKer hP σ₀ Q b := by
  have hadd := bundleFiber_add hP (Q := Q) (a := toReal a) (b := toReal b)
    (fun i => by dsimp only [toReal]; exact_mod_cast ha0 i)
    (by simp only [toReal]; exact_mod_cast hasum)
    (fun i => by dsimp only [toReal]; exact_mod_cast hb0 i)
    (by simp only [toReal]; exact_mod_cast hbsum)
  have hab_real : toReal a + toReal b = toReal (a + b) := (toReal_add a b).symm
  rw [hab_real] at hadd
  have hab_sum : ∑ i : Fin (s + 1), (a + b) i = bundleTotal (P.add Q) yRay := by
    rw [bundleTotal_add]; change ∑ i, (a i + b i) = _
    rw [Finset.sum_add_distrib, hasum, hbsum]
  apply Set.Subset.antisymm
  · intro u hu
    have hx_mem : bundleKerLiftR hP σ₀ (P.add Q) (a + b) u ∈ bundleFiber (P.add Q) yRay (toReal (a + b)) :=
      ⟨hu, fun i => DR_yRay_bundleKerLiftR hP σ₀ (P.add Q) hab_sum u i⟩
    rw [hadd] at hx_mem
    rcases hx_mem with ⟨xP, hxP, xQ, hxQ, hsum_x⟩
    let uP := bundleKerProjR hP σ₀ P xP
    let uQ := bundleKerProjR hP σ₀ Q xQ
    have hliftP : bundleKerLiftR hP σ₀ P a uP = xP :=
      bundleKerLiftR_projR hP σ₀ P (fun i => hxP.2 i.succ)
    have hliftQ : bundleKerLiftR hP σ₀ Q b uQ = xQ :=
      bundleKerLiftR_projR hP σ₀ Q (fun i => hxQ.2 i.succ)
    refine ⟨uP, show bundleKerLiftR hP σ₀ P a uP ∈ P.toSet by rw [hliftP]; exact hxP.1,
      uQ, show bundleKerLiftR hP σ₀ Q b uQ ∈ Q.toSet by rw [hliftQ]; exact hxQ.1, ?_⟩
    have hlift_sum : bundleKerLiftR hP σ₀ (P.add Q) (a + b) (uP + uQ)
        = bundleKerLiftR hP σ₀ (P.add Q) (a + b) u := by
      rw [← bundleKerLiftR_add, hliftP, hliftQ]
      exact hsum_x
    have hproj := congrArg (bundleKerProjR hP σ₀ (P.add Q)) hlift_sum
    simpa [bundleKerProjR_liftR] using hproj
  · rintro _ ⟨uP, huP, uQ, huQ, rfl⟩
    change bundleKerLiftR hP σ₀ (P.add Q) (a + b) (uP + uQ) ∈ (P.add Q).toSet
    rw [← bundleKerLiftR_add]
    intro r
    rw [pairing_add_right]
    simp only [SmoothPolytopeD.add, Int.cast_add]
    exact add_le_add (huP r) (huQ r)

/-- **General Lemma `bundle` (`bundle_simplex_split`, Sec. 3.3):**
    Suppose `yRay : Fin (s + 1) → F.RayIdx` gives a bundle over `Δ_s` on `P`
    (`IsBundleSimplex P yRay`, automatically transferring to `Q` with matching connecting steps
    `g_i(σ)`). If lattice addition holds in the kernel dimension `d - s` for every pair of
    integral fibers `(bundleFiberKer P a, bundleFiberKer Q b)`, then **`Split P Q z`** holds
    for every `z ∈ (P + Q) ∩ ℤ^d`! -/
theorem bundle_simplex_split {P Q : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (σ₀ : BaseCone P yRay)
    (hker_add : ∀ (a b : Fin (s + 1) → ℤ),
      (∀ i, 0 ≤ a i) → (∑ i : Fin (s + 1), a i = bundleTotal P yRay) →
      (∀ i, 0 ≤ b i) → (∑ i : Fin (s + 1), b i = bundleTotal Q yRay) →
      ∀ u : Fin (d - s) → ℤ,
        toReal u ∈ bundleFiberKer hP σ₀ P a + bundleFiberKer hP σ₀ Q b →
        ∃ uP uQ : Fin (d - s) → ℤ,
          toReal uP ∈ bundleFiberKer hP σ₀ P a ∧
          toReal uQ ∈ bundleFiberKer hP σ₀ Q b ∧ uP + uQ = u)
    (z : Fin d → ℤ) (hz : InP (P.add Q) z) : Split P Q z := by
  let H : Fin (s + 1) → ℤ := fun i => D (P.add Q) (yRay i) z
  have hH0 : ∀ i ∈ (Finset.univ : Finset (Fin (s + 1))), 0 ≤ H i := fun i _ => hz (yRay i)
  have hHsum : ∑ i : Fin (s + 1), H i = bundleTotal P yRay + bundleTotal Q yRay := by
    rw [← bundleTotal_add]; exact sum_D_bundle (P.add Q) hP.ray_sum z
  have hAP0 : 0 ≤ bundleTotal P yRay := by linarith [bundleTotal_pos P hP.ray_inj hP.ray_sum]
  have hAQ0 : 0 ≤ bundleTotal Q yRay := by linarith [bundleTotal_pos Q hP.ray_inj hP.ray_sum]
  -- Step 1: Split target masses `H = a + b` integrally with `∑ a = A_P`, `∑ b = A_Q`.
  obtain ⟨a, ha_bd, hasum⟩ :=
    greedy_int_alloc Finset.univ H hH0 (bundleTotal P yRay) hAP0 (by linarith)
  let b : Fin (s + 1) → ℤ := fun i => H i - a i
  have ha0 : ∀ i, 0 ≤ a i := fun i => (ha_bd i (Finset.mem_univ i)).1
  have hb0 : ∀ i, 0 ≤ b i := fun i => by dsimp only [b]; linarith [(ha_bd i (Finset.mem_univ i)).2]
  have hbsum : ∑ i : Fin (s + 1), b i = bundleTotal Q yRay := by
    dsimp only [b]; rw [Finset.sum_sub_distrib, hHsum, hasum]; ring
  have hab_eq : a + b = H := by ext i; simp [b]
  -- Step 2: Project `z` to kernel coordinates `u_z ∈ (bundleFiberKer P a + bundleFiberKer Q b) ∩ ℤ^{d-s}`.
  let uz : Fin (d - s) → ℤ := bundleKerProj hP σ₀ (P.add Q) z
  have hlz : bundleKerLift hP σ₀ (P.add Q) (a + b) uz = z :=
    bundleKerLift_proj hP σ₀ (P.add Q) (fun i => by rw [hab_eq])
  have huz_mem : toReal uz ∈ bundleFiberKer hP σ₀ P a + bundleFiberKer hP σ₀ Q b := by
    rw [← bundleFiberKer_add hP σ₀ ha0 hasum hb0 hbsum]
    change bundleKerLiftR hP σ₀ (P.add Q) (a + b) (toReal uz) ∈ (P.add Q).toSet
    rw [← toReal_bundleKerLift, hlz]
    exact inP_iff.mp hz
  -- Step 3: Apply kernel lattice addition and lift back to `P` and `Q`.
  obtain ⟨uP, uQ, huP, huQ, hu_sum⟩ := hker_add a b ha0 hasum hb0 hbsum uz huz_mem
  refine ⟨bundleKerLift hP σ₀ P a uP, bundleKerLift hP σ₀ Q b uQ, ?_, ?_, ?_⟩
  · rw [inP_iff, toReal_bundleKerLift]; exact huP
  · rw [inP_iff, toReal_bundleKerLift]; exact huQ
  · rw [bundleKerLift_add, hu_sum, hlz]

/-- **Unconditional 0D-fiber case of Lemma `bundle` (`d = s`, simplex polytopes):**
    When `d - s = 0`, every fiber is a single lattice point, so `Split P Q z` holds unconditionally! -/
theorem bundle_simplex_split_fiber0D {P Q : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (hds : d - s = 0)
    (z : Fin d → ℤ) (hz : InP (P.add Q) z) : Split P Q z := by
  obtain ⟨σ₀⟩ := baseCone_nonempty hP
  refine bundle_simplex_split hP σ₀ ?_ z hz
  intro a b ha0 hasum hb0 hbsum u _
  have hu0 : u = 0 := by ext m; have := m.2; omega
  refine ⟨0, 0, ?_, ?_, by simp [hu0]⟩
  · change bundleKerLiftR hP σ₀ P a (toReal (0 : Fin (d - s) → ℤ)) ∈ P.toSet
    rw [toReal_zero]
    have h0 : bundleKerLiftR hP σ₀ P a 0 = bundleVertR hP P (toReal a) σ₀ := by
      unfold bundleKerLiftR; rw [toReal_bundleVert]; simp
    rw [h0]
    exact (bundleVertR_mem hP P (fun i => by dsimp only [toReal]; exact_mod_cast ha0 i)
      (by simp only [toReal]; exact_mod_cast hasum) σ₀).1
  · change bundleKerLiftR hP σ₀ Q b (toReal (0 : Fin (d - s) → ℤ)) ∈ Q.toSet
    rw [toReal_zero]
    have h0 : bundleKerLiftR hP σ₀ Q b 0 = bundleVertR hP Q (toReal b) σ₀ := by
      unfold bundleKerLiftR; rw [toReal_bundleVert]; simp
    rw [h0]
    exact (bundleVertR_mem hP Q (fun i => by dsimp only [toReal]; exact_mod_cast hb0 i)
      (by simp only [toReal]; exact_mod_cast hbsum) σ₀).1

/-- **Unconditional 1D-fiber case of Lemma `bundle` (`d - s = 1`, interval fibers):**
    When `d - s = 1`, every integral fiber in kernel coordinates is a closed interval with
    integer endpoints, so `Split P Q z` holds unconditionally! -/
theorem bundle_simplex_split_fiber1D {P Q : SmoothPolytopeD F} {yRay : Fin (s + 1) → F.RayIdx}
    (hP : IsBundleSimplex P yRay) (hds : d - s = 1)
    (z : Fin d → ℤ) (hz : InP (P.add Q) z) : Split P Q z := by
  obtain ⟨σ₀⟩ := baseCone_nonempty hP
  let idx0 : Fin (d - s) := ⟨0, by omega⟩
  have hfin1 : ∀ m : Fin (d - s), m = idx0 := fun m => by ext; have := m.2; omega
  -- Characterize any 1D kernel fiber as an integer interval `[m_L, M_L]`.
  have h1d_interval : ∀ (L : SmoothPolytopeD F) (y : Fin (s + 1) → ℤ),
      (∀ i, 0 ≤ y i) → (∑ i : Fin (s + 1), y i = bundleTotal L yRay) →
      ∃ m M : ℤ, m ≤ M ∧
        (∀ u ∈ bundleFiberKer hP σ₀ L y, (m : ℝ) ≤ u idx0 ∧ u idx0 ≤ (M : ℝ)) ∧
        (∀ t : ℤ, m ≤ t → t ≤ M → toReal (fun _ : Fin (d - s) => t) ∈ bundleFiberKer hP σ₀ L y) := by
    intro L y hy0 hysum
    let val : BaseCone P yRay → ℤ := fun σ => bundleKerProj hP σ₀ L (bundleVert hP L y σ) idx0
    have hne : (Finset.univ : Finset (BaseCone P yRay)).Nonempty := ⟨σ₀, Finset.mem_univ _⟩
    obtain ⟨σ_min, _, hmin⟩ := Finset.univ.exists_min_image val hne
    obtain ⟨σ_max, _, hmax⟩ := Finset.univ.exists_max_image val hne
    refine ⟨val σ_min, val σ_max, hmin σ_max (Finset.mem_univ _), ?_, ?_⟩
    · intro u hu
      have hx_fib : bundleKerLiftR hP σ₀ L y u ∈ bundleFiber L yRay (toReal y) :=
        ⟨hu, fun i => DR_yRay_bundleKerLiftR hP σ₀ L hysum u i⟩
      rw [bundleFiber_eq_convexHull hP L (fun i => by dsimp only [toReal]; exact_mod_cast hy0 i)
        (by simp only [toReal]; exact_mod_cast hysum)] at hx_fib
      obtain ⟨lam, hlam0, hlam1, hx_eq⟩ := mem_convexHull_range_iff_exists_weights _ hx_fib
      have hu_eq : u idx0 = ∑ σ : BaseCone P yRay, lam σ * (val σ : ℝ) := by
        have hproj : bundleKerProjR hP σ₀ L (bundleKerLiftR hP σ₀ L y u) idx0 = u idx0 :=
          congrFun (bundleKerProjR_liftR hP σ₀ L y u) idx0
        rw [← hproj, ← hx_eq]
        unfold bundleKerProjR DR
        rw [pairing_sum_right]
        have h1 : (L.h (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ idx0)) : ℝ)
            = ∑ σ : BaseCone P yRay, lam σ * (L.h (F.coneRays σ₀.1 (bundleKerIdx hP σ₀ idx0)) : ℝ) := by
          rw [← Finset.sum_mul, hlam1, one_mul]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [pairing_smul_right, ← toReal_bundleVert, pairing_toReal]
        dsimp only [val, bundleKerProj, D]
        push_cast; ring
      rw [hu_eq]
      constructor
      · calc (val σ_min : ℝ) = ∑ σ : BaseCone P yRay, lam σ * (val σ_min : ℝ) := by
              rw [← Finset.sum_mul, hlam1, one_mul]
          _ ≤ ∑ σ : BaseCone P yRay, lam σ * (val σ : ℝ) :=
              Finset.sum_le_sum fun σ _ =>
                mul_le_mul_of_nonneg_left (by exact_mod_cast hmin σ (Finset.mem_univ _)) (hlam0 σ)
      · calc ∑ σ : BaseCone P yRay, lam σ * (val σ : ℝ)
            ≤ ∑ σ : BaseCone P yRay, lam σ * (val σ_max : ℝ) :=
              Finset.sum_le_sum fun σ _ =>
                mul_le_mul_of_nonneg_left (by exact_mod_cast hmax σ (Finset.mem_univ _)) (hlam0 σ)
          _ = (val σ_max : ℝ) := by rw [← Finset.sum_mul, hlam1, one_mul]
    · intro t hmt htM
      have hvert_ker : ∀ σ : BaseCone P yRay,
          toReal (fun _ : Fin (d - s) => val σ) ∈ bundleFiberKer hP σ₀ L y := by
        intro σ
        have hv_mem := bundleVertR_mem hP L (y := toReal y)
          (fun i => by dsimp only [toReal]; exact_mod_cast hy0 i)
          (by simp only [toReal]; exact_mod_cast hysum) σ
        change bundleKerLiftR hP σ₀ L y (toReal (fun _ : Fin (d - s) => val σ)) ∈ L.toSet
        have hproj_eq : (fun _ : Fin (d - s) => val σ) = bundleKerProj hP σ₀ L (bundleVert hP L y σ) := by
          ext m; rw [hfin1 m]
        rw [hproj_eq, ← toReal_bundleKerLift]
        have hlift_eq : bundleKerLift hP σ₀ L y (bundleKerProj hP σ₀ L (bundleVert hP L y σ))
            = bundleVert hP L y σ := by
          refine bundleKerLift_proj hP σ₀ L fun i => ?_
          have h := hv_mem.2 i.succ
          rw [← toReal_bundleVert, DR_toReal'] at h
          dsimp only [toReal] at h
          exact_mod_cast h
        rw [hlift_eq, toReal_bundleVert]
        exact hv_mem.1
      have hmin_mem := hvert_ker σ_min
      have hmax_mem := hvert_ker σ_max
      rcases hmt.eq_or_lt with rfl | hlt
      · exact hmin_mem
      · have hdiff_pos : (0 : ℝ) < (val σ_max : ℝ) - (val σ_min : ℝ) := by
          have : val σ_min < val σ_max := lt_of_lt_of_le hlt htM
          exact_mod_cast sub_pos.mpr this
        have hdiff_ne : (val σ_max : ℝ) - (val σ_min : ℝ) ≠ 0 := ne_of_gt hdiff_pos
        let lam : ℝ := ((t : ℝ) - (val σ_min : ℝ)) / ((val σ_max : ℝ) - (val σ_min : ℝ))
        have hlam0 : 0 ≤ lam := div_nonneg (by exact_mod_cast sub_nonneg.mpr (le_of_lt hlt)) (le_of_lt hdiff_pos)
        have hlam1 : 0 ≤ 1 - lam := by
          have : lam ≤ 1 := (div_le_one hdiff_pos).mpr (by exact_mod_cast sub_le_sub_right htM _)
          linarith
        change bundleKerLiftR hP σ₀ L y (toReal (fun _ : Fin (d - s) => t)) ∈ L.toSet
        have hcomb : bundleKerLiftR hP σ₀ L y (toReal (fun _ : Fin (d - s) => t))
            = (1 - lam) • bundleKerLiftR hP σ₀ L y (toReal (fun _ : Fin (d - s) => val σ_min))
              + lam • bundleKerLiftR hP σ₀ L y (toReal (fun _ : Fin (d - s) => val σ_max)) := by
          unfold bundleKerLiftR
          ext k
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, toReal]
          have hsum_eq : ∑ m : Fin (d - s), (t : ℝ) * (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m) k : ℝ)
              = (1 - lam) * (∑ m : Fin (d - s), (val σ_min : ℝ) * (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m) k : ℝ))
                + lam * (∑ m : Fin (d - s), (val σ_max : ℝ) * (F.edgeStep σ₀.1 (bundleKerIdx hP σ₀ m) k : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            have ht_eq : (t : ℝ) = (1 - lam) * (val σ_min : ℝ) + lam * (val σ_max : ℝ) := by
              dsimp only [lam]; field_simp [hdiff_ne]; ring
            rw [ht_eq]; ring
          rw [hsum_eq]; ring
        rw [hcomb]
        exact L.convex_toSet hmin_mem hmax_mem hlam1 hlam0 (by ring)
  refine bundle_simplex_split hP σ₀ ?_ z hz
  intro a b ha0 hasum hb0 hbsum u hu
  obtain ⟨mP, MP, hmP_le, hP_bd, hP_in⟩ := h1d_interval P a ha0 hasum
  obtain ⟨mQ, MQ, hmQ_le, hQ_bd, hQ_in⟩ := h1d_interval Q b hb0 hbsum
  rcases hu with ⟨vP, hvP, vQ, hvQ, hv_sum⟩
  have hP_rng := hP_bd vP hvP
  have hQ_rng := hQ_bd vQ hvQ
  have hu_val : (u idx0 : ℝ) = vP idx0 + vQ idx0 := by
    have h := congrFun hv_sum idx0
    simpa [toReal] using h.symm
  have hlo : mP + mQ ≤ u idx0 := by
    have : ((mP + mQ : ℤ) : ℝ) ≤ (u idx0 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hhi : u idx0 ≤ MP + MQ := by
    have : (u idx0 : ℝ) ≤ ((MP + MQ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let tP : ℤ := mP + min (u idx0 - mP - mQ) (MP - mP)
  let tQ : ℤ := u idx0 - tP
  have htP_lo : mP ≤ tP := by dsimp only [tP]; omega
  have htP_hi : tP ≤ MP := by dsimp only [tP]; omega
  have htQ_lo : mQ ≤ tQ := by dsimp only [tQ, tP]; omega
  have htQ_hi : tQ ≤ MQ := by dsimp only [tQ, tP]; omega
  refine ⟨fun _ => tP, fun _ => tQ, hP_in tP htP_lo htP_hi, hQ_in tQ htQ_lo htQ_hi, ?_⟩
  ext m
  rw [hfin1 m]
  simp only [Pi.add_apply, tQ]
  ring

/-- **Unconditional 4D `s = 1` case of Lemma `bundle` (3D fibers via `parallel_ends_split_4d`):**
    When `d = 4` and `s = 1`, `IsBundleSimplex P yRay` says `yRay 0` and `yRay 1` are opposite
    parallel-end facets covering all vertices, so `Split P Q z` follows immediately from
    `parallel_ends_split_4d` (`Oda4D/LinkFan4D.lean`)! -/
theorem bundle_simplex_split_4d_s1 {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {yRay : Fin 2 → F.RayIdx} (hP : IsBundleSimplex P yRay)
    (z : Fin 4 → ℤ) (hz : InP (P.add Q) z) : Split P Q z := by
  have hopp : F.ray (yRay 1) = -F.ray (yRay 0) := by
    have hsum := hP.ray_sum
    rw [Fin.sum_univ_two] at hsum
    ext k
    have hk := congrFun hsum k
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hk ⊢
    linarith
  have hcov : ∀ σ : F.ConeIdx,
      (∃ j : Fin 4, F.coneRays σ j = yRay 0) ∨ (∃ j : Fin 4, F.coneRays σ j = yRay 1) := by
    intro σ
    obtain ⟨lab, hlab⟩ := hP.vertex_pure σ
    fin_cases lab
    · exact Or.inr (exists_coneRay_of_D_eq_zero' (hlab 1 (by decide)))
    · exact Or.inl (exists_coneRay_of_D_eq_zero' (hlab 0 (by decide)))
  exact parallel_ends_split_4d P Q (yRay 0) (yRay 1) hopp hcov z hz

end Bundle

end Oda4D
