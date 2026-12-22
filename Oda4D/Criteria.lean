/-
  Oda4D/Criteria.lean
  Exact transfer criteria and local-geometry lemmas for the 4D common-fan Oda proof
  (Sections 3.1, 3.2, 5.1, 5.2, 5.3, and 6 of Oda_4D_Simplified.tex):
  1. Lemma `descent` (`descending_simplex`): descending edges to a height-0 facet span `h Δ_r`.
  2. Lemma `onestep` (`one_step_terminal_facet`, `one_step_release_step`, `one_step_transfer`,
     `one_step_common_receiver`): Eq. (3) terminal facet, stopping-group common-fan invariance,
     and 1-step transfer at `m + 1`.
  3. Lemma `multi` (`several_height_criteria`): exact iff criterion for several height coordinates
     via Hahn–Banach separation on `S + ({0} × ℝ_{\ge 0}^s)`.
  4. Lemma `threeunits` (`two_layer_group_criterion`): exact iff two-layer group criterion at `m + 2`.
  5. Lemma `twomass` (`two_prescribed_masses`): two prescribed masses at a terminal axis via
     `smallcorner_int_bound` (for `k = 2`) and `(1 - 1/q)(0,1,0) + (1/q)(1,1,q) = (1/q,1,1)`.
  6. Lemma `allone` (`all_one_terminal_tetrahedron`): unified 4-line global decomposition at a
     terminal marked tetrahedron with all-one outside target masses.
-/
import Oda4D.Geometry

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right)

/-! ### 0. Chart Coordinates, Opposite Rays, Slack Expansions, and Ascending Edges -/

section ChartHelpers

variable {d : ℕ} {F : SmoothFanD d}

@[simp] lemma DR_toReal (L : SmoothPolytopeD F) (i : F.RayIdx) (p : Fin d → ℤ) :
    DR L i (toReal p) = (D L i p : ℝ) := by
  simp [DR, D, pairing_toReal]

@[simp] lemma DR_tight (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    DR L (F.coneRays σ j) (toReal (L.vertex σ)) = 0 := by
  rw [DR_toReal, D_tight, Int.cast_zero]

lemma DR_add (L : SmoothPolytopeD F) (i : F.RayIdx) (x v : Fin d → ℝ) :
    DR L i (x + v) = DR L i x - pairing (toReal (F.ray i)) v := by
  unfold DR; rw [pairing_add_right]; ring

lemma DR_add_smul_int (L : SmoothPolytopeD F) (i : F.RayIdx) (x : Fin d → ℝ)
    (t : ℝ) (v : Fin d → ℤ) :
    DR L i (x + t • toReal v) = DR L i x - t * (E F i v : ℝ) := by
  rw [DR_add, pairing_smul_right, pairing_toReal]; rfl

lemma DR_convex_comb (L : SmoothPolytopeD F) (r : F.RayIdx) {a b : ℝ} (hab : a + b = 1)
    (x y : Fin d → ℝ) :
    DR L r (a • x + b • y) = a * DR L r x + b * DR L r y := by
  unfold DR
  rw [pairing_add_right, pairing_smul_right, pairing_smul_right]
  calc (L.h r : ℝ) - (a * pairing (toReal (F.ray r)) x + b * pairing (toReal (F.ray r)) y)
      = (a + b) * (L.h r : ℝ) - (a * pairing (toReal (F.ray r)) x + b * pairing (toReal (F.ray r)) y) := by
        rw [hab, one_mul]
    _ = a * ((L.h r : ℝ) - pairing (toReal (F.ray r)) x) +
        b * ((L.h r : ℝ) - pairing (toReal (F.ray r)) y) := by ring

lemma DR_sum_convex {ι : Type*} (s : Finset ι) (L : SmoothPolytopeD F) (r : F.RayIdx)
    (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) (x : ι → Fin d → ℝ) :
    DR L r (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i * DR L r (x i) := by
  unfold DR
  rw [pairing_sum_right]
  have h1 : ∑ i ∈ s, pairing (toReal (F.ray r)) (w i • x i)
      = ∑ i ∈ s, w i * pairing (toReal (F.ray r)) (x i) :=
    Finset.sum_congr rfl fun i _ => pairing_smul_right _ _ _
  rw [h1]
  have h2 : ∑ i ∈ s, w i * ((L.h r : ℝ) - pairing (toReal (F.ray r)) (x i))
      = (∑ i ∈ s, w i) * (L.h r : ℝ) - ∑ i ∈ s, w i * pairing (toReal (F.ray r)) (x i) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2, hw, one_mul]

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_DR (L : SmoothPolytopeD F) (r : F.RayIdx) :
    Continuous (DR L r) := by
  unfold DR pairing
  refine continuous_const.sub ?_
  refine continuous_sum_finset Finset.univ (fun k (x : Fin d → ℝ) => toReal (F.ray r) k * x k) fun k _ => ?_
  exact continuous_const.mul (continuous_apply k)

@[simp] lemma toReal_chartPt (L : SmoothPolytopeD F) (σ : F.ConeIdx) (coords : Fin d → ℤ) :
    toReal (chartPt L σ coords) = chartPtR L σ (fun j => (coords j : ℝ)) := by
  unfold chartPt chartPtR
  rw [toReal_add, toReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => toReal_smul _ _

@[simp] lemma DR_chartPtR_coneRay (L : SmoothPolytopeD F) (σ : F.ConeIdx)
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

lemma chartPtR_coords (L : SmoothPolytopeD F) (σ : F.ConeIdx) (x : Fin d → ℝ) :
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

/-- Every real facet slack expands affinely in the incident slacks at any cone `σ`. -/
lemma DR_expand_at_cone (L : SmoothPolytopeD F) (σ : F.ConeIdx) (r : F.RayIdx) (x : Fin d → ℝ) :
    DR L r x = (D L r (L.vertex σ) : ℝ) +
      ∑ l : Fin d, (-(E F r (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x := by
  have hsum : ∑ l : Fin d, pairing (toReal (F.ray r))
      (DR L (F.coneRays σ l) x • toReal (F.edgeStep σ l))
      = ∑ l : Fin d, (E F r (F.edgeStep σ l) : ℝ) * DR L (F.coneRays σ l) x := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pairing_smul_right, pairing_toReal, mul_comm]; rfl
  have hneg : ∑ l : Fin d, (-(E F r (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x
      = -(∑ l : Fin d, (E F r (F.edgeStep σ l) : ℝ) * DR L (F.coneRays σ l) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  conv_lhs => rw [← chartPtR_coords L σ x]
  dsimp only [chartPtR]
  rw [DR, pairing_add_right, pairing_toReal, pairing_sum_right, hsum, hneg]
  dsimp only [D]
  push_cast
  ring

/-- Integer version of `DR_expand_at_cone`. -/
lemma D_expand_at_cone (L : SmoothPolytopeD F) (σ : F.ConeIdx) (r : F.RayIdx) (p : Fin d → ℤ) :
    D L r p = D L r (L.vertex σ) +
      ∑ l : Fin d, (-E F r (F.edgeStep σ l)) * D L (F.coneRays σ l) p := by
  have h := DR_expand_at_cone L σ r (toReal p)
  simp only [DR_toReal] at h
  have hcast : ((D L r p : ℤ) : ℝ) =
      ((D L r (L.vertex σ) + ∑ l : Fin d, (-E F r (F.edgeStep σ l)) * D L (F.coneRays σ l) p : ℤ) : ℝ) := by
    simpa [Int.cast_sum] using h
  exact_mod_cast hcast

/-- If a real point of `L` has integer incident slacks at cone `σ`, it is a lattice point of `L`. -/
lemma inP_of_mem_toSet_int_slacks {L : SmoothPolytopeD F} {σ : F.ConeIdx} {x : Fin d → ℝ}
    (hx : x ∈ L.toSet) (coords : Fin d → ℤ)
    (hcoords : ∀ l : Fin d, DR L (F.coneRays σ l) x = (coords l : ℝ)) :
    toReal (chartPt L σ coords) = x ∧ InP L (chartPt L σ coords) := by
  have heq : toReal (chartPt L σ coords) = x := by
    rw [toReal_chartPt]
    have hfun : (fun l : Fin d => (coords l : ℝ)) = (fun l : Fin d => DR L (F.coneRays σ l) x) := by
      ext l; exact (hcoords l).symm
    rw [hfun, chartPtR_coords]
  exact ⟨heq, inP_iff.mpr (heq.symm ▸ hx)⟩

/-- Any ray slack that vanishes at `L.vertex σ` belongs to the `d` incident rays of `σ`. -/
lemma exists_coneRay_of_D_eq_zero {L : SmoothPolytopeD F} {σ : F.ConeIdx} {r : F.RayIdx}
    (h0 : D L r (L.vertex σ) = 0) : ∃ l : Fin d, F.coneRays σ l = r := by
  by_contra hnot
  push Not at hnot
  have hlt := L.vertex_strict σ r hnot
  dsimp [D] at h0
  omega

/-- Index in `F.adj σ j` of the opposite ray releasing `j`. -/
def oppIdx (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) : Fin d :=
  Classical.choose (F.adj_opp_pairing σ j)

/-- Opposite ray at the far endpoint `F.adj σ j` of the `j`-edge leaving `σ`. -/
def oppRay (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) : F.RayIdx :=
  F.coneRays (F.adj σ j) (oppIdx F σ j)

lemma oppRay_ne_coneRays (F : SmoothFanD d) (σ : F.ConeIdx) (j l : Fin d) :
    F.coneRays σ l ≠ oppRay F σ j :=
  (Classical.choose_spec (F.adj_opp_pairing σ j)).1 l

lemma E_oppRay_edgeStep (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) :
    E F (oppRay F σ j) (F.edgeStep σ j) = 1 :=
  (Classical.choose_spec (F.adj_opp_pairing σ j)).2

/-- Every ray of `F.adj σ j` is either `oppRay F σ j` or a shared ray `F.coneRays σ l` (`l ≠ j`). -/
lemma adj_coneRays_eq_opp_or_shared (F : SmoothFanD d) (σ : F.ConeIdx) (j m : Fin d) :
    m = oppIdx F σ j ∨ ∃ l : Fin d, l ≠ j ∧ F.coneRays (F.adj σ j) m = F.coneRays σ l := by
  by_cases hm : m = oppIdx F σ j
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
    have hsub : img ⊆ Finset.univ.erase (oppIdx F σ j) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h1 : F.coneRays σ l.1 = oppRay F σ j := by
        rw [← hf_eq l, heq]; rfl
      exact oppRay_ne_coneRays F σ j l.1 h1
    have hcard : (Finset.univ.erase (oppIdx F σ j)).card ≤ img.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach,
        Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
    have heq_set : img = Finset.univ.erase (oppIdx F σ j) :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hm_img : m ∈ img := heq_set ▸ Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hm_img with ⟨l, _, hfl⟩
    exact ⟨l.1, (Finset.mem_erase.mp l.2).1, hfl ▸ hf_eq l⟩

/-- Any ray tight at `F.adj σ j` and strictly positive (not tight) at `σ` must be `oppRay F σ j`. -/
lemma eq_oppRay_of_tight_adj {L : SmoothPolytopeD F} {σ : F.ConeIdx} {j : Fin d} {r : F.RayIdx}
    (hpos : 0 < D L r (L.vertex σ)) (hzero : D L r (L.vertex (F.adj σ j)) = 0) :
    r = oppRay F σ j := by
  obtain ⟨m, hm⟩ := exists_coneRay_of_D_eq_zero hzero
  rcases adj_coneRays_eq_opp_or_shared F σ j m with rfl | ⟨l, _, hml⟩
  · exact hm.symm
  · have hrl : r = F.coneRays σ l := by rw [← hm, hml]
    rw [hrl, D_tight] at hpos
    omega

/-- At `L.vertex σ`, the opposite facet slack `oppRay F σ j` equals `L.edgeLength σ j`. -/
lemma D_oppRay_eq_edgeLength (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    D L (oppRay F σ j) (L.vertex σ) = L.edgeLength σ j := by
  have h0 : D L (oppRay F σ j) (L.vertex (F.adj σ j)) = 0 := D_tight L (F.adj σ j) (oppIdx F σ j)
  rw [L.vertex_adj_eq σ j, D_add, E_smul, E_oppRay_edgeStep, mul_one] at h0
  omega

/-- General opposite-facet affine slack formula at `σ` releasing `j`:
    `W = edgeLength(σ, j) - s_j + ∑_{l ≠ j} (-E(oppRay, e_l)) s_l`. -/
lemma DR_oppRay_eq (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) (x : Fin d → ℝ) :
    DR L (oppRay F σ j) x = (L.edgeLength σ j : ℝ) - DR L (F.coneRays σ j) x +
      ∑ l ∈ Finset.univ.erase j,
        (-(E F (oppRay F σ j) (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x := by
  rw [DR_expand_at_cone L σ (oppRay F σ j) x, D_oppRay_eq_edgeLength L σ j,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), E_oppRay_edgeStep]
  push_cast
  ring

/-- Integer version of `DR_oppRay_eq`. -/
lemma D_oppRay_eq (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) (p : Fin d → ℤ) :
    D L (oppRay F σ j) p = L.edgeLength σ j - D L (F.coneRays σ j) p +
      ∑ l ∈ Finset.univ.erase j,
        (-E F (oppRay F σ j) (F.edgeStep σ l)) * D L (F.coneRays σ l) p := by
  have h := DR_oppRay_eq L σ j (toReal p)
  simp only [DR_toReal] at h
  have hcast : ((D L (oppRay F σ j) p : ℤ) : ℝ) =
      ((L.edgeLength σ j - D L (F.coneRays σ j) p +
        ∑ l ∈ Finset.univ.erase j,
          (-E F (oppRay F σ j) (F.edgeStep σ l)) * D L (F.coneRays σ l) p : ℤ) : ℝ) := by
    simpa [Int.cast_sum] using h
  exact_mod_cast hcast

/-- Every point along the edge from `L.vertex σ` to `L.vertex (F.adj σ j)` with `0 ≤ t ≤ edgeLength`
    belongs to `L.toSet`. -/
lemma edge_point_mem (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d)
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

/-- Ascending-edge step from a vertex `L.vertex σ` inside a face cutting out `R_fixed`:
    if a sum of facet slacks `X(x) = ∑ i, DR L (ray i) x` exceeds its value at `L.vertex σ`
    at some point `pt` of the face, then there is a primitive edge leaving `σ` within the face
    with integer height gain `Δ ≥ 1`, and stepping `1 / Δ ≤ 1` along it increases `X` by `1`
    while raising every slack vanishing at `σ` by at most `1` (and keeping `R_fixed` at `0`). -/
lemma ascending_edge_step {ι : Type*} [Fintype ι]
    (L : SmoothPolytopeD F) (σ : F.ConeIdx) (ray : ι → F.RayIdx)
    (R_fixed : Finset (Fin d))
    {pt_hi : Fin d → ℝ} (hpt_mem : pt_hi ∈ L.toSet)
    (hpt_fixed : ∀ l ∈ R_fixed, DR L (F.coneRays σ l) pt_hi = 0)
    (hpt_gt : ∑ i : ι, DR L (ray i) (toReal (L.vertex σ)) < ∑ i : ι, DR L (ray i) pt_hi) :
    ∃ pt ∈ L.toSet,
      (∀ l ∈ R_fixed, DR L (F.coneRays σ l) pt = 0) ∧
      (∀ l : Fin d, 0 ≤ DR L (F.coneRays σ l) pt ∧ DR L (F.coneRays σ l) pt ≤ 1) ∧
      (∑ i : ι, DR L (ray i) pt = (∑ i : ι, DR L (ray i) (toReal (L.vertex σ))) + 1) := by
  let gain : Fin d → ℤ := fun l => ∑ i : ι, (-E F (ray i) (F.edgeStep σ l))
  have hexpand : ∀ x : Fin d → ℝ,
      ∑ i : ι, DR L (ray i) x
        = (∑ i : ι, DR L (ray i) (toReal (L.vertex σ))) +
          ∑ l : Fin d, (gain l : ℝ) * DR L (F.coneRays σ l) x := by
    intro x
    have hterm : ∀ i : ι, DR L (ray i) x
        = DR L (ray i) (toReal (L.vertex σ)) +
          ∑ l : Fin d, (-(E F (ray i) (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x := by
      intro i
      rw [DR_toReal]
      exact DR_expand_at_cone L σ (ray i) x
    calc ∑ i : ι, DR L (ray i) x
        = ∑ i : ι, (DR L (ray i) (toReal (L.vertex σ)) +
            ∑ l : Fin d, (-(E F (ray i) (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : ι, DR L (ray i) (toReal (L.vertex σ))) +
          ∑ l : Fin d, (∑ i : ι, (-(E F (ray i) (F.edgeStep σ l)) : ℝ)) * DR L (F.coneRays σ l) x := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
      _ = (∑ i : ι, DR L (ray i) (toReal (L.vertex σ))) +
          ∑ l : Fin d, (gain l : ℝ) * DR L (F.coneRays σ l) x := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [gain]
          push_cast
          rfl
  have hsum_pos : 0 < ∑ l : Fin d, (gain l : ℝ) * DR L (F.coneRays σ l) pt_hi := by
    have h := hexpand pt_hi; linarith
  have hex_asc : ∃ l : Fin d, l ∉ R_fixed ∧ 1 ≤ gain l := by
    by_contra hnot
    push Not at hnot
    have hle : ∑ l : Fin d, (gain l : ℝ) * DR L (F.coneRays σ l) pt_hi ≤ 0 := by
      refine Finset.sum_nonpos fun l _ => ?_
      by_cases hl : l ∈ R_fixed
      · rw [hpt_fixed l hl, mul_zero]
      · have hg_int : gain l ≤ 0 := by have := hnot l hl; omega
        have hg_r : (gain l : ℝ) ≤ 0 := by exact_mod_cast hg_int
        exact mul_nonpos_of_nonpos_of_nonneg hg_r (mem_toSet_iff_DR.mp hpt_mem _)
    linarith
  obtain ⟨l_asc, hl_not, hgain_ge⟩ := hex_asc
  have hgain_r : (1 : ℝ) ≤ (gain l_asc : ℝ) := by exact_mod_cast hgain_ge
  have hgain_pos : (0 : ℝ) < (gain l_asc : ℝ) := by linarith
  let lam : ℝ := 1 / (gain l_asc : ℝ)
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hgain_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hgain_pos).mpr hgain_r
  let pt : Fin d → ℝ := toReal (L.vertex σ) + lam • toReal (F.edgeStep σ l_asc)
  have hpt_L : pt ∈ L.toSet := by
    have hlen1 : (1 : ℝ) ≤ (L.edgeLength σ l_asc : ℝ) := by exact_mod_cast L.edgeLength_pos σ l_asc
    exact edge_point_mem L σ l_asc hlam0 (hlam1.trans hlen1)
  have hpt_slacks : ∀ l : Fin d, DR L (F.coneRays σ l) pt = if l = l_asc then lam else 0 := by
    intro l
    dsimp only [pt]
    rw [DR_add_smul_int, DR_tight]
    dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep σ l l_asc]
    split_ifs <;> simp
  refine ⟨pt, hpt_L, ?_, ?_, ?_⟩
  · intro l hl
    rw [hpt_slacks l]
    have hne : l ≠ l_asc := fun heq => hl_not (heq ▸ hl)
    simp [hne]
  · intro l
    rw [hpt_slacks l]
    split_ifs <;> constructor <;> linarith
  · rw [hexpand pt]
    have hsum1 : ∑ l : Fin d, (gain l : ℝ) * DR L (F.coneRays σ l) pt = 1 := by
      have hterm : ∀ l : Fin d,
          (gain l : ℝ) * DR L (F.coneRays σ l) pt = if l = l_asc then 1 else 0 := by
        intro l
        rw [hpt_slacks l]
        split_ifs with h
        · subst h; dsimp only [lam]; exact mul_one_div_cancel (ne_of_gt hgain_pos)
        · ring
      rw [Finset.sum_congr rfl fun l _ => hterm l]
      simp
    rw [hsum1]

/-- Sum of a compact set and a closed set in a metric additive group is closed. -/
lemma isClosed_add_of_isCompact_isClosed {E : Type*} [NormedAddCommGroup E]
    {K C : Set E} (hK : IsCompact K) (hC : IsClosed C) : IsClosed (K + C) := by
  refine IsSeqClosed.isClosed ?_
  intro u x hu hlim
  have hsplit : ∀ n, ∃ k ∈ K, ∃ c ∈ C, k + c = u n := fun n => by
    rcases Set.mem_add.mp (hu n) with ⟨k, hk, c, hc, hkc⟩
    exact ⟨k, hk, c, hc, hkc⟩
  choose k hk c hc hkc using hsplit
  obtain ⟨k₀, hk₀, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hk
  have hc_eq : c ∘ φ = fun n => u (φ n) - k (φ n) := by
    ext n; simp only [Function.comp_apply, ← hkc (φ n)]; abel
  have hc_lim : Filter.Tendsto (c ∘ φ) Filter.atTop (nhds (x - k₀)) := by
    rw [hc_eq]
    exact (hlim.comp hφ_mono.tendsto_atTop).sub hφ_lim
  have hx_k₀ : x - k₀ ∈ C := hC.mem_of_tendsto hc_lim (Filter.Eventually.of_forall fun n => hc (φ n))
  exact Set.mem_add.mpr ⟨k₀, hk₀, x - k₀, hx_k₀, by abel⟩

end ChartHelpers

/-! ### 1. Lemma `descent` (Descending simplex, Section 3.1) -/

section Descent

variable {d : ℕ} {F : SmoothFanD d}

/-- **Lemma `descent` (Descending simplex, Section 3.1):**
    Let `L.vertex σ` have positive height `h = D L r0 (L.vertex σ) > 0` above a facet `r0`.
    Suppose every edge in a subset `J : Finset (Fin d)` leaving `L.vertex σ` ends on `r0`
    (i.e. `D L r0 (L.vertex (F.adj σ j)) = 0`).
    Then on the face `K_J = {x ∈ L.toSet | ∀ l ∉ J, DR L (F.coneRays σ l) x = 0}` spanned by
    these edges:
    1. Each descending edge has height decrement `1` and lattice length `h`.
    2. Every point `x ∈ K_J` satisfies `DR L r0 x = h - ∑ j ∈ J, u_j`, hence `∑ j ∈ J, u_j ≤ h`.
    3. All pure endpoints `h e_j` (`j ∈ J`) lie in `K_J`.
    4. Conversely, `K_J` contains every `chartPtR L σ u` with `u_l = 0` (`l ∉ J`), `u_j ≥ 0`,
       and `∑ j ∈ J, u_j ≤ h` (so `K_J` is unimodularly equivalent to `h Δ_{|J|}`). -/
theorem descending_simplex (L : SmoothPolytopeD F) (σ : F.ConeIdx) (r0 : F.RayIdx)
    (J : Finset (Fin d))
    (hh : 0 < D L r0 (L.vertex σ))
    (hdesc : ∀ j ∈ J, D L r0 (L.vertex (F.adj σ j)) = 0) :
    let h := D L r0 (L.vertex σ)
    let K_J : Set (Fin d → ℝ) := {x ∈ L.toSet | ∀ l : Fin d, l ∉ J → DR L (F.coneRays σ l) x = 0}
    (∀ j ∈ J, E F r0 (F.edgeStep σ j) = 1 ∧ L.edgeLength σ j = h) ∧
    (∀ x ∈ K_J, DR L r0 x = (h : ℝ) - ∑ j ∈ J, DR L (F.coneRays σ j) x) ∧
    (∀ x ∈ K_J, (∀ j ∈ J, 0 ≤ DR L (F.coneRays σ j) x) ∧
      ∑ j ∈ J, DR L (F.coneRays σ j) x ≤ (h : ℝ)) ∧
    (∀ j ∈ J, toReal (chartPt L σ (fun l => if l = j then h else 0)) ∈ K_J) ∧
    (∀ u : Fin d → ℝ, (∀ l : Fin d, l ∉ J → u l = 0) →
      (∀ j ∈ J, 0 ≤ u j) → ∑ j ∈ J, u j ≤ (h : ℝ) → chartPtR L σ u ∈ K_J) := by
  intro h K_J
  have hstep : ∀ j ∈ J, E F r0 (F.edgeStep σ j) = 1 ∧ L.edgeLength σ j = h := by
    intro j hj
    have hr0 : r0 = oppRay F σ j := eq_oppRay_of_tight_adj hh (hdesc j hj)
    have hE : E F r0 (F.edgeStep σ j) = 1 := hr0 ▸ E_oppRay_edgeStep F σ j
    have hlen : L.edgeLength σ j = h := (hr0 ▸ D_oppRay_eq_edgeLength L σ j).symm
    exact ⟨hE, hlen⟩
  have hheight : ∀ x ∈ K_J, DR L r0 x = (h : ℝ) - ∑ j ∈ J, DR L (F.coneRays σ j) x := by
    intro x hx
    rw [DR_expand_at_cone L σ r0 x]
    have hsum : ∑ l : Fin d, (-(E F r0 (F.edgeStep σ l)) : ℝ) * DR L (F.coneRays σ l) x
        = -(∑ j ∈ J, DR L (F.coneRays σ j) x) := by
      rw [← Finset.sum_subset (Finset.subset_univ J)]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(hstep j hj).1]
        push_cast; ring
      · intro l _ hl
        rw [hx.2 l hl, mul_zero]
    rw [hsum]
    change (h : ℝ) + -(∑ j ∈ J, DR L (F.coneRays σ j) x) = (h : ℝ) - ∑ j ∈ J, DR L (F.coneRays σ j) x
    ring
  have hbound : ∀ x ∈ K_J, (∀ j ∈ J, 0 ≤ DR L (F.coneRays σ j) x) ∧
      ∑ j ∈ J, DR L (F.coneRays σ j) x ≤ (h : ℝ) := by
    intro x hx
    refine ⟨fun j _ => mem_toSet_iff_DR.mp hx.1 _, ?_⟩
    have hr0_nonneg : 0 ≤ DR L r0 x := mem_toSet_iff_DR.mp hx.1 r0
    rw [hheight x hx] at hr0_nonneg
    linarith
  have hpure_eq : ∀ j ∈ J,
      chartPt L σ (fun l => if l = j then h else 0) = L.vertex (F.adj σ j) := by
    intro j hj
    rw [L.vertex_adj_eq σ j, (hstep j hj).2]
    unfold chartPt
    simp
  have hpure_mem : ∀ j ∈ J, toReal (chartPt L σ (fun l => if l = j then h else 0)) ∈ K_J := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [hpure_eq j hj]; exact L.vertex_mem (F.adj σ j)
    · intro l hl
      rw [toReal_chartPt, DR_chartPtR_coneRay]
      have hne : l ≠ j := fun heq => hl (heq ▸ hj)
      simp [hne]
  have hconv_K : Convex ℝ K_J := by
    rintro x ⟨hxL, hx0⟩ y ⟨hyL, hy0⟩ a b ha hb hab
    refine ⟨L.convex_toSet hxL hyL ha hb hab, fun l hl => ?_⟩
    rw [DR_convex_comb L _ hab, hx0 l hl, hy0 l hl]; ring
  have hfill : ∀ u : Fin d → ℝ, (∀ l : Fin d, l ∉ J → u l = 0) →
      (∀ j ∈ J, 0 ≤ u j) → ∑ j ∈ J, u j ≤ (h : ℝ) → chartPtR L σ u ∈ K_J := by
    intro u hu0 hu_nonneg hu_sum
    have hh_r : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hne : (h : ℝ) ≠ 0 := ne_of_gt hh_r
    let w0 : ℝ := 1 - (∑ j ∈ J, u j) / (h : ℝ)
    have hw0 : 0 ≤ w0 := by
      dsimp only [w0]
      have : (∑ j ∈ J, u j) / (h : ℝ) ≤ 1 := (div_le_one hh_r).mpr hu_sum
      linarith
    have hbase_mem : toReal (L.vertex σ) ∈ K_J :=
      ⟨L.vertex_mem σ, fun l _ => DR_tight L σ l⟩
    have hcomb : chartPtR L σ u
        = w0 • toReal (L.vertex σ) +
          ∑ j ∈ J, (u j / (h : ℝ)) • toReal (chartPt L σ (fun l => if l = j then h else 0)) := by
      have hterm : ∀ j ∈ J,
          (u j / (h : ℝ)) • toReal (chartPt L σ (fun l => if l = j then h else 0))
            = (u j / (h : ℝ)) • toReal (L.vertex σ) + u j • toReal (F.edgeStep σ j) := by
        intro j hj
        rw [hpure_eq j hj, L.vertex_adj_eq σ j, (hstep j hj).2, toReal_add, toReal_smul,
          smul_add, smul_smul]
        congr 1
        rw [div_mul_cancel₀ _ hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hwsum : w0 + ∑ j ∈ J, u j / (h : ℝ) = 1 := by
        dsimp only [w0]; rw [← Finset.sum_div]; ring
      rw [← add_assoc, ← add_smul, hwsum, one_smul]
      unfold chartPtR
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ J)]
      intro l _ hl
      rw [hu0 l hl, zero_smul]
    rw [hcomb]
    let S_opt : Finset (Option (Fin d)) := insert none (J.image some)
    let w_opt : Option (Fin d) → ℝ
      | none => w0
      | some j => u j / (h : ℝ)
    let pts_opt : Option (Fin d) → Fin d → ℝ
      | none => toReal (L.vertex σ)
      | some j => toReal (chartPt L σ (fun l => if l = j then h else 0))
    have hnone_not : none ∉ J.image some := by simp
    have hsum_eq : ∑ o ∈ S_opt, w_opt o • pts_opt o
        = w0 • toReal (L.vertex σ) +
          ∑ j ∈ J, (u j / (h : ℝ)) • toReal (chartPt L σ (fun l => if l = j then h else 0)) := by
      dsimp only [S_opt]
      rw [Finset.sum_insert hnone_not, Finset.sum_image (fun a _ b _ hab => Option.some.inj hab)]
    rw [← hsum_eq]
    refine hconv_K.sum_mem ?_ ?_ ?_
    · intro o ho
      rcases Finset.mem_insert.mp ho with rfl | ho'
      · exact hw0
      · rcases Finset.mem_image.mp ho' with ⟨j, hj, rfl⟩
        exact div_nonneg (hu_nonneg j hj) (le_of_lt hh_r)
    · dsimp only [S_opt]
      rw [Finset.sum_insert hnone_not, Finset.sum_image (fun a _ b _ hab => Option.some.inj hab)]
      dsimp only [w_opt, w0]
      rw [← Finset.sum_div]; ring
    · intro o ho
      rcases Finset.mem_insert.mp ho with rfl | ho'
      · exact hbase_mem
      · rcases Finset.mem_image.mp ho' with ⟨j, hj, rfl⟩
        exact hpure_mem j hj
  exact ⟨hstep, hheight, hbound, hpure_mem, hfill⟩

end Descent

/-! ### 2. Simplex Facets and Lemma `onestep` (Section 3.2) -/

/-- A simplex facet of a `d`-dimensional smooth fan `F`, with base facet `xRay`,
    `d` side facet rays `yRay : Fin d → F.RayIdx`, common-fan integer slope `b`
    satisfying `∑_i yRay_i = b • xRay`, and base simplex vertex cones `baseCone j`. -/
structure SimplexFacet {d : ℕ} (F : SmoothFanD d) where
  xRay : F.RayIdx
  yRay : Fin d → F.RayIdx
  b : ℤ
  ray_sum : ∑ i : Fin d, F.ray (yRay i) = b • F.ray xRay
  baseCone : Fin d → F.ConeIdx
  basePerm : Fin d → Equiv.Perm (Fin d)
  baseCone_ray : ∀ j i : Fin d,
    F.coneRays (baseCone j) (basePerm j i) = if i = j then xRay else yRay i
  yRay_not_mem : ∀ j (l : Fin d), F.coneRays (baseCone j) l ≠ yRay j

namespace SimplexFacet

variable {d : ℕ} {F : SmoothFanD d}

/-- Slot of `xRay` in `baseCone j`. -/
def xIdx (sf : SimplexFacet F) (j : Fin d) : Fin d :=
  sf.basePerm j j

@[simp] lemma coneRays_xIdx (sf : SimplexFacet F) (j : Fin d) :
    F.coneRays (sf.baseCone j) (sf.xIdx j) = sf.xRay := by
  simpa [xIdx] using sf.baseCone_ray j j

lemma coneRays_yIdx (sf : SimplexFacet F) (j i : Fin d) (hij : i ≠ j) :
    F.coneRays (sf.baseCone j) (sf.basePerm j i) = sf.yRay i := by
  simpa [hij] using sf.baseCone_ray j i

lemma yRay_ne_xRay (sf : SimplexFacet F) (j : Fin d) : sf.yRay j ≠ sf.xRay := by
  intro heq
  exact sf.yRay_not_mem j (sf.xIdx j) (by rw [sf.coneRays_xIdx, heq])

lemma yRay_injective (sf : SimplexFacet F) : Function.Injective sf.yRay := by
  intro i j hij
  by_contra hne
  exact sf.yRay_not_mem j (sf.basePerm j i) (by rw [sf.coneRays_yIdx j i hne, hij])

/-- Base simplex edge length `a_L` on a polytope `L : SmoothPolytopeD F`. -/
def a (sf : SimplexFacet F) (L : SmoothPolytopeD F) : ℤ :=
  (∑ i : Fin d, L.h (sf.yRay i)) - sf.b * L.h sf.xRay

/-- Mass identity in integer coordinates: `∑ i, y_i(p) = a_L + b * x(p)`. -/
lemma mass_sum (sf : SimplexFacet F) (L : SmoothPolytopeD F) (p : Fin d → ℤ) :
    ∑ i : Fin d, D L (sf.yRay i) p = sf.a L + sf.b * D L sf.xRay p := by
  unfold D a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin d, intPairing (F.ray (sf.yRay i)) p
      = sf.b * intPairing (F.ray sf.xRay) p := by
    unfold intPairing
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin d, ∑ i : Fin d, F.ray (sf.yRay i) k * p k
        = (sf.b * F.ray sf.xRay k) * p k := by
      intro k
      rw [← Finset.sum_mul]
      have hk := congrFun sf.ray_sum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [hk]
    rw [Finset.sum_congr rfl fun k _ => hsum k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hpair]; ring

/-- Mass identity in real coordinates: `∑ i, y_i(x) = a_L + b * x`. -/
lemma mass_sum_real (sf : SimplexFacet F) (L : SmoothPolytopeD F) (x : Fin d → ℝ) :
    ∑ i : Fin d, DR L (sf.yRay i) x = (sf.a L : ℝ) + (sf.b : ℝ) * DR L sf.xRay x := by
  unfold DR a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ i : Fin d, pairing (toReal (F.ray (sf.yRay i))) x
      = (sf.b : ℝ) * pairing (toReal (F.ray sf.xRay)) x := by
    rw [← pairing_sum_left, ← toReal_sum, sf.ray_sum, toReal_smul, pairing_smul_left]
  rw [hpair]
  push_cast
  ring

lemma a_pos (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) :
    1 ≤ sf.a L := by
  have hlt := L.vertex_strict (sf.baseCone j) (sf.yRay j) (sf.yRay_not_mem j)
  have hsum := sf.mass_sum L (L.vertex (sf.baseCone j))
  have hx0 : D L sf.xRay (L.vertex (sf.baseCone j)) = 0 := by
    rw [← sf.coneRays_xIdx j, D_tight]
  have hy0 : ∀ i : Fin d, i ≠ j → D L (sf.yRay i) (L.vertex (sf.baseCone j)) = 0 := by
    intro i hij
    rw [← sf.coneRays_yIdx j i hij, D_tight]
  rw [hx0, mul_zero, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
  have hrest : ∑ i ∈ Finset.univ.erase j, D L (sf.yRay i) (L.vertex (sf.baseCone j)) = 0 :=
    Finset.sum_eq_zero fun i hi => hy0 i (Finset.mem_erase.mp hi).1
  rw [hrest, add_zero] at hsum
  unfold D at hsum
  omega

/-- Far endpoint cone of the pure `j`-axis. -/
def topCone (sf : SimplexFacet F) (j : Fin d) : F.ConeIdx :=
  F.adj (sf.baseCone j) (sf.xIdx j)

/-- Lattice length of the pure `j`-axis on polytope `L`. -/
def axisLen (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) : ℤ :=
  L.edgeLength (sf.baseCone j) (sf.xIdx j)

lemma axisLen_pos (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) :
    1 ≤ sf.axisLen L j :=
  L.edgeLength_pos (sf.baseCone j) (sf.xIdx j)

/-- Terminal facet ray at the far endpoint of the pure `j`-axis (pure fan data). -/
def termRay (sf : SimplexFacet F) (j : Fin d) : F.RayIdx :=
  oppRay F (sf.baseCone j) (sf.xIdx j)

/-- Fan-invariant receiver coefficient `β_i^j` in Eq. (3), with `β_j^j = 0`. -/
def β (sf : SimplexFacet F) (j i : Fin d) : ℤ :=
  if i = j then 0
  else -E F (sf.termRay j) (F.edgeStep (sf.baseCone j) (sf.basePerm j i))

@[simp] lemma β_self (sf : SimplexFacet F) (j : Fin d) : sf.β j j = 0 := by
  simp [β]

/-- Pure `j`-axis point at real height `t`. -/
def purePtR (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) (t : ℝ) : Fin d → ℝ :=
  toReal (L.vertex (sf.baseCone j)) + t • toReal (F.edgeStep (sf.baseCone j) (sf.xIdx j))

lemma purePtR_mem (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d)
    {t : ℝ} (ht0 : 0 ≤ t) (htle : t ≤ (sf.axisLen L j : ℝ)) :
    sf.purePtR L j t ∈ L.toSet :=
  edge_point_mem L (sf.baseCone j) (sf.xIdx j) ht0 htle

@[simp] lemma DR_xRay_purePtR (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) (t : ℝ) :
    DR L sf.xRay (sf.purePtR L j t) = t := by
  unfold purePtR
  rw [DR_add_smul_int, ← sf.coneRays_xIdx j, DR_tight]
  dsimp only [E]
  rw [F.intPairing_coneRay_edgeStep]
  simp

lemma DR_yRay_purePtR_ne (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j i : Fin d)
    (hij : i ≠ j) (t : ℝ) :
    DR L (sf.yRay i) (sf.purePtR L j t) = 0 := by
  unfold purePtR
  rw [DR_add_smul_int, ← sf.coneRays_yIdx j i hij, DR_tight]
  dsimp only [E]
  rw [F.intPairing_coneRay_edgeStep]
  have hne : sf.basePerm j i ≠ sf.xIdx j := by
    intro h; exact hij ((sf.basePerm j).injective h)
  simp [hne]

lemma DR_yRay_purePtR_self (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) (t : ℝ) :
    DR L (sf.yRay j) (sf.purePtR L j t) = (sf.a L : ℝ) + (sf.b : ℝ) * t := by
  have hsum := sf.mass_sum_real L (sf.purePtR L j t)
  rw [sf.DR_xRay_purePtR, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
  have hrest : ∑ i ∈ Finset.univ.erase j, DR L (sf.yRay i) (sf.purePtR L j t) = 0 :=
    Finset.sum_eq_zero fun i hi => sf.DR_yRay_purePtR_ne L j i (Finset.mem_erase.mp hi).1 t
  linarith

lemma topCone_vertex_eq_purePtR (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) :
    toReal (L.vertex (sf.topCone j)) = sf.purePtR L j (sf.axisLen L j : ℝ) := by
  unfold topCone purePtR axisLen
  rw [L.vertex_adj_eq, toReal_add, toReal_smul]

@[simp] lemma D_xRay_topCone (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) :
    D L sf.xRay (L.vertex (sf.topCone j)) = sf.axisLen L j := by
  have h := sf.DR_xRay_purePtR L j (sf.axisLen L j : ℝ)
  rw [← sf.topCone_vertex_eq_purePtR, DR_toReal] at h
  exact_mod_cast h

lemma D_yRay_topCone_ne (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j i : Fin d) (hij : i ≠ j) :
    D L (sf.yRay i) (L.vertex (sf.topCone j)) = 0 := by
  have h := sf.DR_yRay_purePtR_ne L j i hij (sf.axisLen L j : ℝ)
  rw [← sf.topCone_vertex_eq_purePtR, DR_toReal] at h
  exact_mod_cast h

lemma D_yRay_topCone_self (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) :
    D L (sf.yRay j) (L.vertex (sf.topCone j)) = sf.a L + sf.b * sf.axisLen L j := by
  have h := sf.DR_yRay_purePtR_self L j (sf.axisLen L j : ℝ)
  rw [← sf.topCone_vertex_eq_purePtR, DR_toReal] at h
  exact_mod_cast h

/-- Full-layer membership: if every pure axis extends to real height `m ≥ 0` with `a_L + b*m > 0`,
    then every nonnegative mass vector `Y` summing to `a_L + b*m` occurs in `L.toSet` at `x = m`. -/
lemma mem_full_layer (sf : SimplexFacet F) (L : SmoothPolytopeD F)
    {m : ℝ} (hm0 : 0 ≤ m) (hfull : ∀ k : Fin d, m ≤ (sf.axisLen L k : ℝ))
    (htot : 0 < (sf.a L : ℝ) + (sf.b : ℝ) * m)
    (Y : Fin d → ℝ) (hY0 : ∀ k, 0 ≤ Y k)
    (hYsum : ∑ k : Fin d, Y k = (sf.a L : ℝ) + (sf.b : ℝ) * m) :
    ∃ pt ∈ L.toSet, DR L sf.xRay pt = m ∧ ∀ k : Fin d, DR L (sf.yRay k) pt = Y k := by
  let A : ℝ := (sf.a L : ℝ) + (sf.b : ℝ) * m
  have hA_ne : A ≠ 0 := ne_of_gt htot
  let w : Fin d → ℝ := fun k => Y k / A
  have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w k :=
    fun k _ => div_nonneg (hY0 k) (le_of_lt htot)
  have hw_sum : ∑ k : Fin d, w k = 1 := by
    dsimp only [w]; rw [← Finset.sum_div, hYsum, div_self hA_ne]
  let pt : Fin d → ℝ := ∑ k : Fin d, w k • sf.purePtR L k m
  refine ⟨pt, L.convex_toSet.sum_mem hw0 hw_sum (fun k _ => sf.purePtR_mem L k hm0 (hfull k)),
    ?_, ?_⟩
  · dsimp only [pt]
    rw [DR_sum_convex Finset.univ L sf.xRay w hw_sum]
    simp only [sf.DR_xRay_purePtR]
    rw [← Finset.sum_mul, hw_sum, one_mul]
  · intro j
    dsimp only [pt]
    rw [DR_sum_convex Finset.univ L (sf.yRay j) w hw_sum]
    have hterm : ∀ k : Fin d, w k * DR L (sf.yRay j) (sf.purePtR L k m)
        = if k = j then Y j else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left rfl, sf.DR_yRay_purePtR_self]
        dsimp only [w, A]
        exact div_mul_cancel₀ _ hA_ne
      · rw [ite_eq_right hkj, sf.DR_yRay_purePtR_ne L k j (Ne.symm hkj), mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp

/-- Integer lattice-point lifting for a simplex facet: any real point in `L.toSet` with integer
    `x`-height and integer masses `Y` is a lattice point `InP L p`. -/
lemma exists_int_of_real_slice (sf : SimplexFacet F) (L : SmoothPolytopeD F) [Nonempty (Fin d)]
    {m : ℤ} {Y : Fin d → ℤ}
    (hreal : ∃ pt ∈ L.toSet, DR L sf.xRay pt = (m : ℝ) ∧ ∀ k : Fin d, DR L (sf.yRay k) pt = (Y k : ℝ)) :
    ∃ p : Fin d → ℤ, InP L p ∧ D L sf.xRay p = m ∧ ∀ k : Fin d, D L (sf.yRay k) p = Y k := by
  obtain ⟨pt, hptL, hptx, hpty⟩ := hreal
  let j0 : Fin d := Classical.arbitrary (Fin d)
  let coords : Fin d → ℤ := fun l =>
    let i := (sf.basePerm j0).symm l
    if i = j0 then m else Y i
  have hcoords : ∀ l : Fin d, DR L (F.coneRays (sf.baseCone j0) l) pt = (coords l : ℝ) := by
    intro l
    set i := (sf.basePerm j0).symm l
    have hl : l = sf.basePerm j0 i := ((sf.basePerm j0).apply_symm_apply l).symm
    have hray : F.coneRays (sf.baseCone j0) l = if i = j0 then sf.xRay else sf.yRay i := by
      conv_lhs => rw [hl]
      exact sf.baseCone_ray j0 i
    rw [hray]
    dsimp only [coords]
    split_ifs with h
    · exact hptx
    · exact hpty i
  obtain ⟨heq, hinP⟩ := inP_of_mem_toSet_int_slacks hptL coords hcoords
  refine ⟨chartPt L (sf.baseCone j0) coords, hinP, ?_, ?_⟩
  · have h : (D L sf.xRay (chartPt L (sf.baseCone j0) coords) : ℝ) = (m : ℝ) := by
      rw [← DR_toReal, heq, hptx]
    exact_mod_cast h
  · intro k
    have h : (D L (sf.yRay k) (chartPt L (sf.baseCone j0) coords) : ℝ) = (Y k : ℝ) := by
      rw [← DR_toReal, heq, hpty k]
    exact_mod_cast h

/-- **Eq. (3) (`firstbound`) unconditionally on any polytope `L`:**
    `DR L (sf.termRay j) x = axisLen L j - x + ∑_i β_i^j y_i`. -/
lemma DR_termRay_eq (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) (x : Fin d → ℝ) :
    DR L (sf.termRay j) x = (sf.axisLen L j : ℝ) - DR L sf.xRay x +
      ∑ i : Fin d, (sf.β j i : ℝ) * DR L (sf.yRay i) x := by
  unfold termRay axisLen
  rw [DR_oppRay_eq L (sf.baseCone j) (sf.xIdx j) x, sf.coneRays_xIdx j]
  congr 1
  have hsum_j : ∑ i : Fin d, (sf.β j i : ℝ) * DR L (sf.yRay i) x
      = ∑ i ∈ Finset.univ.erase j, (sf.β j i : ℝ) * DR L (sf.yRay i) x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sf.β_self, Int.cast_zero, zero_mul, zero_add]
  rw [hsum_j]
  refine Finset.sum_bij (fun l _ => (sf.basePerm j).symm l) ?_ ?_ ?_ ?_
  · intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have : l = sf.xIdx j := by
      calc l = sf.basePerm j ((sf.basePerm j).symm l) := ((sf.basePerm j).apply_symm_apply l).symm
        _ = sf.basePerm j j := by rw [heq]
    exact (Finset.mem_erase.mp hl).1 this
  · intro l₁ _ l₂ _ h; exact (sf.basePerm j).symm.injective h
  · intro i hi
    refine ⟨sf.basePerm j i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      (sf.basePerm j).symm_apply_apply i⟩
    intro heq
    exact (Finset.mem_erase.mp hi).1 ((sf.basePerm j).injective heq)
  · intro l hl
    set i := (sf.basePerm j).symm l
    have hl_eq : sf.basePerm j i = l := (sf.basePerm j).apply_symm_apply l
    have hij : i ≠ j := by
      intro heq
      exact (Finset.mem_erase.mp hl).1 (by rw [← hl_eq, heq]; rfl)
    have hray : F.coneRays (sf.baseCone j) l = sf.yRay i := by
      rw [← hl_eq, sf.coneRays_yIdx j i hij]
    rw [hray]
    unfold β termRay
    simp only [hij, ↓reduceIte, hl_eq]
    push_cast; rfl

/-- Integer version of Eq. (3) (`DR_termRay_eq`). -/
lemma D_termRay_eq (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d) (p : Fin d → ℤ) :
    D L (sf.termRay j) p = sf.axisLen L j - D L sf.xRay p +
      ∑ i : Fin d, sf.β j i * D L (sf.yRay i) p := by
  have h := sf.DR_termRay_eq L j (toReal p)
  simp only [DR_toReal] at h
  have hcast : ((D L (sf.termRay j) p : ℤ) : ℝ) =
      ((sf.axisLen L j - D L sf.xRay p + ∑ i : Fin d, sf.β j i * D L (sf.yRay i) p : ℤ) : ℝ) := by
    simpa [Int.cast_sum] using h
  exact_mod_cast hcast

/-- Minkowski-sum version of Eq. (3) on `P.add Q`. -/
lemma D_termRay_add (sf : SimplexFacet F) (P Q : SmoothPolytopeD F) (j : Fin d) (z : Fin d → ℤ) :
    D (P.add Q) (sf.termRay j) z = sf.axisLen P j + sf.axisLen Q j - D (P.add Q) sf.xRay z +
      ∑ i : Fin d, sf.β j i * D (P.add Q) (sf.yRay i) z := by
  have hPQ := sf.D_termRay_eq (P.add Q) j z
  have hlen : sf.axisLen (P.add Q) j = sf.axisLen P j + sf.axisLen Q j := by
    simp only [axisLen, SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]
    ring
  rw [hlen] at hPQ
  exact hPQ

/-- **Lemma `onestep` Part (1) and Part (3) (Stopping group & common-fan invariance):**
    Suppose all pure axes of `L` extend to height `m = sf.axisLen L j` with `0 < sf.a L + sf.b * m`.
    Then:
    1. `sf.β j i ≥ 0` for all `i : Fin d`.
    2. `sf.β j i = 0 ↔ (sf.axisLen L i = m ∧ sf.termRay i = sf.termRay j)`.
    3. Common-fan invariance: whenever `sf.β j i = 0`, for EVERY polytope `Q : SmoothPolytopeD F`
       on the same fan `F`, `sf.termRay i = sf.termRay j`, `sf.β i = sf.β j`, and
       `sf.axisLen Q i = sf.axisLen Q j`. -/
theorem one_step_terminal_facet (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j : Fin d)
    (hfull : ∀ i : Fin d, sf.axisLen L j ≤ sf.axisLen L i)
    (hpos : 0 < sf.a L + sf.b * sf.axisLen L j) :
    (∀ i : Fin d, 0 ≤ sf.β j i) ∧
    (∀ i : Fin d, sf.β j i = 0 ↔ (sf.axisLen L i = sf.axisLen L j ∧ sf.termRay i = sf.termRay j)) ∧
    (∀ i : Fin d, sf.β j i = 0 → ∀ Q : SmoothPolytopeD F,
      sf.termRay i = sf.termRay j ∧ sf.β i = sf.β j ∧ sf.axisLen Q i = sf.axisLen Q j) := by
  set m := sf.axisLen L j
  have hm_pos : 1 ≤ m := sf.axisLen_pos L j
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have heval_pure : ∀ i : Fin d,
      DR L (sf.termRay j) (sf.purePtR L i (m : ℝ))
        = (sf.β j i : ℝ) * ((sf.a L : ℝ) + (sf.b : ℝ) * (m : ℝ)) := by
    intro i
    rw [sf.DR_termRay_eq, sf.DR_xRay_purePtR, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ k ∈ Finset.univ.erase i, (sf.β j k : ℝ) * DR L (sf.yRay k) (sf.purePtR L i (m : ℝ))
        = 0 := Finset.sum_eq_zero fun k hk => by
      rw [sf.DR_yRay_purePtR_ne L i k (Finset.mem_erase.mp hk).1, mul_zero]
    rw [hrest, add_zero, sf.DR_yRay_purePtR_self]
    ring
  have hβ_nonneg : ∀ i : Fin d, 0 ≤ sf.β j i := by
    intro i
    have hmem : sf.purePtR L i (m : ℝ) ∈ L.toSet :=
      sf.purePtR_mem L i hm0 (by exact_mod_cast hfull i)
    have hnonneg : 0 ≤ DR L (sf.termRay j) (sf.purePtR L i (m : ℝ)) :=
      mem_toSet_iff_DR.mp hmem (sf.termRay j)
    rw [heval_pure i] at hnonneg
    have hpos_r : (0 : ℝ) < (sf.a L : ℝ) + (sf.b : ℝ) * (m : ℝ) := by exact_mod_cast hpos
    have hβ_r : (0 : ℝ) ≤ (sf.β j i : ℝ) := nonneg_of_mul_nonneg_left hnonneg hpos_r
    exact_mod_cast hβ_r
  have hterm_pos_base : ∀ i : Fin d, 0 < D L (sf.termRay j) (L.vertex (sf.baseCone i)) := by
    intro i
    rw [sf.D_termRay_eq]
    have hx0 : D L sf.xRay (L.vertex (sf.baseCone i)) = 0 := by
      rw [← sf.coneRays_xIdx i, D_tight]
    have hy0 : ∀ k : Fin d, k ≠ i → D L (sf.yRay k) (L.vertex (sf.baseCone i)) = 0 := by
      intro k hki; rw [← sf.coneRays_yIdx i k hki, D_tight]
    rw [hx0, sub_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ k ∈ Finset.univ.erase i, sf.β j k * D L (sf.yRay k) (L.vertex (sf.baseCone i))
        = 0 := Finset.sum_eq_zero fun k hk => by rw [hy0 k (Finset.mem_erase.mp hk).1, mul_zero]
    rw [hrest, add_zero]
    have hyi_nonneg : 0 ≤ D L (sf.yRay i) (L.vertex (sf.baseCone i)) :=
      (inP_iff.mpr (L.vertex_mem (sf.baseCone i))) (sf.yRay i)
    have hmul : 0 ≤ sf.β j i * D L (sf.yRay i) (L.vertex (sf.baseCone i)) :=
      mul_nonneg (hβ_nonneg i) hyi_nonneg
    omega
  have hiff : ∀ i : Fin d,
      sf.β j i = 0 ↔ (sf.axisLen L i = m ∧ sf.termRay i = sf.termRay j) := by
    intro i
    constructor
    · intro hβ0
      have htop_eval : D L (sf.termRay j) (L.vertex (sf.topCone i)) = m - sf.axisLen L i := by
        rw [sf.D_termRay_eq, sf.D_xRay_topCone, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          hβ0, zero_mul, zero_add]
        have hrest : ∑ k ∈ Finset.univ.erase i, sf.β j k * D L (sf.yRay k) (L.vertex (sf.topCone i))
            = 0 := Finset.sum_eq_zero fun k hk => by
          rw [sf.D_yRay_topCone_ne L i k (Finset.mem_erase.mp hk).1, mul_zero]
        rw [hrest, add_zero]
      have hnonneg : 0 ≤ D L (sf.termRay j) (L.vertex (sf.topCone i)) :=
        (inP_iff.mpr (L.vertex_mem (sf.topCone i))) (sf.termRay j)
      have hlen_le : sf.axisLen L i ≤ m := by omega
      have hlen_eq : sf.axisLen L i = m := le_antisymm hlen_le (hfull i)
      have hzero : D L (sf.termRay j) (L.vertex (sf.topCone i)) = 0 := by omega
      have hray : sf.termRay j = sf.termRay i :=
        eq_oppRay_of_tight_adj (hterm_pos_base i) hzero
      exact ⟨hlen_eq, hray.symm⟩
    · rintro ⟨hlen_eq, hray_eq⟩
      have hzero : D L (sf.termRay j) (L.vertex (sf.topCone i)) = 0 := by
        rw [← hray_eq]
        exact D_tight L (sf.topCone i) (oppIdx F (sf.baseCone i) (sf.xIdx i))
      have heval : D L (sf.termRay j) (L.vertex (sf.topCone i))
          = m - sf.axisLen L i + sf.β j i * (sf.a L + sf.b * sf.axisLen L i) := by
        rw [sf.D_termRay_eq, sf.D_xRay_topCone, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          sf.D_yRay_topCone_self]
        have hrest : ∑ k ∈ Finset.univ.erase i, sf.β j k * D L (sf.yRay k) (L.vertex (sf.topCone i))
            = 0 := Finset.sum_eq_zero fun k hk => by
          rw [sf.D_yRay_topCone_ne L i k (Finset.mem_erase.mp hk).1, mul_zero]
        rw [hrest, add_zero]
      rw [hlen_eq, sub_self, zero_add] at heval
      rw [hzero] at heval
      have hprod : sf.β j i * (sf.a L + sf.b * m) = 0 := heval.symm
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact h0
      · omega
  have hcommon : ∀ i : Fin d, sf.β j i = 0 → ∀ Q : SmoothPolytopeD F,
      sf.termRay i = sf.termRay j ∧ sf.β i = sf.β j ∧ sf.axisLen Q i = sf.axisLen Q j := by
    intro i hβ0 Q
    have hray_eq : sf.termRay i = sf.termRay j := ((hiff i).mp hβ0).2
    have hlenQ : sf.axisLen Q i = sf.axisLen Q j := by
      have hzero : D Q (sf.termRay j) (Q.vertex (sf.topCone i)) = 0 := by
        rw [← hray_eq]
        exact D_tight Q (sf.topCone i) (oppIdx F (sf.baseCone i) (sf.xIdx i))
      rw [sf.D_termRay_eq, sf.D_xRay_topCone, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        hβ0, zero_mul, zero_add] at hzero
      have hrest : ∑ k ∈ Finset.univ.erase i, sf.β j k * D Q (sf.yRay k) (Q.vertex (sf.topCone i))
          = 0 := Finset.sum_eq_zero fun k hk => by
        rw [sf.D_yRay_topCone_ne Q i k (Finset.mem_erase.mp hk).1, mul_zero]
      rw [hrest, add_zero] at hzero
      omega
    have hβ_eq : sf.β i = sf.β j := by
      funext k
      by_cases hki : k = i
      · subst hki; rw [sf.β_self, hβ0]
      · let p := Q.vertex (sf.baseCone i) + F.edgeStep (sf.baseCone i) (sf.basePerm i k)
        have hp_x : D Q sf.xRay p = 0 := by
          dsimp only [p]
          rw [D_add, ← sf.coneRays_xIdx i, D_tight, zero_sub]
          dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]
          have hne : sf.xIdx i ≠ sf.basePerm i k := fun h => hki ((sf.basePerm i).injective h.symm)
          simp [hne]
        have hp_y : ∀ r : Fin d, r ≠ i → D Q (sf.yRay r) p = if r = k then 1 else 0 := by
          intro r hri
          dsimp only [p]
          rw [D_add, ← sf.coneRays_yIdx i r hri, D_tight, zero_sub]
          dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]
          by_cases hrk : r = k
          · subst hrk; simp
          · have hne : sf.basePerm i r ≠ sf.basePerm i k := fun h => hrk ((sf.basePerm i).injective h)
            simp [hrk, hne]
        have heq1 : D Q (sf.termRay i) p = sf.axisLen Q i + sf.β i k := by
          rw [sf.D_termRay_eq, hp_x, sub_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            sf.β_self, zero_mul, zero_add]
          have hterm : ∀ r ∈ Finset.univ.erase i, sf.β i r * D Q (sf.yRay r) p
              = if r = k then sf.β i k else 0 := by
            intro r hr
            rw [hp_y r (Finset.mem_erase.mp hr).1]
            split_ifs with h
            · subst h; ring
            · ring
          rw [Finset.sum_congr rfl hterm]
          have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩
          simp [hk_mem]
        have heq2 : D Q (sf.termRay j) p = sf.axisLen Q j + sf.β j k := by
          rw [sf.D_termRay_eq, hp_x, sub_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            hβ0, zero_mul, zero_add]
          have hterm : ∀ r ∈ Finset.univ.erase i, sf.β j r * D Q (sf.yRay r) p
              = if r = k then sf.β j k else 0 := by
            intro r hr
            rw [hp_y r (Finset.mem_erase.mp hr).1]
            split_ifs with h
            · subst h; ring
            · ring
          rw [Finset.sum_congr rfl hterm]
          have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩
          simp [hk_mem]
        rw [hray_eq] at heq1
        omega
    exact ⟨hray_eq, hβ_eq, hlenQ⟩
  exact ⟨hβ_nonneg, hiff, hcommon⟩

/-- **Lemma `onestep` Part (2a) (Releasing a positive receiver at a terminal vertex):**
    If `1 ≤ sf.β j i`, releasing `yRay i` at `topCone j` by `1 / sf.β j i ≤ 1` of the primitive
    edge step reaches `x = sf.axisLen L j + 1` in `L.toSet` with `y_i = 1 / sf.β j i ≤ 1` and
    `y_k = 0` for all `k ∉ {j, i}` (and `DR L (sf.termRay j) = 0`). -/
lemma one_step_release_step (sf : SimplexFacet F) (L : SmoothPolytopeD F) (j i : Fin d)
    (hβ : 1 ≤ sf.β j i) :
    ∃ pt ∈ L.toSet,
      DR L sf.xRay pt = (sf.axisLen L j : ℝ) + 1 ∧
      DR L (sf.termRay j) pt = 0 ∧
      DR L (sf.yRay i) pt = 1 / (sf.β j i : ℝ) ∧
      (∀ k : Fin d, k ≠ j → k ≠ i → DR L (sf.yRay k) pt = 0) := by
  have hij : i ≠ j := by
    intro h; subst h; rw [sf.β_self] at hβ; omega
  have hpi_ne : sf.basePerm j i ≠ sf.xIdx j := fun h => hij ((sf.basePerm j).injective h)
  obtain ⟨mi, hmi⟩ := F.adj_shares (sf.baseCone j) (sf.xIdx j) (sf.basePerm j i) hpi_ne
  rw [sf.coneRays_yIdx j i hij] at hmi
  have hβ_r : (1 : ℝ) ≤ (sf.β j i : ℝ) := by exact_mod_cast hβ
  have hβ_pos : (0 : ℝ) < (sf.β j i : ℝ) := by linarith
  let lam : ℝ := 1 / (sf.β j i : ℝ)
  have hlam0 : 0 ≤ lam := div_nonneg zero_le_one (le_of_lt hβ_pos)
  have hlam1 : lam ≤ 1 := (div_le_one hβ_pos).mpr hβ_r
  let pt : Fin d → ℝ := toReal (L.vertex (sf.topCone j)) + lam • toReal (F.edgeStep (sf.topCone j) mi)
  have hpt_mem : pt ∈ L.toSet := by
    have hlen1 : (1 : ℝ) ≤ (L.edgeLength (sf.topCone j) mi : ℝ) := by
      exact_mod_cast L.edgeLength_pos (sf.topCone j) mi
    exact edge_point_mem L (sf.topCone j) mi hlam0 (hlam1.trans hlen1)
  have hpt_yi : DR L (sf.yRay i) pt = lam := by
    dsimp only [pt, topCone]
    rw [DR_add_smul_int, ← hmi, DR_tight]
    dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]
    simp
  have hpt_term : DR L (sf.termRay j) pt = 0 := by
    dsimp only [pt, topCone, termRay, oppRay]
    rw [DR_add_smul_int, DR_tight]
    dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]
    have hne : oppIdx F (sf.baseCone j) (sf.xIdx j) ≠ mi := by
      intro heq
      have h1 : sf.termRay j = sf.yRay i := by
        unfold termRay oppRay; rw [heq, hmi]
      exact oppRay_ne_coneRays F (sf.baseCone j) (sf.xIdx j) (sf.basePerm j i)
        (by rw [sf.coneRays_yIdx j i hij, ← h1]; rfl)
    simp [hne]
  have hpt_yk : ∀ k : Fin d, k ≠ j → k ≠ i → DR L (sf.yRay k) pt = 0 := by
    intro k hkj hki
    have hpk_ne : sf.basePerm j k ≠ sf.xIdx j := fun h => hkj ((sf.basePerm j).injective h)
    obtain ⟨mk, hmk⟩ := F.adj_shares (sf.baseCone j) (sf.xIdx j) (sf.basePerm j k) hpk_ne
    rw [sf.coneRays_yIdx j k hkj] at hmk
    dsimp only [pt, topCone]
    rw [DR_add_smul_int, ← hmk, DR_tight]
    dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]
    have hne : mk ≠ mi := by
      intro heq
      rw [heq, hmi] at hmk
      exact hki (sf.yRay_injective hmk.symm)
    simp [hne]
  have hpt_x : DR L sf.xRay pt = (sf.axisLen L j : ℝ) + 1 := by
    have heq := sf.DR_termRay_eq L j pt
    rw [hpt_term] at heq
    have hsum : ∑ k : Fin d, (sf.β j k : ℝ) * DR L (sf.yRay k) pt = 1 := by
      have hterm : ∀ k : Fin d, (sf.β j k : ℝ) * DR L (sf.yRay k) pt = if k = i then 1 else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; rw [ite_eq_right (Ne.symm hij), sf.β_self, Int.cast_zero, zero_mul]
        · by_cases hki : k = i
          · subst hki; rw [ite_eq_left rfl, hpt_yi]; dsimp only [lam]
            exact mul_one_div_cancel (ne_of_gt hβ_pos)
          · rw [ite_eq_right hki, hpt_yk k hkj hki, mul_zero]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      simp
    rw [hsum] at heq
    linarith
  exact ⟨pt, hpt_mem, hpt_x, hpt_term, hpt_yi, hpt_yk⟩

/-- The stopping-group equivalence relation at layer `m` on `L`:
    two labels are in the same stopping group at `m` iff they are equal OR both stop at `m`
    on the same terminal facet. -/
def sameStopGroup (sf : SimplexFacet F) (L : SmoothPolytopeD F) (m : ℤ) (j₁ j₂ : Fin d) : Prop :=
  j₁ = j₂ ∨ (sf.axisLen L j₁ = m ∧ sf.axisLen L j₂ = m ∧ sf.termRay j₁ = sf.termRay j₂)

/-- **Lemma `onestep` Part (2b) (One-step transfer at `x = m + 1` via `transfer_test`):**
    Suppose layer `m ≥ 0` is full (`∀ k, m ≤ sf.axisLen L k`) with `0 < sf.a L + sf.b * m`.
    Let `Y : Fin d → ℝ` be a nonnegative mass vector summing to `a_L + b * (m + 1)`.
    If there exist two labels `k₁, k₂` with `1 ≤ Y k₁`, `1 ≤ Y k₂` lying in DIFFERENT stopping
    groups at `m` (`¬ sf.sameStopGroup L m k₁ k₂`), then `Y` occurs in the section `x = m + 1`. -/
theorem one_step_transfer (sf : SimplexFacet F) (L : SmoothPolytopeD F) (m : ℤ)
    (hm0 : 0 ≤ m)
    (hfull : ∀ k : Fin d, m ≤ sf.axisLen L k)
    (hpos : 0 < sf.a L + sf.b * m)
    (Y : Fin d → ℝ) (hY0 : ∀ k, 0 ≤ Y k)
    (hYsum : ∑ k : Fin d, Y k = (sf.a L : ℝ) + (sf.b : ℝ) * ((m : ℝ) + 1))
    {k₁ k₂ : Fin d} (hYk₁ : 1 ≤ Y k₁) (hYk₂ : 1 ≤ Y k₂)
    (hdiff : ¬ sf.sameStopGroup L m k₁ k₂) :
    ∃ pt ∈ L.toSet, DR L sf.xRay pt = (m : ℝ) + 1 ∧ ∀ k : Fin d, DR L (sf.yRay k) pt = Y k := by
  let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun pt k => DR L (sf.yRay k) pt
  let sliceX : Set (Fin d → ℝ) := {pt ∈ L.toSet | DR L sf.xRay pt = (m : ℝ) + 1}
  let S : Set (Fin d → ℝ) := Φ '' sliceX
  have hslice_comp : IsCompact sliceX := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
    exact L.isCompact_toSet.isClosed.inter (isClosed_eq (continuous_DR L sf.xRay) continuous_const)
  have hΦ_cont : Continuous Φ := continuous_pi fun k => continuous_DR L (sf.yRay k)
  have hS_closed : IsClosed S := (hslice_comp.image hΦ_cont).isClosed
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨x, ⟨hxL, hxx⟩, rfl⟩ _ ⟨y, ⟨hyL, hyx⟩, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, ⟨L.convex_toSet hxL hyL ha hb hab, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, hxx, hyx, ← add_mul, hab, one_mul]
    · ext k
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact DR_convex_comb L (sf.yRay k) hab x y
  have hS_sim : ∀ u ∈ S,
      (∀ k, 0 ≤ u k) ∧ ∑ k : Fin d, u k = (sf.a L : ℝ) + (sf.b : ℝ) * ((m : ℝ) + 1) := by
    rintro _ ⟨pt, ⟨hptL, hptx⟩, rfl⟩
    refine ⟨fun k => mem_toSet_iff_DR.mp hptL _, ?_⟩
    simpa [Φ, hptx] using sf.mass_sum_real L pt
  have hY_mem : Y ∈ S := by
    refine transfer_test hS_conv hS_closed hS_sim Y hY0 hYsum ⟨k₁, by linarith⟩ ?_
    intro j _
    by_cases hlong : m + 1 ≤ sf.axisLen L j
    · have hm1_0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (0 : ℤ) ≤ m + 1 := by omega
        exact_mod_cast this
      have hm1_le : (m : ℝ) + 1 ≤ (sf.axisLen L j : ℝ) := by exact_mod_cast hlong
      refine ⟨Φ (sf.purePtR L j ((m : ℝ) + 1)),
        ⟨sf.purePtR L j ((m : ℝ) + 1), ⟨sf.purePtR_mem L j hm1_0 hm1_le, sf.DR_xRay_purePtR L j _⟩, rfl⟩, ?_⟩
      intro k hkj
      dsimp only [Φ]
      rw [sf.DR_yRay_purePtR_ne L j k hkj]
      exact hY0 k
    · have hj_eq : sf.axisLen L j = m := by have := hfull j; omega
      have hterm := sf.one_step_terminal_facet L j (fun k => hj_eq ▸ hfull k) (hj_eq ▸ hpos)
      have hex_i : ∃ i : Fin d, 1 ≤ sf.β j i ∧ 1 ≤ Y i := by
        by_cases h1 : sf.β j k₁ = 0
        · by_cases h2 : sf.β j k₂ = 0
          · exfalso
            have hk₁ := (hterm.2.1 k₁).mp h1
            have hk₂ := (hterm.2.1 k₂).mp h2
            rw [hj_eq] at hk₁ hk₂
            exact hdiff (Or.inr ⟨hk₁.1, hk₂.1, hk₁.2.trans hk₂.2.symm⟩)
          · have := hterm.1 k₂
            exact ⟨k₂, by omega, hYk₂⟩
        · have := hterm.1 k₁
          exact ⟨k₁, by omega, hYk₁⟩
      obtain ⟨i, hβi, hYi⟩ := hex_i
      obtain ⟨pt, hptL, hptx, _, hptyi, hptyk⟩ := sf.one_step_release_step L j i hβi
      rw [hj_eq] at hptx
      refine ⟨Φ pt, ⟨pt, ⟨hptL, hptx⟩, rfl⟩, ?_⟩
      intro k hkj
      dsimp only [Φ]
      by_cases hki : k = i
      · subst hki
        rw [hptyi]
        have hβr : (1 : ℝ) ≤ (sf.β j k : ℝ) := by exact_mod_cast hβi
        have hdiv : 1 / (sf.β j k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hβr
        linarith
      · rw [hptyk k hkj hki]
        exact hY0 k
  rcases hY_mem with ⟨pt, ⟨hptL, hptx⟩, hpty⟩
  exact ⟨pt, hptL, hptx, fun k => congrFun hpty k⟩

/-- Integer lattice-point corollary of `one_step_transfer`. -/
theorem one_step_transfer_int (sf : SimplexFacet F) (L : SmoothPolytopeD F) (m : ℤ)
    (hm0 : 0 ≤ m)
    (hfull : ∀ k : Fin d, m ≤ sf.axisLen L k)
    (hpos : 0 < sf.a L + sf.b * m)
    (Y : Fin d → ℤ) (hY0 : ∀ k, 0 ≤ Y k)
    (hYsum : ∑ k : Fin d, Y k = sf.a L + sf.b * (m + 1))
    {k₁ k₂ : Fin d} (hYk₁ : 1 ≤ Y k₁) (hYk₂ : 1 ≤ Y k₂)
    (hdiff : ¬ sf.sameStopGroup L m k₁ k₂) :
    ∃ p : Fin d → ℤ, InP L p ∧ D L sf.xRay p = m + 1 ∧ ∀ k : Fin d, D L (sf.yRay k) p = Y k := by
  have : Nonempty (Fin d) := ⟨k₁⟩
  refine sf.exists_int_of_real_slice L ?_
  have hreal := sf.one_step_transfer L m hm0 hfull hpos (fun k => (Y k : ℝ))
    (fun k => by exact_mod_cast hY0 k)
    (by
      have hcast : ((∑ k : Fin d, Y k : ℤ) : ℝ) = ((sf.a L + sf.b * (m + 1) : ℤ) : ℝ) := by
        exact_mod_cast hYsum
      simpa [Int.cast_sum] using hcast)
    (by exact_mod_cast hYk₁) (by exact_mod_cast hYk₂) hdiff
  simpa [Int.cast_add, Int.cast_one] using hreal

/-- **Lemma `onestep` Part (3) (Common positive receiver across a common-fan family):**
    If label `l` stops at a full layer `m_P = sf.axisLen P l` on `P` (`a_P + b*m_P > 0`)
    and `max_P x > m_P`, then there is a single label `s ≠ l` (`1 ≤ sf.β l s`) outside the
    stopping group of `l` such that on EVERY common-fan polytope `Q` with full layer `m_Q ≥ 0`
    (`a_Q + b*m_Q > 0`), `l` and `s` lie in different stopping groups at `m_Q`, so any mass
    vector at `m_Q + 1` with `y_l ≥ 1` and `y_s ≥ 1` occurs in `Q`. -/
theorem one_step_common_receiver (sf : SimplexFacet F) (P : SmoothPolytopeD F) (l : Fin d)
    (hfullP : ∀ k : Fin d, sf.axisLen P l ≤ sf.axisLen P k)
    (hposP : 0 < sf.a P + sf.b * sf.axisLen P l)
    (hgtP : ∃ pt ∈ P.toSet, (sf.axisLen P l : ℝ) < DR P sf.xRay pt) :
    ∃ s : Fin d, s ≠ l ∧ 1 ≤ sf.β l s ∧
      ∀ (Q : SmoothPolytopeD F) (m_Q : ℤ),
        0 ≤ m_Q →
        (∀ k : Fin d, m_Q ≤ sf.axisLen Q k) →
        0 < sf.a Q + sf.b * m_Q →
        ¬ sf.sameStopGroup Q m_Q l s ∧
        ∀ (Y : Fin d → ℝ), (∀ k, 0 ≤ Y k) →
          (∑ k : Fin d, Y k = (sf.a Q : ℝ) + (sf.b : ℝ) * ((m_Q : ℝ) + 1)) →
          1 ≤ Y l → 1 ≤ Y s →
          ∃ pt ∈ Q.toSet, DR Q sf.xRay pt = (m_Q : ℝ) + 1 ∧ ∀ k : Fin d, DR Q (sf.yRay k) pt = Y k := by
  have htermP := sf.one_step_terminal_facet P l hfullP hposP
  have hex_s : ∃ s : Fin d, s ≠ l ∧ 1 ≤ sf.β l s := by
    by_contra hnot
    push Not at hnot
    have hβ0 : ∀ k : Fin d, sf.β l k = 0 := by
      intro k
      by_cases hkl : k = l
      · subst hkl; exact sf.β_self k
      · have hle := hnot k hkl
        have hge := htermP.1 k
        omega
    obtain ⟨pt, hptP, hptgt⟩ := hgtP
    have hnn : 0 ≤ DR P (sf.termRay l) pt := mem_toSet_iff_DR.mp hptP (sf.termRay l)
    rw [sf.DR_termRay_eq] at hnn
    have hsum0 : ∑ k : Fin d, (sf.β l k : ℝ) * DR P (sf.yRay k) pt = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hβ0 k, Int.cast_zero, zero_mul]
    rw [hsum0, add_zero] at hnn
    linarith
  obtain ⟨s, hsl, hβs⟩ := hex_s
  refine ⟨s, hsl, hβs, fun Q m_Q hm_Q hfullQ hposQ => ?_⟩
  have hdiffQ : ¬ sf.sameStopGroup Q m_Q l s := by
    rintro (heq | ⟨hlQ, hsQ, hrayQ⟩)
    · exact hsl heq.symm
    · have htermQ := sf.one_step_terminal_facet Q l (fun k => hlQ ▸ hfullQ k) (hlQ ▸ hposQ)
      have h0 : sf.β l s = 0 := (htermQ.2.1 s).mpr ⟨hsQ.trans hlQ.symm, hrayQ.symm⟩
      omega
  exact ⟨hdiffQ, fun Y hY0 hYsum hYl hYs =>
    sf.one_step_transfer Q m_Q hm_Q hfullQ hposQ Y hY0 hYsum hYl hYs hdiffQ⟩

end SimplexFacet

/-! ### 3. Lemma `multi` (Several height coordinates, Section 5.1) -/

section SeveralHeights

variable {d : ℕ} {F : SmoothFanD d}

/-- **Lemma `multi` (Several height coordinates, Section 5.1):**
    In a smooth lattice polytope `L` with vertex chart `(x_i)_{i ∈ ι}, (y_r)_{r ∈ κ}` at `σ0`
    (`split : ι ⊕ κ ≃ Fin d`), let `X = ∑ i, x_i`, suppose the face `{y = 0}` is the simplex
    `{X ≤ m}` (`m ≥ 1`, i.e. every `x_i`-edge at `σ0` has length `m`) with opposite facet slack
    `W = m - X + ∑ r, β_r y_r` (`β_r ∈ ℤ_{\ge 0}`).
    Given `z_i ≥ 1` summing to `m + 2`, `Y_r ∈ {0} ∪ [1, ∞)` with integer budget
    `B = ∑ r, β_r Y_r`, and the face `F_face = {y_r = 0 : Y_r = 0}`:
    there exists a point of `L` with `x = z` and `y ≤ Y` IF AND ONLY IF
    `B ≥ 2`, `max_{F_face} X ≥ m + 2`, and (when `B = 2`) `max_{F_face ∩ {W = 0}} X ≥ m + 2`. -/
theorem several_height_criteria (L : SmoothPolytopeD F)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σ0 : F.ConeIdx) (split : ι ⊕ κ ≃ Fin d)
    (wRay : F.RayIdx) (m : ℤ) (β : κ → ℤ)
    (hm : 1 ≤ m) (hβ : ∀ r : κ, 0 ≤ β r)
    (hW : ∀ pt : Fin d → ℝ,
      DR L wRay pt = (m : ℝ)
        - (∑ i : ι, DR L (F.coneRays σ0 (split (Sum.inl i))) pt)
        + ∑ r : κ, (β r : ℝ) * DR L (F.coneRays σ0 (split (Sum.inr r))) pt)
    (hedge : ∀ i : ι, L.edgeLength σ0 (split (Sum.inl i)) = m)
    (z : ι → ℝ) (hz1 : ∀ i : ι, 1 ≤ z i) (hz_sum : ∑ i : ι, z i = (m : ℝ) + 2)
    (Y : κ → ℝ) (hY : ∀ r : κ, Y r = 0 ∨ 1 ≤ Y r)
    (hB_int : ∃ B : ℤ, (B : ℝ) = ∑ r : κ, (β r : ℝ) * Y r) :
    let xRay : ι → F.RayIdx := fun i => F.coneRays σ0 (split (Sum.inl i))
    let yRay : κ → F.RayIdx := fun r => F.coneRays σ0 (split (Sum.inr r))
    let F_face : Set (Fin d → ℝ) :=
      {pt ∈ L.toSet | ∀ r : κ, Y r = 0 → DR L (yRay r) pt = 0}
    (∃ pt ∈ L.toSet,
      (∀ i : ι, DR L (xRay i) pt = z i) ∧ (∀ r : κ, DR L (yRay r) pt ≤ Y r)) ↔
    ((2 : ℝ) ≤ ∑ r : κ, (β r : ℝ) * Y r) ∧
    (∃ pt ∈ F_face, (m : ℝ) + 2 ≤ ∑ i : ι, DR L (xRay i) pt) ∧
    (∑ r : κ, (β r : ℝ) * Y r = 2 →
      ∃ pt ∈ F_face, DR L wRay pt = 0 ∧ (m : ℝ) + 2 ≤ ∑ i : ι, DR L (xRay i) pt) := by
  intro xRay yRay F_face
  set B : ℝ := ∑ r : κ, (β r : ℝ) * Y r
  have hY_nonneg : ∀ r : κ, 0 ≤ Y r := fun r => by rcases hY r with h | h <;> linarith
  have hβ_r : ∀ r : κ, (0 : ℝ) ≤ (β r : ℝ) := fun r => by exact_mod_cast hβ r
  constructor
  -- Necessity (`→`)
  · rintro ⟨pt, hptL, hptx, hpty⟩
    have hptF : pt ∈ F_face := by
      refine ⟨hptL, fun r hr0 => ?_⟩
      exact le_antisymm ((hpty r).trans_eq hr0) (mem_toSet_iff_DR.mp hptL (yRay r))
    have hXpt : ∑ i : ι, DR L (xRay i) pt = (m : ℝ) + 2 := by
      rw [Finset.sum_congr rfl fun i _ => hptx i, hz_sum]
    have hW_nn : 0 ≤ DR L wRay pt := mem_toSet_iff_DR.mp hptL wRay
    have hW_le : DR L wRay pt ≤ B - 2 := by
      rw [hW pt, hXpt]
      have hsum_le : ∑ r : κ, (β r : ℝ) * DR L (yRay r) pt ≤ B :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hpty r) (hβ_r r)
      linarith
    refine ⟨by linarith, ⟨pt, hptF, by linarith⟩, fun hB2 => ⟨pt, hptF, by linarith, by linarith⟩⟩
  -- Sufficiency (`←`)
  · rintro ⟨hB2, hmaxF, hmaxW⟩
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hι_ne : (Finset.univ : Finset ι).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ∑ i : ι, z i = 0 := by rw [← Finset.sum_empty (f := z), ← h]
      linarith
    let S_set : Set (Fin d → ℝ) := {pt ∈ F_face | ∑ i : ι, DR L (xRay i) pt = (m : ℝ) + 2}
    -- `S_set` is nonempty: interpolate `L.vertex σ0 ∈ F_face` (at `X = 0`) with `hmaxF`.
    have hS_ne : S_set.Nonempty := by
      obtain ⟨pt_hi, hpt_hiF, hpt_hiX⟩ := hmaxF
      set X_hi : ℝ := ∑ i : ι, DR L (xRay i) pt_hi
      have hX_hi_pos : 0 < X_hi := by linarith
      let t : ℝ := ((m : ℝ) + 2) / X_hi
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hX_hi_pos)
      have ht1 : t ≤ 1 := (div_le_one hX_hi_pos).mpr hpt_hiX
      let pt0 : Fin d → ℝ := (1 - t) • toReal (L.vertex σ0) + t • pt_hi
      refine ⟨pt0, ⟨L.convex_toSet (L.vertex_mem σ0) hpt_hiF.1 (by linarith) ht0 (by ring),
        fun r hr0 => ?_⟩, ?_⟩
      · dsimp only [pt0]
        rw [DR_convex_comb L (yRay r) (by ring), DR_tight L σ0 (split (Sum.inr r)), hpt_hiF.2 r hr0]
        ring
      · dsimp only [pt0]
        have hterm : ∀ i : ι, DR L (xRay i) ((1 - t) • toReal (L.vertex σ0) + t • pt_hi)
            = t * DR L (xRay i) pt_hi := by
          intro i
          rw [DR_convex_comb L (xRay i) (by ring), DR_tight L σ0 (split (Sum.inl i))]
          ring
        rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
        dsimp only [t]
        exact div_mul_cancel₀ _ (ne_of_gt hX_hi_pos)
    let Φ : (Fin d → ℝ) → (ι → ℝ) × (κ → ℝ) :=
      fun pt => (fun i => DR L (xRay i) pt, fun r => DR L (yRay r) pt)
    let K : Set ((ι → ℝ) × (κ → ℝ)) := Φ '' S_set
    let C : Set ((ι → ℝ) × (κ → ℝ)) := {q | q.1 = 0 ∧ ∀ r : κ, 0 ≤ q.2 r}
    -- Show `(z, Y) ∈ K + C` by Hahn–Banach separation.
    have hmem_KC : (z, Y) ∈ K + C := by
      have hS_closed : IsClosed S_set := by
        have hF_closed : IsClosed F_face := by
          have hF_eq : F_face = L.toSet ∩
              {pt : Fin d → ℝ | ∀ r : κ, Y r = 0 → DR L (yRay r) pt = 0} := rfl
          rw [hF_eq]
          refine L.isCompact_toSet.isClosed.inter ?_
          have heq : {pt : Fin d → ℝ | ∀ r : κ, Y r = 0 → DR L (yRay r) pt = 0}
              = ⋂ r : κ, ⋂ (_ : Y r = 0), {pt : Fin d → ℝ | DR L (yRay r) pt = 0} := by
            ext pt; simp
          rw [heq]
          exact isClosed_iInter fun r => isClosed_iInter fun _ =>
            isClosed_eq (continuous_DR L (yRay r)) continuous_const
        exact hF_closed.inter (isClosed_eq
          (continuous_sum_finset Finset.univ (fun i pt => DR L (xRay i) pt)
            fun i _ => continuous_DR L (xRay i)) continuous_const)
      have hS_comp : IsCompact S_set :=
        L.isCompact_toSet.of_isClosed_subset hS_closed (fun _ h => h.1.1)
      have hΦ_cont : Continuous Φ :=
        (continuous_pi fun i => continuous_DR L (xRay i)).prodMk
          (continuous_pi fun r => continuous_DR L (yRay r))
      have hK_comp : IsCompact K := hS_comp.image hΦ_cont
      have hK_conv : Convex ℝ K := by
        rintro _ ⟨x, ⟨⟨hxL, hxF⟩, hxX⟩, rfl⟩ _ ⟨y, ⟨⟨hyL, hyF⟩, hyX⟩, rfl⟩ a b ha hb hab
        refine ⟨a • x + b • y, ⟨⟨L.convex_toSet hxL hyL ha hb hab, fun r hr0 => ?_⟩, ?_⟩, ?_⟩
        · rw [DR_convex_comb L (yRay r) hab, hxF r hr0, hyF r hr0]; ring
        · have hterm : ∀ i : ι, DR L (xRay i) (a • x + b • y)
              = a * DR L (xRay i) x + b * DR L (xRay i) y :=
            fun i => DR_convex_comb L (xRay i) hab x y
          rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, hxX, hyX, ← add_mul, hab, one_mul]
        · ext i
          · exact DR_convex_comb L (xRay i) hab x y
          · exact DR_convex_comb L (yRay i) hab x y
      have hC_closed : IsClosed C := by
        have heq : C = {q : (ι → ℝ) × (κ → ℝ) | q.1 = 0} ∩
            ⋂ r : κ, {q : (ι → ℝ) × (κ → ℝ) | 0 ≤ q.2 r} := by
          ext q; simp [C]
        rw [heq]
        refine (isClosed_eq continuous_fst continuous_const).inter ?_
        exact isClosed_iInter fun r => isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)
      have hC_conv : Convex ℝ C := by
        rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb _
        refine ⟨by simp [hx1, hy1], fun r => ?_⟩
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx2 r)) (mul_nonneg hb (hy2 r))
      have hKC_conv : Convex ℝ (K + C) := hK_conv.add hC_conv
      have hKC_closed : IsClosed (K + C) := isClosed_add_of_isCompact_isClosed hK_comp hC_closed
      by_contra hnot
      obtain ⟨f, t, hf_lt, hf_gt⟩ := geometric_hahn_banach_closed_point hKC_conv hKC_closed hnot
      let c : ι → ℝ := fun i => f (Pi.single i 1, 0)
      let d_coeff : κ → ℝ := fun r => -f (0, Pi.single r 1)
      have hf_eq : ∀ q : (ι → ℝ) × (κ → ℝ),
          f q = (∑ i : ι, c i * q.1 i) - (∑ r : κ, d_coeff r * q.2 r) := by
        intro q
        have hq : q = (∑ i : ι, q.1 i • ((Pi.single i (1 : ℝ), (0 : κ → ℝ)))) +
            (∑ r : κ, q.2 r • (((0 : ι → ℝ), Pi.single r (1 : ℝ)))) := by
          ext k
          · simp [Prod.fst_sum, Pi.single_apply]
          · simp [Prod.snd_sum, Pi.single_apply]
        conv_lhs => rw [hq]
        rw [map_add, map_sum, map_sum]
        have h1 : ∑ i : ι, f (q.1 i • (Pi.single i (1 : ℝ), (0 : κ → ℝ)))
            = ∑ i : ι, c i * q.1 i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        have h2 : ∑ r : κ, f (q.2 r • ((0 : ι → ℝ), Pi.single r (1 : ℝ)))
            = -(∑ r : κ, d_coeff r * q.2 r) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, smul_eq_mul]
          dsimp only [d_coeff]; ring
        rw [h1, h2]; ring
      -- Since `K` is nonempty and `K + C` is bounded above by `t`, every `d_coeff r ≥ 0`.
      have hd_nonneg : ∀ r : κ, 0 ≤ d_coeff r := by
        intro r
        by_contra hneg
        push Not at hneg
        obtain ⟨pt0, hpt0⟩ := hS_ne
        let lam : ℝ := (|t - f (Φ pt0)| + 1) / (-d_coeff r)
        have hlam_pos : 0 < lam := div_pos (by positivity) (by linarith)
        have hmemC : ((0 : ι → ℝ), lam • Pi.single r (1 : ℝ)) ∈ C := by
          refine ⟨rfl, fun k => ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs
          · linarith
          · simp
        have hmemKC : Φ pt0 + ((0 : ι → ℝ), lam • Pi.single r (1 : ℝ)) ∈ K + C :=
          Set.add_mem_add ⟨pt0, hpt0, rfl⟩ hmemC
        have hlt := hf_lt _ hmemKC
        rw [map_add] at hlt
        have hval : f ((0 : ι → ℝ), lam • Pi.single r (1 : ℝ)) = lam * (-d_coeff r) := by
          have hsm : ((0 : ι → ℝ), lam • Pi.single r (1 : ℝ))
              = lam • ((0 : ι → ℝ), Pi.single r (1 : ℝ)) := by ext <;> simp
          rw [hsm, map_smul, smul_eq_mul]
          dsimp only [d_coeff]; ring
        rw [hval] at hlt
        have hcancel : lam * (-d_coeff r) = |t - f (Φ pt0)| + 1 :=
          div_mul_cancel₀ _ (by linarith)
        rw [hcancel] at hlt
        have habs := le_abs_self (t - f (Φ pt0))
        linarith
      -- It suffices to exhibit a point `pt ∈ S_set` with `f (z, Y) ≤ f (Φ pt)`.
      suffices hgood : ∃ pt ∈ S_set, f (z, Y) ≤ f (Φ pt) by
        obtain ⟨pt, hptS, hge⟩ := hgood
        have hmemKC : Φ pt ∈ K + C := by
          rw [← add_zero (Φ pt)]
          exact Set.add_mem_add ⟨pt, hptS, rfl⟩ ⟨rfl, fun _ => le_refl 0⟩
        have hlt := hf_lt _ hmemKC
        linarith
      -- Choose `j : ι` maximizing `c`.
      obtain ⟨j, _, hj_max⟩ := Finset.univ.exists_max_image c hι_ne
      let σ_j : F.ConeIdx := F.adj σ0 (split (Sum.inl j))
      have hD_w_σ0 : D L wRay (L.vertex σ0) = m := by
        have h := hW (toReal (L.vertex σ0))
        simp only [DR_toReal, D_tight, Int.cast_zero, Finset.sum_const_zero, sub_zero,
          mul_zero, add_zero] at h
        exact_mod_cast h
      have hv0_x : ∀ i : ι, D L (xRay i) (L.vertex σ_j) = if i = j then m else 0 := by
        intro i
        dsimp only [σ_j]
        rw [L.vertex_adj_eq, hedge j, D_add, D_tight, E_smul]
        dsimp only [xRay, E]
        rw [F.intPairing_coneRay_edgeStep]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : split (Sum.inl i) ≠ split (Sum.inl j) := by
            intro heq; exact hij (Sum.inl.inj (split.injective heq))
          simp [hij, hne]
      have hv0_y : ∀ r : κ, D L (yRay r) (L.vertex σ_j) = 0 := by
        intro r
        dsimp only [σ_j]
        rw [L.vertex_adj_eq, hedge j, D_add, D_tight, E_smul]
        dsimp only [yRay, E]
        rw [F.intPairing_coneRay_edgeStep]
        have hne : split (Sum.inr r) ≠ split (Sum.inl j) := by
          intro heq; exact Sum.inr_ne_inl (split.injective heq)
        simp [hne]
      have hv0_w : D L wRay (L.vertex σ_j) = 0 := by
        have h := hW (toReal (L.vertex σ_j))
        rw [DR_toReal] at h
        change (D L wRay (L.vertex σ_j) : ℝ) = (m : ℝ)
          - (∑ i : ι, DR L (xRay i) (toReal (L.vertex σ_j)))
          + ∑ r : κ, (β r : ℝ) * DR L (yRay r) (toReal (L.vertex σ_j)) at h
        simp only [DR_toReal, hv0_x, hv0_y, Int.cast_zero, mul_zero, Finset.sum_const_zero,
          add_zero] at h
        have hsum : ∑ i : ι, ((if i = j then m else 0 : ℤ) : ℝ) = (m : ℝ) := by
          have hterm : ∀ i : ι, ((if i = j then m else 0 : ℤ) : ℝ) = if i = j then (m : ℝ) else 0 := by
            intro i; split_ifs <;> simp
          rw [Finset.sum_congr rfl fun i _ => hterm i]; simp
        rw [hsum, sub_self] at h
        exact_mod_cast h
      have hw_opp : wRay = oppRay F σ0 (split (Sum.inl j)) :=
        eq_oppRay_of_tight_adj (by omega) hv0_w
      -- Slot of each `yRay r` inside `σ_j`.
      have hy_slot : ∀ r : κ, ∃ l_r : Fin d, F.coneRays σ_j l_r = yRay r := fun r => by
        have hne : split (Sum.inr r) ≠ split (Sum.inl j) :=
          fun heq => Sum.inr_ne_inl (split.injective heq)
        exact F.adj_shares σ0 (split (Sum.inl j)) (split (Sum.inr r)) hne
      -- Slot of each `xRay i` (`i ≠ j`) inside `σ_j`.
      have hx_slot : ∀ i : ι, i ≠ j → ∃ l_i : Fin d, F.coneRays σ_j l_i = xRay i := fun i hij => by
        have hne : split (Sum.inl i) ≠ split (Sum.inl j) :=
          fun heq => hij (Sum.inl.inj (split.injective heq))
        exact F.adj_shares σ0 (split (Sum.inl j)) (split (Sum.inl i)) hne
      -- Moving from `σ_j` along `l_r` (releasing `yRay r`) keeps `W = 0`, `x_i = 0` (`i ≠ j`),
      -- `y_k = 0` (`k ≠ r`), raises `y_r` by `t`, and raises `x_j` by `t * β r`.
      have hrelease : ∀ (r : κ) (l_r : Fin d), F.coneRays σ_j l_r = yRay r →
          ∀ (t : ℝ),
            let pt := toReal (L.vertex σ_j) + t • toReal (F.edgeStep σ_j l_r)
            DR L wRay pt = 0 ∧
            (∀ k : κ, DR L (yRay k) pt = if k = r then t else 0) ∧
            (∀ i : ι, DR L (xRay i) pt = if i = j then (m : ℝ) + t * (β r : ℝ) else 0) := by
        intro r l_r hl_r t pt
        have hpt_w : DR L wRay pt = 0 := by
          dsimp only [pt]
          rw [hw_opp]
          change DR L (F.coneRays σ_j (oppIdx F σ0 (split (Sum.inl j)))) _ = 0
          rw [DR_add_smul_int, DR_tight]
          dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]
          have hne : oppIdx F σ0 (split (Sum.inl j)) ≠ l_r := by
            intro heq
            have h1 : oppRay F σ0 (split (Sum.inl j)) = yRay r := by
              unfold oppRay; rw [heq]; exact hl_r
            exact oppRay_ne_coneRays F σ0 (split (Sum.inl j)) (split (Sum.inr r)) h1.symm
          simp [hne]
        have hpt_y : ∀ k : κ, DR L (yRay k) pt = if k = r then t else 0 := by
          intro k
          obtain ⟨l_k, hl_k⟩ := hy_slot k
          dsimp only [pt]
          rw [← hl_k, DR_add_smul_int, DR_tight]
          dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]
          by_cases hkr : k = r
          · subst hkr
            have heq : l_k = l_r := F.coneRays_injective σ_j (hl_k.trans hl_r.symm)
            subst heq; simp
          · have hne : l_k ≠ l_r := by
              intro heq
              have h1 : yRay k = yRay r := hl_k.symm.trans (heq ▸ hl_r)
              have h2 := F.coneRays_injective σ0 h1
              exact hkr (Sum.inr.inj (split.injective h2))
            simp [hkr, hne]
        have hpt_x_ne : ∀ i : ι, i ≠ j → DR L (xRay i) pt = 0 := by
          intro i hij
          obtain ⟨l_i, hl_i⟩ := hx_slot i hij
          dsimp only [pt]
          rw [← hl_i, DR_add_smul_int, DR_tight]
          dsimp only [E]
          rw [F.intPairing_coneRay_edgeStep]
          have hne : l_i ≠ l_r := by
            intro heq
            have h1 : xRay i = yRay r := hl_i.symm.trans (heq ▸ hl_r)
            have h2 := F.coneRays_injective σ0 h1
            exact Sum.inl_ne_inr (split.injective h2)
          simp [hne]
        have hpt_xj : DR L (xRay j) pt = (m : ℝ) + t * (β r : ℝ) := by
          have h := hW pt
          rw [hpt_w] at h
          have hsumX : ∑ i : ι, DR L (xRay i) pt = DR L (xRay j) pt := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hrest : ∑ i ∈ Finset.univ.erase j, DR L (xRay i) pt = 0 :=
              Finset.sum_eq_zero fun i hi => hpt_x_ne i (Finset.mem_erase.mp hi).1
            linarith
          have hsumY : ∑ k : κ, (β k : ℝ) * DR L (yRay k) pt = (β r : ℝ) * t := by
            have hterm : ∀ k : κ, (β k : ℝ) * DR L (yRay k) pt = if k = r then (β r : ℝ) * t else 0 := by
              intro k; rw [hpt_y k]; split_ifs with h
              · subst h; rfl
              · ring
            rw [Finset.sum_congr rfl fun k _ => hterm k]; simp
          rw [hsumX, hsumY] at h
          linarith
        refine ⟨hpt_w, hpt_y, fun i => ?_⟩
        by_cases hij : i = j
        · subst hij; simp [hpt_xj]
        · simp [hij, hpt_x_ne i hij]
      -- Let `U = {r : κ | 0 < β r * Y r}`. Since `B ≥ 2`, `U` is nonempty.
      let U : Finset κ := Finset.univ.filter fun r => 0 < (β r : ℝ) * Y r
      have hU_mem : ∀ r : κ, r ∈ U ↔ 1 ≤ β r ∧ 1 ≤ Y r := by
        intro r
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hpos
          have hβpos : 0 < β r := by
            by_contra h; push Not at h
            have h0 : β r = 0 := by have := hβ r; omega
            rw [h0, Int.cast_zero, zero_mul] at hpos; linarith
          have hYpos : 1 ≤ Y r := by
            rcases hY r with h0 | h1
            · rw [h0, mul_zero] at hpos; linarith
            · exact h1
          exact ⟨by omega, hYpos⟩
        · rintro ⟨hβ1, hY1⟩
          have hβ1r : (1 : ℝ) ≤ (β r : ℝ) := by exact_mod_cast hβ1
          positivity
      have hU_ne : U.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hB0 : B = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          have hnotU : r ∉ U := by rw [h]; simp
          have hle : (β r : ℝ) * Y r ≤ 0 := by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotU
            exact hnotU
          exact le_antisymm hle (mul_nonneg (hβ_r r) (hY_nonneg r))
        linarith
      -- Case 1: Some `r ∈ U` has `β r ≥ 2`.
      by_cases hcase1 : ∃ r ∈ U, 2 ≤ β r
      · obtain ⟨r, hrU, hβ2⟩ := hcase1
        obtain ⟨_, hYr1⟩ := (hU_mem r).mp hrU
        obtain ⟨l_r, hl_r⟩ := hy_slot r
        have hβ2r : (2 : ℝ) ≤ (β r : ℝ) := by exact_mod_cast hβ2
        let lam : ℝ := 2 / (β r : ℝ)
        have hlam0 : 0 ≤ lam := div_nonneg (by norm_num) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr hβ2r
        let pt : Fin d → ℝ := toReal (L.vertex σ_j) + lam • toReal (F.edgeStep σ_j l_r)
        have hptL : pt ∈ L.toSet := by
          have hlen1 : (1 : ℝ) ≤ (L.edgeLength σ_j l_r : ℝ) := by
            exact_mod_cast L.edgeLength_pos σ_j l_r
          exact edge_point_mem L σ_j l_r hlam0 (hlam1.trans hlen1)
        obtain ⟨_, hpt_y, hpt_x⟩ := hrelease r l_r hl_r lam
        have hpt_xj : DR L (xRay j) pt = (m : ℝ) + 2 := by
          rw [hpt_x j, ite_eq_left rfl]
          dsimp only [lam]
          rw [div_mul_cancel₀ _ (by linarith)]
        have hpt_X : ∑ i : ι, DR L (xRay i) pt = (m : ℝ) + 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hpt_xj]
          have hrest : ∑ i ∈ Finset.univ.erase j, DR L (xRay i) pt = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [hpt_x i, ite_eq_right (Finset.mem_erase.mp hi).1]
          linarith
        have hpt_F : pt ∈ F_face := by
          refine ⟨hptL, fun k hk0 => ?_⟩
          rw [hpt_y k]
          have hkr : k ≠ r := fun heq => by rw [heq] at hk0; linarith
          simp [hkr]
        refine ⟨pt, ⟨hpt_F, hpt_X⟩, ?_⟩
        rw [hf_eq (z, Y), hf_eq (Φ pt)]
        have hx_ge : ∑ i : ι, c i * z i ≤ ∑ i : ι, c i * DR L (xRay i) pt := by
          have hrhs : ∑ i : ι, c i * DR L (xRay i) pt = c j * ((m : ℝ) + 2) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hpt_xj]
            have hrest : ∑ i ∈ Finset.univ.erase j, c i * DR L (xRay i) pt = 0 :=
              Finset.sum_eq_zero fun i hi => by
                rw [hpt_x i, ite_eq_right (Finset.mem_erase.mp hi).1, mul_zero]
            linarith
          rw [hrhs, ← hz_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hj_max i (Finset.mem_univ i)) (by linarith [hz1 i])
        have hy_le : ∑ k : κ, d_coeff k * DR L (yRay k) pt ≤ ∑ k : κ, d_coeff k * Y k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [hpt_y k]
          split_ifs with hkr
          · subst hkr
            exact mul_le_mul_of_nonneg_left (hlam1.trans hYr1) (hd_nonneg k)
          · rw [mul_zero]; exact mul_nonneg (hd_nonneg k) (hY_nonneg k)
        dsimp only [Φ]
        linarith
      -- Case 2: Every `r ∈ U` has `β r = 1`.
      · push Not at hcase1
        have hβ_U : ∀ r ∈ U, β r = 1 := fun r hr => by
          have h1 := ((hU_mem r).mp hr).1
          have h2 := hcase1 r hr
          omega
        have hB_eq_sumU : B = ∑ k ∈ U, Y k := by
          dsimp only [B]
          rw [← Finset.sum_subset (Finset.subset_univ U)]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [hβ_U k hk, Int.cast_one, one_mul]
          · intro k _ hkU
            have hle : (β k : ℝ) * Y k ≤ 0 := by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hkU
              exact hkU
            exact le_antisymm hle (mul_nonneg (hβ_r k) (hY_nonneg k))
        -- Choose `r ∈ U` minimizing `d_coeff`.
        obtain ⟨r, hrU, hr_min⟩ := U.exists_min_image d_coeff hU_ne
        have hβr1 : β r = 1 := hβ_U r hrU
        obtain ⟨l_r, hl_r⟩ := hy_slot r
        -- Common helper: any `pt ∈ S_set` with `x_i ≤ z_i` (`i ≠ j`), `y_k ≤ Y_k` (`k ≠ r`),
        -- and `W ≤ B - 2` achieves `f (z, Y) ≤ f (Φ pt)`.
        have hfinish : ∀ pt ∈ S_set,
            (∀ i : ι, i ≠ j → DR L (xRay i) pt ≤ z i) →
            (∀ k : κ, k ≠ r → DR L (yRay k) pt ≤ Y k) →
            DR L wRay pt ≤ B - 2 →
            f (z, Y) ≤ f (Φ pt) := by
          intro pt hptS hx_le hy_le hW_le
          rw [hf_eq (z, Y), hf_eq (Φ pt)]
          -- First: `∑ c i * z i ≤ ∑ c i * x_i(pt)`.
          have hx_ge : ∑ i : ι, c i * z i ≤ ∑ i : ι, c i * DR L (xRay i) pt := by
            have hdiff0 : ∑ i : ι, (DR L (xRay i) pt - z i) = 0 := by
              rw [Finset.sum_sub_distrib, hptS.2, hz_sum, sub_self]
            have hshift : ∑ i : ι, (c i * DR L (xRay i) pt - c i * z i)
                = ∑ i : ι, (c i - c j) * (DR L (xRay i) pt - z i) := by
              have h0 : c j * ∑ i : ι, (DR L (xRay i) pt - z i) = 0 := by rw [hdiff0, mul_zero]
              rw [Finset.mul_sum] at h0
              have h1 : ∑ i : ι, (c i - c j) * (DR L (xRay i) pt - z i)
                  = ∑ i : ι, (c i * DR L (xRay i) pt - c i * z i) -
                    ∑ i : ι, c j * (DR L (xRay i) pt - z i) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              linarith
            have hnn : 0 ≤ ∑ i : ι, (c i * DR L (xRay i) pt - c i * z i) := by
              rw [hshift]
              refine Finset.sum_nonneg fun i _ => ?_
              by_cases hij : i = j
              · subst hij; simp
              · exact mul_nonneg_of_nonpos_of_nonpos
                  (sub_nonpos.mpr (hj_max i (Finset.mem_univ i)))
                  (sub_nonpos.mpr (hx_le i hij))
            rw [Finset.sum_sub_distrib] at hnn
            linarith
          -- Second: `∑_{k ∈ U} y_k(pt) = 2 + W(pt) ≤ B`.
          have hsumU_eq : ∑ k ∈ U, DR L (yRay k) pt = 2 + DR L wRay pt := by
            have h := hW pt
            rw [hptS.2] at h
            have hsum_all : ∑ k : κ, (β k : ℝ) * DR L (yRay k) pt = ∑ k ∈ U, DR L (yRay k) pt := by
              rw [← Finset.sum_subset (Finset.subset_univ U)]
              · refine Finset.sum_congr rfl fun k hk => ?_
                rw [hβ_U k hk, Int.cast_one, one_mul]
              · intro k _ hkU
                by_cases hYk0 : Y k = 0
                · rw [hptS.1.2 k hYk0, mul_zero]
                · have hYk1 : 1 ≤ Y k := by rcases hY k with h0 | h1; exact False.elim (hYk0 h0); exact h1
                  have hβk0 : β k = 0 := by
                    by_contra hne
                    have h1 : 1 ≤ β k := by have := hβ k; omega
                    exact hkU ((hU_mem k).mpr ⟨h1, hYk1⟩)
                  rw [hβk0, Int.cast_zero, zero_mul]
            rw [hsum_all] at h
            linarith
          -- Third: `∑ d_k * y_k(pt) ≤ ∑ d_k * Y_k`.
          have hy_tot : ∑ k : κ, d_coeff k * DR L (yRay k) pt ≤ ∑ k : κ, d_coeff k * Y k := by
            have hsplit : ∀ g : κ → ℝ, ∑ k : κ, g k = ∑ k ∈ U, g k + ∑ k ∈ Finset.univ \ U, g k := by
              intro g
              have := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ) (f := g) (Finset.subset_univ U)
              linarith
            rw [hsplit (fun k => d_coeff k * DR L (yRay k) pt), hsplit (fun k => d_coeff k * Y k)]
            refine add_le_add ?_ ?_
            · -- Inside `U`: use `d_r * ∑_{U} y + ∑_{U \ {r}} (d_k - d_r) y_k`.
              have hdecomp : ∀ v : κ → ℝ,
                  ∑ k ∈ U, d_coeff k * v k
                    = d_coeff r * (∑ k ∈ U, v k) +
                      ∑ k ∈ U.erase r, (d_coeff k - d_coeff r) * v k := by
                intro v
                rw [← Finset.add_sum_erase _ _ hrU, ← Finset.add_sum_erase _ _ hrU,
                  mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
                congr 1
                refine Finset.sum_congr rfl fun k _ => by ring
              rw [hdecomp (fun k => DR L (yRay k) pt), hdecomp Y, hsumU_eq, ← hB_eq_sumU]
              refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (hd_nonneg r)) ?_
              refine Finset.sum_le_sum fun k hk => ?_
              have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
              have hkU : k ∈ U := (Finset.mem_erase.mp hk).2
              exact mul_le_mul_of_nonneg_left (hy_le k hkr)
                (sub_nonneg.mpr (hr_min k hkU))
            · -- Outside `U`: every `k ∉ U` has `k ≠ r`, so `y_k(pt) ≤ Y_k`.
              refine Finset.sum_le_sum fun k hk => ?_
              have hkr : k ≠ r := fun heq => (Finset.mem_sdiff.mp hk).2 (heq ▸ hrU)
              exact mul_le_mul_of_nonneg_left (hy_le k hkr) (hd_nonneg k)
          dsimp only [Φ]
          linarith
        -- Subcase 2a: the `yRay r`-edge at `σ_j` has length `≥ 2`.
        by_cases hlen2 : 2 ≤ L.edgeLength σ_j l_r
        · let pt : Fin d → ℝ := toReal (L.vertex σ_j) + (2 : ℝ) • toReal (F.edgeStep σ_j l_r)
          have hptL : pt ∈ L.toSet :=
            edge_point_mem L σ_j l_r (by norm_num) (by exact_mod_cast hlen2)
          obtain ⟨hpt_w, hpt_y, hpt_x⟩ := hrelease r l_r hl_r 2
          have hpt_X : ∑ i : ι, DR L (xRay i) pt = (m : ℝ) + 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hpt_x j, ite_eq_left rfl, hβr1]
            have hrest : ∑ i ∈ Finset.univ.erase j, DR L (xRay i) pt = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hpt_x i, ite_eq_right (Finset.mem_erase.mp hi).1]
            push_cast; linarith
          have hpt_F : pt ∈ F_face := by
            refine ⟨hptL, fun k hk0 => ?_⟩
            rw [hpt_y k]
            have hkr : k ≠ r := fun heq => by
              have := ((hU_mem r).mp hrU).2; rw [heq] at hk0; linarith
            simp [hkr]
          refine ⟨pt, ⟨hpt_F, hpt_X⟩, hfinish pt ⟨hpt_F, hpt_X⟩ ?_ ?_ (by linarith)⟩
          · intro i hij; rw [hpt_x i, ite_eq_right hij]; linarith [hz1 i]
          · intro k hkr; rw [hpt_y k, ite_eq_right hkr]; exact hY_nonneg k
        -- Subcase 2b: the `yRay r`-edge at `σ_j` has length `1`, ending at `σ_1 = F.adj σ_j l_r`.
        · have hlen1 : L.edgeLength σ_j l_r = 1 := by
            have := L.edgeLength_pos σ_j l_r; omega
          let σ_1 : F.ConeIdx := F.adj σ_j l_r
          have hv1_eq : toReal (L.vertex σ_1) = toReal (L.vertex σ_j) + (1 : ℝ) • toReal (F.edgeStep σ_j l_r) := by
            dsimp only [σ_1]
            rw [L.vertex_adj_eq, hlen1, one_smul, one_smul, toReal_add]
          obtain ⟨hv1_w, hv1_y, hv1_x⟩ := hrelease r l_r hl_r 1
          rw [← hv1_eq] at hv1_w hv1_y hv1_x
          have hv1_X : ∑ i : ι, DR L (xRay i) (toReal (L.vertex σ_1)) = (m : ℝ) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hv1_x j, ite_eq_left rfl, hβr1]
            have hrest : ∑ i ∈ Finset.univ.erase j, DR L (xRay i) (toReal (L.vertex σ_1)) = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hv1_x i, ite_eq_right (Finset.mem_erase.mp hi).1]
            push_cast; linarith
          -- Collect the fixed rays at `σ_1`: all `yRay k` with `Y k = 0`, plus `wRay` when `B = 2`.
          let R_fixed : Finset (Fin d) :=
            Finset.univ.filter fun l =>
              (∃ k : κ, Y k = 0 ∧ F.coneRays σ_1 l = yRay k) ∨ (B = 2 ∧ F.coneRays σ_1 l = wRay)
          have hhi_ex : ∃ pt_hi ∈ L.toSet,
              (∀ l ∈ R_fixed, DR L (F.coneRays σ_1 l) pt_hi = 0) ∧
              (m : ℝ) + 2 ≤ ∑ i : ι, DR L (xRay i) pt_hi := by
            by_cases hB_eq2 : B = 2
            · obtain ⟨pt_hi, hptF, hptW, hptX⟩ := hmaxW hB_eq2
              refine ⟨pt_hi, hptF.1, fun l hl => ?_, hptX⟩
              rcases (Finset.mem_filter.mp hl).2 with ⟨k, hk0, hray⟩ | ⟨_, hray⟩
              · rw [hray]; exact hptF.2 k hk0
              · rw [hray]; exact hptW
            · obtain ⟨pt_hi, hptF, hptX⟩ := hmaxF
              refine ⟨pt_hi, hptF.1, fun l hl => ?_, hptX⟩
              rcases (Finset.mem_filter.mp hl).2 with ⟨k, hk0, hray⟩ | ⟨hB', _⟩
              · rw [hray]; exact hptF.2 k hk0
              · exact False.elim (hB_eq2 hB')
          obtain ⟨pt_hi, hpt_hiL, hpt_hi_fix, hpt_hiX⟩ := hhi_ex
          obtain ⟨pt, hptL, hpt_fix, hpt_le1, hpt_X⟩ :=
            ascending_edge_step L σ_1 xRay R_fixed hpt_hiL hpt_hi_fix (by linarith)
          rw [hv1_X] at hpt_X
          have hpt_X' : ∑ i : ι, DR L (xRay i) pt = (m : ℝ) + 2 := by linarith
          -- Every ray vanishing at `σ_1` has slack `≤ 1` at `pt`.
          have hvanish_le1 : ∀ q : F.RayIdx, DR L q (toReal (L.vertex σ_1)) = 0 → DR L q pt ≤ 1 := by
            intro q hq0
            have hq0_int : D L q (L.vertex σ_1) = 0 := by
              rw [DR_toReal] at hq0; exact_mod_cast hq0
            obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero hq0_int
            rw [← hl]; exact (hpt_le1 l).2
          have hpt_F : pt ∈ F_face := by
            refine ⟨hptL, fun k hk0 => ?_⟩
            have hkr : k ≠ r := fun heq => by
              have := ((hU_mem r).mp hrU).2; rw [heq] at hk0; linarith
            have hk0_v1 : D L (yRay k) (L.vertex σ_1) = 0 := by
              have h := hv1_y k; rw [ite_eq_right hkr, DR_toReal] at h; exact_mod_cast h
            obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero hk0_v1
            rw [← hl]
            exact hpt_fix l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Or.inl ⟨k, hk0, hl⟩⟩)
          have hpt_W_le : DR L wRay pt ≤ B - 2 := by
            by_cases hB_eq2 : B = 2
            · have hw0_v1 : D L wRay (L.vertex σ_1) = 0 := by
                rw [DR_toReal] at hv1_w; exact_mod_cast hv1_w
              obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero hw0_v1
              have hW0 : DR L wRay pt = 0 := by
                rw [← hl]
                exact hpt_fix l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Or.inr ⟨hB_eq2, hl⟩⟩)
              linarith
            · obtain ⟨B_int, hB_int_eq⟩ := hB_int
              have hB3 : (3 : ℝ) ≤ B := by
                have hge2 : (2 : ℤ) ≤ B_int := by
                  have : ((2 : ℤ) : ℝ) ≤ (B_int : ℝ) := by rw [hB_int_eq]; exact_mod_cast hB2
                  exact_mod_cast this
                have hne2 : B_int ≠ 2 := fun h2 => hB_eq2 (by rw [← hB_int_eq, h2]; norm_num)
                have hge3 : (3 : ℤ) ≤ B_int := by omega
                rw [← hB_int_eq]; exact_mod_cast hge3
              have hW1 : DR L wRay pt ≤ 1 := hvanish_le1 wRay hv1_w
              linarith
          refine ⟨pt, ⟨hpt_F, hpt_X'⟩, hfinish pt ⟨hpt_F, hpt_X'⟩ ?_ ?_ hpt_W_le⟩
          · intro i hij
            have hle1 : DR L (xRay i) pt ≤ 1 := hvanish_le1 (xRay i) (by rw [hv1_x i, ite_eq_right hij])
            linarith [hz1 i]
          · intro k hkr
            rcases hY k with hk0 | hk1
            · rw [hpt_F.2 k hk0, hk0]
            · have hle1 : DR L (yRay k) pt ≤ 1 := hvanish_le1 (yRay k) (by rw [hv1_y k, ite_eq_right hkr])
              linarith
    -- Unpack `(z, Y) ∈ K + C` into `pt ∈ L.toSet` with `x(pt) = z` and `y(pt) ≤ Y`.
    rcases Set.mem_add.mp hmem_KC with ⟨_, ⟨pt, ⟨⟨hptL, _⟩, _⟩, rfl⟩, q, ⟨hq1, hq2⟩, hsum⟩
    refine ⟨pt, hptL, fun i => ?_, fun r => ?_⟩
    · have h1 := congrFun (congrArg Prod.fst hsum) i
      simp only [Φ, Prod.fst_add, Pi.add_apply, hq1, Pi.zero_apply, add_zero] at h1
      exact h1
    · have h2 := congrFun (congrArg Prod.snd hsum) r
      simp only [Φ, Prod.snd_add, Pi.add_apply] at h2
      linarith [hq2 r]

end SeveralHeights

/-! ### 4. Lemma `threeunits` (The two-layer group criterion, Section 5.2) -/

section TwoLayerCriterion

variable {d : ℕ} {F : SmoothFanD d}

/-- **Lemma `threeunits` (Two-layer group criterion, Section 5.2):**
    Let `sf` be a simplex facet on `L` with full layer `m ≥ 1` (`∀ k, m ≤ sf.axisLen L k`),
    `0 < sf.a L + sf.b * m`, and `0 < sf.a L + sf.b * (m + 2)`.
    For an integral mass vector `Y : Fin d → ℤ` at `x = m + 2` (`∀ k, 0 ≤ Y k`,
    `∑ k, Y k = a_L + b * (m + 2)`), let `F_S = {pt ∈ L.toSet | ∀ k, Y k = 0 → y_k(pt) = 0}`.
    Then `Y` occurs in the section `x = m + 2` IF AND ONLY IF:
    1. `max_{F_S} x ≥ m + 2`, and
    2. For every stopping group at `m` (represented by any `j` with `sf.axisLen L j = m`):
       `B_j = ∑ r, sf.β j r * Y r ≥ 2`, AND if `B_j = 2` then the terminal facet `sf.termRay j = 0`
       reaches height `m + 2` within `F_S`. -/
theorem two_layer_group_criterion (sf : SimplexFacet F) (L : SmoothPolytopeD F) (m : ℤ)
    (hm : 1 ≤ m)
    (hfull : ∀ k : Fin d, m ≤ sf.axisLen L k)
    (hpos_m : 0 < sf.a L + sf.b * m)
    (hpos_m2 : 0 < sf.a L + sf.b * (m + 2))
    (Y : Fin d → ℤ) (hY0 : ∀ k : Fin d, 0 ≤ Y k)
    (hYsum : ∑ k : Fin d, Y k = sf.a L + sf.b * (m + 2)) :
    let F_S : Set (Fin d → ℝ) := {pt ∈ L.toSet | ∀ k : Fin d, Y k = 0 → DR L (sf.yRay k) pt = 0}
    (∃ pt ∈ L.toSet, DR L sf.xRay pt = (m : ℝ) + 2 ∧
      ∀ k : Fin d, DR L (sf.yRay k) pt = (Y k : ℝ)) ↔
    (∃ pt ∈ F_S, (m : ℝ) + 2 ≤ DR L sf.xRay pt) ∧
    (∀ j : Fin d, sf.axisLen L j = m →
      2 ≤ ∑ r : Fin d, sf.β j r * Y r ∧
      (∑ r : Fin d, sf.β j r * Y r = 2 →
        ∃ pt ∈ F_S, DR L (sf.termRay j) pt = 0 ∧ (m : ℝ) + 2 ≤ DR L sf.xRay pt)) := by
  intro F_S
  constructor
  -- Necessity (`→`)
  · rintro ⟨pt, hptL, hptx, hpty⟩
    have hptF : pt ∈ F_S := ⟨hptL, fun k hk0 => by rw [hpty k, hk0, Int.cast_zero]⟩
    refine ⟨⟨pt, hptF, by linarith⟩, fun j hj_len => ?_⟩
    have hW : DR L (sf.termRay j) pt = ((∑ r : Fin d, sf.β j r * Y r : ℤ) : ℝ) - 2 := by
      rw [sf.DR_termRay_eq, hj_len, hptx]
      have hsum : ∑ r : Fin d, (sf.β j r : ℝ) * DR L (sf.yRay r) pt
          = ((∑ r : Fin d, sf.β j r * Y r : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [hpty r, Int.cast_mul]
      rw [hsum]; ring
    have hW_nn : 0 ≤ DR L (sf.termRay j) pt := mem_toSet_iff_DR.mp hptL (sf.termRay j)
    have hB_ge2_r : (2 : ℝ) ≤ ((∑ r : Fin d, sf.β j r * Y r : ℤ) : ℝ) := by linarith
    have hB_ge2 : 2 ≤ ∑ r : Fin d, sf.β j r * Y r := by exact_mod_cast hB_ge2_r
    refine ⟨hB_ge2, fun hB2 => ⟨pt, hptF, ?_, by linarith⟩⟩
    rw [hW, hB2]; norm_num
  -- Sufficiency (`←`)
  · rintro ⟨hmaxFS, hgroups⟩
    let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun pt k => DR L (sf.yRay k) pt
    let sliceX : Set (Fin d → ℝ) := {pt ∈ L.toSet | DR L sf.xRay pt = (m : ℝ) + 2}
    let S_img : Set (Fin d → ℝ) := Φ '' sliceX
    have hslice_comp : IsCompact sliceX := by
      refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
      exact L.isCompact_toSet.isClosed.inter (isClosed_eq (continuous_DR L sf.xRay) continuous_const)
    have hΦ_cont : Continuous Φ := continuous_pi fun k => continuous_DR L (sf.yRay k)
    have hS_closed : IsClosed S_img := (hslice_comp.image hΦ_cont).isClosed
    have hS_conv : Convex ℝ S_img := by
      rintro _ ⟨x, ⟨hxL, hxx⟩, rfl⟩ _ ⟨y, ⟨hyL, hyx⟩, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, ⟨L.convex_toSet hxL hyL ha hb hab, ?_⟩, ?_⟩
      · rw [DR_convex_comb L _ hab, hxx, hyx, ← add_mul, hab, one_mul]
      · ext k
        simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact DR_convex_comb L (sf.yRay k) hab x y
    have hS_sim : ∀ u ∈ S_img,
        (∀ k, 0 ≤ u k) ∧ ∑ k : Fin d, u k = (sf.a L : ℝ) + (sf.b : ℝ) * ((m : ℝ) + 2) := by
      rintro _ ⟨pt, ⟨hptL, hptx⟩, rfl⟩
      refine ⟨fun k => mem_toSet_iff_DR.mp hptL _, ?_⟩
      simpa [Φ, hptx] using sf.mass_sum_real L pt
    have hYsum_r : ∑ k : Fin d, (Y k : ℝ) = (sf.a L : ℝ) + (sf.b : ℝ) * ((m : ℝ) + 2) := by
      have hcast : ((∑ k : Fin d, Y k : ℤ) : ℝ) = ((sf.a L + sf.b * (m + 2) : ℤ) : ℝ) := by
        exact_mod_cast hYsum
      simpa [Int.cast_sum] using hcast
    have hY_nz : ∃ j : Fin d, (0 : ℝ) < (Y j : ℝ) := by
      by_contra h
      push Not at h
      have hsum0 : ∑ k : Fin d, (Y k : ℝ) ≤ 0 := Finset.sum_nonpos fun k _ => h k
      have hpos_r : (0 : ℝ) < (sf.a L : ℝ) + (sf.b : ℝ) * ((m : ℝ) + 2) := by
        have hcast : ((0 : ℤ) : ℝ) < ((sf.a L + sf.b * (m + 2) : ℤ) : ℝ) := by
          exact_mod_cast hpos_m2
        simpa using hcast
      linarith
    have hY_mem : (fun k => (Y k : ℝ)) ∈ S_img := by
      refine transfer_test hS_conv hS_closed hS_sim (fun k => (Y k : ℝ))
        (fun k => by exact_mod_cast hY0 k) hYsum_r hY_nz ?_
      intro j hj_pos_r
      have hj_pos : 0 < Y j := by exact_mod_cast hj_pos_r
      by_cases hlong : m + 2 ≤ sf.axisLen L j
      · -- Case 1: Pure `j`-axis reaches `m + 2`.
        have hm2_0 : (0 : ℝ) ≤ (m : ℝ) + 2 := by
          have : (0 : ℤ) ≤ m + 2 := by omega
          exact_mod_cast this
        have hm2_le : (m : ℝ) + 2 ≤ (sf.axisLen L j : ℝ) := by exact_mod_cast hlong
        refine ⟨Φ (sf.purePtR L j ((m : ℝ) + 2)),
          ⟨sf.purePtR L j ((m : ℝ) + 2), ⟨sf.purePtR_mem L j hm2_0 hm2_le, sf.DR_xRay_purePtR L j _⟩, rfl⟩, ?_⟩
        intro k hkj
        dsimp only [Φ]
        rw [sf.DR_yRay_purePtR_ne L j k hkj]
        exact_mod_cast hY0 k
      · by_cases hm1 : sf.axisLen L j = m + 1
        · -- Case 2: Pure `j`-axis ends at `m + 1`; follow an ascending edge in `F_S`.
          let σ_1 : F.ConeIdx := sf.topCone j
          let R_fixed : Finset (Fin d) :=
            Finset.univ.filter fun l => ∃ k : Fin d, Y k = 0 ∧ F.coneRays σ_1 l = sf.yRay k
          obtain ⟨pt_hi, hpt_hiF, hpt_hiX⟩ := hmaxFS
          have hpt_hi_fix : ∀ l ∈ R_fixed, DR L (F.coneRays σ_1 l) pt_hi = 0 := by
            intro l hl
            rcases (Finset.mem_filter.mp hl).2 with ⟨k, hk0, hray⟩
            rw [hray]; exact hpt_hiF.2 k hk0
          have hv1_x : DR L sf.xRay (toReal (L.vertex σ_1)) = (m : ℝ) + 1 := by
            rw [DR_toReal, sf.D_xRay_topCone, hm1]; push_cast; ring
          obtain ⟨pt, hptL, hpt_fix, hpt_le1, hpt_x⟩ :=
            ascending_edge_step L σ_1 (fun _ : Unit => sf.xRay) R_fixed hpt_hiF.1 hpt_hi_fix
              (by simpa [hv1_x] using (by linarith : (m : ℝ) + 1 < DR L sf.xRay pt_hi))
          simp only [Finset.univ_unique, Finset.sum_singleton, hv1_x] at hpt_x
          have hpt_x' : DR L sf.xRay pt = (m : ℝ) + 2 := by linarith
          refine ⟨Φ pt, ⟨pt, ⟨hptL, hpt_x'⟩, rfl⟩, ?_⟩
          intro k hkj
          dsimp only [Φ]
          have hk0_v1 : D L (sf.yRay k) (L.vertex σ_1) = 0 := sf.D_yRay_topCone_ne L j k hkj
          obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero hk0_v1
          by_cases hYk0 : Y k = 0
          · rw [← hl, hpt_fix l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨k, hYk0, hl⟩⟩),
              hYk0, Int.cast_zero]
          · have hYk1 : 1 ≤ Y k := by have := hY0 k; omega
            have hle1 : DR L (sf.yRay k) pt ≤ 1 := by rw [← hl]; exact (hpt_le1 l).2
            have hYk1_r : (1 : ℝ) ≤ (Y k : ℝ) := by exact_mod_cast hYk1
            linarith
        · -- Case 3: Pure `j`-axis stops at `m`; apply Lemma `multi` (`several_height_criteria`)
          -- with `p = 1` in the chart at `sf.baseCone j` omitting `yRay j`.
          have hj_eq : sf.axisLen L j = m := by have := hfull j; omega
          have hterm := sf.one_step_terminal_facet L j (fun k => hj_eq ▸ hfull k) (hj_eq ▸ hpos_m)
          let split : Unit ⊕ {k : Fin d // k ≠ j} ≃ Fin d :=
            { toFun := fun
                | Sum.inl () => sf.xIdx j
                | Sum.inr k => sf.basePerm j k.1
              invFun := fun l =>
                if h : (sf.basePerm j).symm l = j then Sum.inl ()
                else Sum.inr ⟨(sf.basePerm j).symm l, h⟩
              left_inv := fun s => by
                rcases s with ⟨⟩ | ⟨k, hkj⟩
                · simp [SimplexFacet.xIdx]
                · simp [hkj]
              right_inv := fun l => by
                by_cases h : (sf.basePerm j).symm l = j
                · simp only [h, ↓reduceDIte, SimplexFacet.xIdx]
                  calc sf.basePerm j j = sf.basePerm j ((sf.basePerm j).symm l) := by rw [h]
                    _ = l := (sf.basePerm j).apply_symm_apply l
                · simp [h] }
          have hxRay_eq : ∀ u : Unit, F.coneRays (sf.baseCone j) (split (Sum.inl u)) = sf.xRay := by
            intro ⟨⟩; exact sf.coneRays_xIdx j
          have hyRay_eq : ∀ k : {k : Fin d // k ≠ j},
              F.coneRays (sf.baseCone j) (split (Sum.inr k)) = sf.yRay k.1 := by
            intro ⟨k, hkj⟩; exact sf.coneRays_yIdx j k hkj
          have hW_eq : ∀ pt : Fin d → ℝ,
              DR L (sf.termRay j) pt = (m : ℝ)
                - (∑ u : Unit, DR L (F.coneRays (sf.baseCone j) (split (Sum.inl u))) pt)
                + ∑ k : {k : Fin d // k ≠ j},
                    (sf.β j k.1 : ℝ) * DR L (F.coneRays (sf.baseCone j) (split (Sum.inr k))) pt := by
            intro pt
            rw [sf.DR_termRay_eq, hj_eq]
            simp only [hxRay_eq, hyRay_eq, Finset.univ_unique, Finset.sum_singleton]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sf.β_self, Int.cast_zero,
              zero_mul, zero_add]
            refine (Finset.sum_bij (fun (k : {k : Fin d // k ≠ j}) _ => k.1)
              (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)).symm
          have hB_eq : ∑ k : {k : Fin d // k ≠ j}, (sf.β j k.1 : ℝ) * (Y k.1 : ℝ)
              = ((∑ r : Fin d, sf.β j r * Y r : ℤ) : ℝ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sf.β_self, zero_mul, zero_add,
              Int.cast_sum]
            refine Finset.sum_bij (fun (k : {k : Fin d // k ≠ j}) _ => k.1)
              (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => by simp)
          have hmulti := (several_height_criteria L (sf.baseCone j) split (sf.termRay j) m
            (fun k => sf.β j k.1) hm (fun k => hterm.1 k.1) hW_eq
            (fun ⟨⟩ => hj_eq)
            (fun _ => (m : ℝ) + 2)
            (fun _ => by
              have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith)
            (by simp)
            (fun k => (Y k.1 : ℝ))
            (fun k => by
              by_cases h0 : Y k.1 = 0
              · left; simp [h0]
              · right; have : 1 ≤ Y k.1 := by have := hY0 k.1; omega
                exact_mod_cast this)
            ⟨∑ r : Fin d, sf.β j r * Y r, hB_eq.symm⟩).mpr
          have hgrp := hgroups j hj_eq
          have hF_sub : ∀ pt ∈ F_S,
              pt ∈ L.toSet ∧ ∀ k : {k : Fin d // k ≠ j}, (Y k.1 : ℝ) = 0 →
                DR L (F.coneRays (sf.baseCone j) (split (Sum.inr k))) pt = 0 := by
            intro pt hptF
            refine ⟨hptF.1, fun k hk0 => ?_⟩
            rw [hyRay_eq k]
            exact hptF.2 k.1 (by exact_mod_cast hk0)
          obtain ⟨pt, hptL, hptx, hpty⟩ := hmulti ⟨by
            rw [hB_eq]; exact_mod_cast hgrp.1,
            by
              obtain ⟨pt_hi, hptF, hptX⟩ := hmaxFS
              refine ⟨pt_hi, hF_sub pt_hi hptF, ?_⟩
              simpa [hxRay_eq] using hptX,
            by
              intro hB2_r
              rw [hB_eq] at hB2_r
              have hB2_int : ∑ r : Fin d, sf.β j r * Y r = 2 := by exact_mod_cast hB2_r
              obtain ⟨pt_w, hptF, hptW, hptX⟩ := hgrp.2 hB2_int
              refine ⟨pt_w, hF_sub pt_w hptF, hptW, ?_⟩
              simpa [hxRay_eq] using hptX⟩
          have hptx' : DR L sf.xRay pt = (m : ℝ) + 2 := by
            have h := hptx ()
            simpa [hxRay_eq] using h
          refine ⟨Φ pt, ⟨pt, ⟨hptL, hptx'⟩, rfl⟩, ?_⟩
          intro k hkj
          dsimp only [Φ]
          have h := hpty ⟨k, hkj⟩
          simpa [hyRay_eq] using h
    rcases hY_mem with ⟨pt, ⟨hptL, hptx⟩, hpty⟩
    exact ⟨pt, hptL, hptx, fun k => congrFun hpty k⟩

/-- Integer lattice-point version of Lemma `threeunits` (`two_layer_group_criterion`). -/
theorem two_layer_group_criterion_int (sf : SimplexFacet F) (L : SmoothPolytopeD F) (m : ℤ)
    [Nonempty (Fin d)]
    (hm : 1 ≤ m)
    (hfull : ∀ k : Fin d, m ≤ sf.axisLen L k)
    (hpos_m : 0 < sf.a L + sf.b * m)
    (hpos_m2 : 0 < sf.a L + sf.b * (m + 2))
    (Y : Fin d → ℤ) (hY0 : ∀ k : Fin d, 0 ≤ Y k)
    (hYsum : ∑ k : Fin d, Y k = sf.a L + sf.b * (m + 2)) :
    let F_S : Set (Fin d → ℝ) := {pt ∈ L.toSet | ∀ k : Fin d, Y k = 0 → DR L (sf.yRay k) pt = 0}
    (∃ p : Fin d → ℤ, InP L p ∧ D L sf.xRay p = m + 2 ∧
      ∀ k : Fin d, D L (sf.yRay k) p = Y k) ↔
    (∃ pt ∈ F_S, (m : ℝ) + 2 ≤ DR L sf.xRay pt) ∧
    (∀ j : Fin d, sf.axisLen L j = m →
      2 ≤ ∑ r : Fin d, sf.β j r * Y r ∧
      (∑ r : Fin d, sf.β j r * Y r = 2 →
        ∃ pt ∈ F_S, DR L (sf.termRay j) pt = 0 ∧ (m : ℝ) + 2 ≤ DR L sf.xRay pt)) := by
  intro F_S
  have hcrit := two_layer_group_criterion sf L m hm hfull hpos_m hpos_m2 Y hY0 hYsum
  dsimp only at hcrit
  rw [← hcrit]
  constructor
  · rintro ⟨p, hpL, hpx, hpy⟩
    exact ⟨toReal p, inP_iff.mp hpL, by rw [DR_toReal, hpx]; push_cast; ring,
      fun k => by rw [DR_toReal, hpy k]⟩
  · intro hreal
    refine sf.exists_int_of_real_slice L ?_
    simpa [Int.cast_add, Int.cast_ofNat] using hreal

end TwoLayerCriterion

/-! ### 5. Lemma `twomass` (Two prescribed masses at a terminal axis, Section 5.3) -/

section TwoPrescribedMasses

variable {d : ℕ} {F : SmoothFanD d}

/-- **Lemma `twomass` (Two prescribed masses at a terminal axis, Section 5.3):**
    On a simplex facet with `2 ≤ a_L + b` (in particular, `a_L, b ≥ 1`) and pairwise distinct
    labels `l, i, h`, write the terminal slack of the pure `l`-axis as
    `W = D_l - x + ∑_{r ≠ l} α_r y_r`.
    1. For every real height `t` with `1 ≤ t ≤ D_l + α_i + α_h - 1`, there exists a point of `L`
       at height `x = t` with `y_i = y_h = 1` and `y_k = 0` for all `k ∉ {l, i, h}`.
    2. If the unit square corner `(W, y_i, y_h) = (0, 1, 1)` occurs on `W = 0` (with `y_k = 0`
       for `k ∉ {l, i, h}`), the subtraction of `1` can be omitted: every real height `t` with
       `1 ≤ t ≤ D_l + α_i + α_h` is available. -/
theorem two_prescribed_masses (sf : SimplexFacet F) (L : SmoothPolytopeD F)
    {l i h : Fin d} (hil : i ≠ l) (hhl : h ≠ l) (hih : i ≠ h)
    (hab : 2 ≤ sf.a L + sf.b) :
    let D_l := sf.axisLen L l
    let α_i := sf.β l i
    let α_h := sf.β l h
    let hasMass : ℝ → Prop := fun t =>
      ∃ pt ∈ L.toSet, DR L sf.xRay pt = t ∧
        DR L (sf.yRay i) pt = 1 ∧ DR L (sf.yRay h) pt = 1 ∧
        ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0
    (∀ t : ℝ, 1 ≤ t → t ≤ (D_l : ℝ) + (α_i : ℝ) + (α_h : ℝ) - 1 → hasMass t) ∧
    ((∃ pt ∈ L.toSet, DR L (sf.termRay l) pt = 0 ∧
        DR L (sf.yRay i) pt = 1 ∧ DR L (sf.yRay h) pt = 1 ∧
        ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0) →
      ∀ t : ℝ, 1 ≤ t → t ≤ (D_l : ℝ) + (α_i : ℝ) + (α_h : ℝ) → hasMass t) := by
  intro D_l α_i α_h hasMass
  -- Step 1: Height `1` is full, supplying `pt_low` at `(x = 1, y_i = 1, y_h = 1, y_{other} = 0)`.
  have hlow_ex : hasMass 1 := by
    let Y_low : Fin d → ℝ := fun k =>
      if k = i then 1 else if k = h then 1 else if k = l then ((sf.a L + sf.b - 2 : ℤ) : ℝ) else 0
    have hY_nn : ∀ k : Fin d, 0 ≤ Y_low k := by
      intro k; dsimp only [Y_low]
      split_ifs
      · norm_num
      · norm_num
      · exact_mod_cast (by omega : (0 : ℤ) ≤ sf.a L + sf.b - 2)
      · rfl
    have hY_sum : ∑ k : Fin d, Y_low k = (sf.a L : ℝ) + (sf.b : ℝ) * 1 := by
      have hli : l ≠ i := hil.symm
      have hlh : l ≠ h := hhl.symm
      have hhi : h ≠ i := hih.symm
      have hsub : ({i, h, l} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [hih, hil]), Finset.sum_insert (by simp [hhl]),
          Finset.sum_singleton]
        dsimp only [Y_low]
        simp only [↓reduceIte, hhi, hli, hlh]
        push_cast; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        dsimp only [Y_low]
        simp [hk.1, hk.2.1, hk.2.2]
    have hfull1 : ∀ k : Fin d, (1 : ℝ) ≤ (sf.axisLen L k : ℝ) := fun k => by
      exact_mod_cast sf.axisLen_pos L k
    have htot1 : (0 : ℝ) < (sf.a L : ℝ) + (sf.b : ℝ) * 1 := by
      have : (2 : ℝ) ≤ (sf.a L : ℝ) + (sf.b : ℝ) := by exact_mod_cast hab
      linarith
    obtain ⟨pt, hptL, hptx, hpty⟩ := sf.mem_full_layer L zero_le_one hfull1 htot1 Y_low hY_nn hY_sum
    refine ⟨pt, hptL, hptx, ?_, ?_, ?_⟩
    · rw [hpty i]; dsimp only [Y_low]; simp
    · rw [hpty h]; dsimp only [Y_low]; simp [hih.symm]
    · intro k hkl hki hkh; rw [hpty k]; dsimp only [Y_low]; simp [hkl, hki, hkh]
  obtain ⟨pt_low, hlowL, hlowx, hlowi, hlowh, hlowk⟩ := hlow_ex
  -- Interpolation helper: any `pt_hi` with `y_i = y_h = 1`, `y_{other} = 0` covers `[1, x(pt_hi)]`.
  have hinterp : ∀ pt_hi ∈ L.toSet,
      DR L (sf.yRay i) pt_hi = 1 → DR L (sf.yRay h) pt_hi = 1 →
      (∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt_hi = 0) →
      ∀ t : ℝ, 1 ≤ t → t ≤ DR L sf.xRay pt_hi → hasMass t := by
    intro pt_hi hhiL hhii hhih hhik t ht1 hthi
    by_cases heq1 : t = 1
    · subst heq1; exact ⟨pt_low, hlowL, hlowx, hlowi, hlowh, hlowk⟩
    · have hlt : 1 < t := lt_of_le_of_ne ht1 (Ne.symm heq1)
      have hden_pos : 0 < DR L sf.xRay pt_hi - 1 := by linarith
      let lam : ℝ := (t - 1) / (DR L sf.xRay pt_hi - 1)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hden_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      let pt : Fin d → ℝ := (1 - lam) • pt_low + lam • pt_hi
      refine ⟨pt, L.convex_toSet hlowL hhiL (by linarith) hlam0 (by ring), ?_, ?_, ?_, ?_⟩
      · dsimp only [pt]
        rw [DR_convex_comb L _ (by ring), hlowx]
        dsimp only [lam]
        have hne : DR L sf.xRay pt_hi - 1 ≠ 0 := ne_of_gt hden_pos
        field_simp [hne]; ring
      · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hlowi, hhii]; ring
      · dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hlowh, hhih]; ring
      · intro k hkl hki hkh
        dsimp only [pt]; rw [DR_convex_comb L _ (by ring), hlowk k hkl hki hkh, hhik k hkl hki hkh]
        ring
  -- Helper: on the 3-face `G`, `DR L (termRay l) = D_l - x + α_i y_i + α_h y_h`.
  have hW_on_G : ∀ pt : Fin d → ℝ,
      (∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0) →
      DR L (sf.termRay l) pt = (D_l : ℝ) - DR L sf.xRay pt +
        (α_i : ℝ) * DR L (sf.yRay i) pt + (α_h : ℝ) * DR L (sf.yRay h) pt := by
    intro pt hG
    rw [sf.DR_termRay_eq]
    have hsum : ∑ k : Fin d, (sf.β l k : ℝ) * DR L (sf.yRay k) pt
        = (α_i : ℝ) * DR L (sf.yRay i) pt + (α_h : ℝ) * DR L (sf.yRay h) pt := by
      have hsub : ({i, h} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub, Finset.sum_pair hih]
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases hkl : k = l
      · subst hkl; rw [sf.β_self, Int.cast_zero, zero_mul]
      · rw [hG k hkl hk.1 hk.2, mul_zero]
    rw [hsum]; ring
  -- Part 2 (unit square on `W = 0`)
  have hpart2 : (∃ pt ∈ L.toSet, DR L (sf.termRay l) pt = 0 ∧
      DR L (sf.yRay i) pt = 1 ∧ DR L (sf.yRay h) pt = 1 ∧
      ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0) →
      ∀ t : ℝ, 1 ≤ t → t ≤ (D_l : ℝ) + (α_i : ℝ) + (α_h : ℝ) → hasMass t := by
    rintro ⟨pt_sq, hsqL, hsqW, hsqi, hsqh, hsqk⟩ t ht1 httop
    have hsqx : DR L sf.xRay pt_sq = (D_l : ℝ) + (α_i : ℝ) + (α_h : ℝ) := by
      have h := hW_on_G pt_sq hsqk
      rw [hsqW, hsqi, hsqh] at h
      linarith
    exact hinterp pt_sq hsqL hsqi hsqh hsqk t ht1 (by linarith)
  refine ⟨?_, hpart2⟩
  -- Part 1: either unit square occurs on `W = 0` (use Part 2), or apply `smallcorner_int_bound`.
  intro t ht1 httop
  by_cases hsq : ∃ pt ∈ L.toSet, DR L (sf.termRay l) pt = 0 ∧
      DR L (sf.yRay i) pt = 1 ∧ DR L (sf.yRay h) pt = 1 ∧
      ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0
  · exact hpart2 hsq t ht1 (by linarith)
  · -- Restrict to the 3-face `G` and its 2-face `G ∩ {W = 0}` at `σ_top = sf.topCone l`.
    let σ_top : F.ConeIdx := sf.topCone l
    let m_W : Fin d := oppIdx F (sf.baseCone l) (sf.xIdx l)
    have hm_W : F.coneRays σ_top m_W = sf.termRay l := rfl
    have hpi_ne : sf.basePerm l i ≠ sf.xIdx l := fun e => hil ((sf.basePerm l).injective e)
    have hph_ne : sf.basePerm l h ≠ sf.xIdx l := fun e => hhl ((sf.basePerm l).injective e)
    obtain ⟨m_i, hm_i⟩ := F.adj_shares (sf.baseCone l) (sf.xIdx l) (sf.basePerm l i) hpi_ne
    obtain ⟨m_h, hm_h⟩ := F.adj_shares (sf.baseCone l) (sf.xIdx l) (sf.basePerm l h) hph_ne
    rw [sf.coneRays_yIdx l i hil] at hm_i
    rw [sf.coneRays_yIdx l h hhl] at hm_h
    change F.coneRays σ_top m_i = sf.yRay i at hm_i
    change F.coneRays σ_top m_h = sf.yRay h at hm_h
    have hm_ih : m_i ≠ m_h := fun e => hih (sf.yRay_injective (hm_i.symm.trans (e ▸ hm_h)))
    have hm_iW : m_i ≠ m_W := fun e =>
      oppRay_ne_coneRays F (sf.baseCone l) (sf.xIdx l) (sf.basePerm l i)
        (by rw [sf.coneRays_yIdx l i hil, ← hm_i, e]; rfl)
    have hm_hW : m_h ≠ m_W := fun e =>
      oppRay_ne_coneRays F (sf.baseCone l) (sf.xIdx l) (sf.basePerm l h)
        (by rw [sf.coneRays_yIdx l h hhl, ← hm_h, e]; rfl)
    -- Every other `yRay k` (`k ∉ {l, i, h}`) is also a ray of `σ_top`, distinct from `m_W, m_i, m_h`.
    have hother_slot : ∀ k : Fin d, k ≠ l → ∃ m_k : Fin d, F.coneRays σ_top m_k = sf.yRay k := by
      intro k hkl
      have hpk_ne : sf.basePerm l k ≠ sf.xIdx l := fun e => hkl ((sf.basePerm l).injective e)
      obtain ⟨m_k, hm_k⟩ := F.adj_shares (sf.baseCone l) (sf.xIdx l) (sf.basePerm l k) hpk_ne
      rw [sf.coneRays_yIdx l k hkl] at hm_k
      exact ⟨m_k, hm_k⟩
    -- Every ray of `σ_top` other than `m_W, m_i, m_h` is `yRay k` for some `k ∉ {l, i, h}`.
    have hother_rays : ∀ m : Fin d, m ≠ m_W → m ≠ m_i → m ≠ m_h →
        ∃ k : Fin d, k ≠ l ∧ k ≠ i ∧ k ≠ h ∧ F.coneRays σ_top m = sf.yRay k := by
      intro m hmW hmi hmh
      rcases adj_coneRays_eq_opp_or_shared F (sf.baseCone l) (sf.xIdx l) m with rfl | ⟨slot, hslot, hray⟩
      · exact False.elim (hmW rfl)
      · set k := (sf.basePerm l).symm slot
        have hslot_eq : sf.basePerm l k = slot := (sf.basePerm l).apply_symm_apply slot
        have hkl : k ≠ l := fun e => hslot (by rw [← hslot_eq, e]; rfl)
        have hray_k : F.coneRays σ_top m = sf.yRay k := by
          change F.coneRays (F.adj (sf.baseCone l) (sf.xIdx l)) m = sf.yRay k
          rw [hray, ← hslot_eq, sf.coneRays_yIdx l k hkl]
        have hki : k ≠ i := fun e => hmi (F.coneRays_injective σ_top (hray_k.trans (e ▸ hm_i.symm)))
        have hkh : k ≠ h := fun e => hmh (F.coneRays_injective σ_top (hray_k.trans (e ▸ hm_h.symm)))
        exact ⟨k, hkl, hki, hkh, hray_k⟩
    let G : Set (Fin d → ℝ) :=
      {pt ∈ L.toSet | ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0}
    let G0 : Set (Fin d → ℝ) := {pt ∈ G | DR L (sf.termRay l) pt = 0}
    let proj : (Fin d → ℝ) → (Fin 2 → ℝ) :=
      fun pt a => if a = 0 then DR L (sf.yRay i) pt else DR L (sf.yRay h) pt
    let R : Set (Fin 2 → ℝ) := proj '' G0
    have hG0_comp : IsCompact G0 := by
      refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1.1)
      have hG_cl : IsClosed G := by
        have hG_eq : G = L.toSet ∩
            {pt : Fin d → ℝ | ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0} := rfl
        rw [hG_eq]
        refine L.isCompact_toSet.isClosed.inter ?_
        have heq : {pt : Fin d → ℝ | ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0}
            = ⋂ k : Fin d, ⋂ (_ : k ≠ l), ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ h),
                {pt : Fin d → ℝ | DR L (sf.yRay k) pt = 0} := by ext pt; simp
        rw [heq]
        exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_iInter fun _ => isClosed_eq (continuous_DR L (sf.yRay k)) continuous_const
      exact hG_cl.inter (isClosed_eq (continuous_DR L (sf.termRay l)) continuous_const)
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
    -- Helper: stepping along `m_i` or `m_h` from `σ_top` stays in `G0`.
    have hstep_G0 : ∀ (m_step : Fin d) (t : ℝ),
        (m_step = m_i ∨ m_step = m_h) → 0 ≤ t → t ≤ (L.edgeLength σ_top m_step : ℝ) →
        let pt := toReal (L.vertex σ_top) + t • toReal (F.edgeStep σ_top m_step)
        pt ∈ G0 ∧
        DR L (sf.yRay i) pt = (if m_step = m_i then t else 0) ∧
        DR L (sf.yRay h) pt = (if m_step = m_h then t else 0) := by
      intro m_step t hm_or ht0 htle pt
      have hptL : pt ∈ L.toSet := edge_point_mem L σ_top m_step ht0 htle
      have hslack : ∀ m : Fin d, DR L (F.coneRays σ_top m) pt = if m = m_step then t else 0 := by
        intro m; dsimp only [pt]
        rw [DR_add_smul_int, DR_tight]
        dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]
        split_ifs <;> simp
      have hptW : DR L (sf.termRay l) pt = 0 := by
        rw [← hm_W, hslack m_W]
        have hne : m_W ≠ m_step := by rcases hm_or with rfl | rfl; exact hm_iW.symm; exact hm_hW.symm
        simp [hne]
      have hptk : ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt = 0 := by
        intro k hkl hki hkh
        obtain ⟨m_k, hm_k⟩ := hother_slot k hkl
        rw [← hm_k, hslack m_k]
        have hne : m_k ≠ m_step := by
          rcases hm_or with rfl | rfl
          · intro e; exact hki (sf.yRay_injective (hm_k.symm.trans (e ▸ hm_i)))
          · intro e; exact hkh (sf.yRay_injective (hm_k.symm.trans (e ▸ hm_h)))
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
      · -- `a = 0` → `(0, 1) ∈ R` from `m_h`
        obtain ⟨hmem, hi0, hh1⟩ := hstep_G0 m_h 1 (Or.inr rfl) zero_le_one
          (by exact_mod_cast L.edgeLength_pos σ_top m_h)
        refine ⟨_, hmem, ?_⟩
        ext b
        rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
        · dsimp only [proj]; rw [ite_eq_left rfl, hi0, ite_eq_right hm_ih.symm]; simp
        · dsimp only [proj]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh1, ite_eq_left rfl]; simp
      · -- `a = 1` → `(1, 0) ∈ R` from `m_i`
        obtain ⟨hmem, hi1, hh0⟩ := hstep_G0 m_i 1 (Or.inl rfl) zero_le_one
          (by exact_mod_cast L.edgeLength_pos σ_top m_i)
        refine ⟨_, hmem, ?_⟩
        ext b
        rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
        · dsimp only [proj]; rw [ite_eq_left rfl, hi1, ite_eq_left rfl]; simp
        · dsimp only [proj]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh0, ite_eq_right hm_ih]; simp
    have hR_miss : (fun _ : Fin 2 => (1 : ℝ)) ∉ R := by
      rintro ⟨pt, ⟨⟨hptL, hptk⟩, hptW⟩, heq⟩
      have h0 : DR L (sf.yRay i) pt = 1 := by simpa [proj] using congrFun heq 0
      have h1 : DR L (sf.yRay h) pt = 1 := by simpa [proj] using congrFun heq 1
      exact hsq ⟨pt, hptL, hptW, h0, h1, hptk⟩
    -- Apply `smallcorner_int_bound` (`k = 2`) from `Oda4D.Geometry`!
    obtain ⟨a₀, hbd⟩ := smallcorner_int_bound (k := 2) (le_refl 2) hR_conv hR_closed hR_facets hR_miss
    -- Prove `y_i + y_h ≤ 1` on ALL of `G0` by expanding at the vertex `F.adj σ_top m_{a₀}`!
    have hG0_sum_le1 : ∀ pt ∈ G0, DR L (sf.yRay i) pt + DR L (sf.yRay h) pt ≤ 1 := by
      -- Pick the coordinate `a₀ ∈ {0, 1}` given by `smallcorner_int_bound`.
      let m_a0 : Fin d := if a₀ = 0 then m_i else m_h
      have hm_a0_or : m_a0 = m_i ∨ m_a0 = m_h := by dsimp only [m_a0]; split_ifs <;> simp
      -- First show `L.edgeLength σ_top m_a0 = 1`.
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
          · dsimp only [proj, v, toReal]
            rw [ite_eq_left rfl, hi_val]
            simp [m_a0, ha0]
          · dsimp only [proj, v, toReal]
            rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh_val]
            simp [m_a0, ha0, hm_ih]
          · dsimp only [proj, v, toReal]
            rw [ite_eq_left rfl, hi_val]
            simp [m_a0, ha0, hm_ih.symm]
          · dsimp only [proj, v, toReal]
            rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hh_val]
            simp [m_a0, ha0]
        have hv_nn : ∀ b : Fin 2, 0 ≤ v b := fun b => by
          dsimp only [v]; split_ifs
          · have := L.edgeLength_pos σ_top m_a0; omega
          · rfl
        have hle := hbd v hv_nn hv_mem
        have hva0 : v a₀ = L.edgeLength σ_top m_a0 := by simp [v]
        have hpos := L.edgeLength_pos σ_top m_a0
        omega
      -- Let `σ_a0 := F.adj σ_top m_a0`, which has `(y_i, y_h) = e_{a₀}`.
      let σ_a0 : F.ConeIdx := F.adj σ_top m_a0
      have hv_a0_eq : toReal (L.vertex σ_a0)
          = toReal (L.vertex σ_top) + (1 : ℝ) • toReal (F.edgeStep σ_top m_a0) := by
        dsimp only [σ_a0]; rw [L.vertex_adj_eq, hlen_a0, one_smul, one_smul, toReal_add]
      obtain ⟨hva0_G0, hva0_i, hva0_h⟩ := hstep_G0 m_a0 1 hm_a0_or zero_le_one
        (by rw [hlen_a0]; norm_num)
      rw [← hv_a0_eq] at hva0_G0 hva0_i hva0_h
      have hva0_sum : DR L (sf.yRay i) (toReal (L.vertex σ_a0)) +
          DR L (sf.yRay h) (toReal (L.vertex σ_a0)) = 1 := by
        rw [hva0_i, hva0_h]; fin_cases a₀ <;> simp [m_a0, hm_ih, hm_ih.symm]
      -- Expand `y_i + y_h` at `σ_a0` using `DR_expand_at_cone`: every edge in `G0` leaving `σ_a0`
      -- gives a lattice point of `R` with the `other` coordinate in `{0, 1}`, so `y_i + y_h ≤ 1`!
      intro pt hptG0
      have hexp : DR L (sf.yRay i) pt + DR L (sf.yRay h) pt
          = 1 + ∑ m : Fin d,
              ((-(E F (sf.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
               (-(E F (sf.yRay h) (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt := by
        rw [DR_expand_at_cone L σ_a0 (sf.yRay i) pt, DR_expand_at_cone L σ_a0 (sf.yRay h) pt]
        have h1 : (D L (sf.yRay i) (L.vertex σ_a0) : ℝ) + (D L (sf.yRay h) (L.vertex σ_a0) : ℝ) = 1 := by
          simpa [DR_toReal] using hva0_sum
        have h2 : ∑ m : Fin d, (-(E F (sf.yRay i) (F.edgeStep σ_a0 m)) : ℝ) * DR L (F.coneRays σ_a0 m) pt +
            ∑ m : Fin d, (-(E F (sf.yRay h) (F.edgeStep σ_a0 m)) : ℝ) * DR L (F.coneRays σ_a0 m) pt
            = ∑ m : Fin d,
              ((-(E F (sf.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
               (-(E F (sf.yRay h) (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        linarith
      rw [hexp]
      have hsum_np : ∑ m : Fin d,
          ((-(E F (sf.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
           (-(E F (sf.yRay h) (F.edgeStep σ_a0 m)) : ℝ)) * DR L (F.coneRays σ_a0 m) pt ≤ 0 := by
        refine Finset.sum_nonpos fun m _ => ?_
        -- If `F.coneRays σ_a0 m` vanishes on `G0`, then `DR L (F.coneRays σ_a0 m) pt = 0`.
        by_cases hfix : F.coneRays σ_a0 m = sf.termRay l ∨
            ∃ k : Fin d, k ≠ l ∧ k ≠ i ∧ k ≠ h ∧ F.coneRays σ_a0 m = sf.yRay k
        · rcases hfix with hW_eq | ⟨k, hkl, hki, hkh, hk_eq⟩
          · rw [hW_eq, hptG0.2, mul_zero]
          · rw [hk_eq, hptG0.1.2 k hkl hki hkh, mul_zero]
        · -- Otherwise `L.vertex σ_a0 + F.edgeStep σ_a0 m` lies in `G0`, so its projection `w ∈ R ∩ ℤ^2`
          -- satisfies `w a₀ + |{b ≠ a₀ | 0 < w b}| ≤ 1` and `w (other) ∈ {0, 1}`, hence `w 0 + w 1 ≤ 1`!
          push Not at hfix
          let w_pt : Fin d → ℤ := L.vertex σ_a0 + F.edgeStep σ_a0 m
          have hw_L : toReal w_pt ∈ L.toSet := L.first_step_mem σ_a0 m
          have hw_zero_of_ne : ∀ r : F.RayIdx, D L r (L.vertex σ_a0) = 0 →
              F.coneRays σ_a0 m ≠ r → D L r w_pt = 0 := by
            intro r hr0 hne
            obtain ⟨m', hm'⟩ := exists_coneRay_of_D_eq_zero hr0
            dsimp only [w_pt]
            rw [D_add, hr0, zero_sub, ← hm']
            dsimp only [E]
            rw [F.intPairing_coneRay_edgeStep]
            have hne' : m' ≠ m := fun e => hne (e ▸ hm')
            simp [hne']
          have hw_W0 : D L (sf.termRay l) w_pt = 0 := by
            have h0 : D L (sf.termRay l) (L.vertex σ_a0) = 0 := by
              have h := hva0_G0.2; rw [DR_toReal] at h; exact_mod_cast h
            exact hw_zero_of_ne _ h0 hfix.1
          have hw_k0 : ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → D L (sf.yRay k) w_pt = 0 := by
            intro k hkl hki hkh
            have h0 : D L (sf.yRay k) (L.vertex σ_a0) = 0 := by
              have h := hva0_G0.1.2 k hkl hki hkh; rw [DR_toReal] at h; exact_mod_cast h
            exact hw_zero_of_ne _ h0 (hfix.2 k hkl hki hkh)
          have hw_G0 : toReal w_pt ∈ G0 :=
            ⟨⟨hw_L, fun k hkl hki hkh => by rw [DR_toReal, hw_k0 k hkl hki hkh, Int.cast_zero]⟩,
             by rw [DR_toReal, hw_W0, Int.cast_zero]⟩
          let w : Fin 2 → ℤ := fun b => if b = 0 then D L (sf.yRay i) w_pt else D L (sf.yRay h) w_pt
          have hw_R : toReal w ∈ R := by
            refine ⟨toReal w_pt, hw_G0, ?_⟩
            ext b; fin_cases b <;> simp [proj, w, toReal]
          have hw_nn : ∀ b : Fin 2, 0 ≤ w b := fun b => by
            dsimp only [w]; split_ifs
            · exact (inP_iff.mpr hw_L) (sf.yRay i)
            · exact (inP_iff.mpr hw_L) (sf.yRay h)
          have hw_bd := hbd w hw_nn hw_R
          -- Also the non-`a₀` coordinate vanishes at `σ_a0`, so it is `≤ 1` at `w_pt`!
          have hw_other_le1 : ∀ b : Fin 2, b ≠ a₀ → w b ≤ 1 := by
            intro b hba
            have h0 : D L (if b = 0 then sf.yRay i else sf.yRay h) (L.vertex σ_a0) = 0 := by
              rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with ha0 | ha0 <;>
                rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
              · exact False.elim (hba ha0.symm)
              · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
                have ht : DR L (sf.yRay h) (toReal (L.vertex σ_a0)) = 0 := by
                  rw [hva0_h]; simp [m_a0, ha0, hm_ih]
                rw [DR_toReal] at ht; exact_mod_cast ht
              · rw [ite_eq_left rfl]
                have ht : DR L (sf.yRay i) (toReal (L.vertex σ_a0)) = 0 := by
                  rw [hva0_i]; simp [m_a0, ha0, hm_ih.symm]
                rw [DR_toReal] at ht; exact_mod_cast ht
              · exact False.elim (hba ha0.symm)
            obtain ⟨m', hm'⟩ := exists_coneRay_of_D_eq_zero h0
            have hval : D L (if b = 0 then sf.yRay i else sf.yRay h) w_pt
                = if m' = m then 1 else 0 := by
              dsimp only [w_pt]
              rw [D_add, h0, zero_sub, ← hm']
              dsimp only [E]
              rw [F.intPairing_coneRay_edgeStep]
              split_ifs <;> norm_num
            have hwb : w b = D L (if b = 0 then sf.yRay i else sf.yRay h) w_pt := by
              dsimp only [w]; split_ifs <;> rfl
            rw [hwb, hval]; split_ifs <;> omega
          -- Hence `w 0 + w 1 ≤ 1`!
          have hw_sum_le1 : w 0 + w 1 ≤ 1 := by
            rcases (by fin_cases a₀ <;> simp : a₀ = 0 ∨ a₀ = 1) with ha0 | ha0
            · rw [ha0] at hw_bd hw_other_le1
              have h1 := hw_other_le1 1 (by decide)
              have h0nn := hw_nn 0
              have h1nn := hw_nn 1
              by_cases h1pos : 0 < w 1
              · have hmem : (1 : Fin 2) ∈ Finset.univ.filter fun b : Fin 2 => b ≠ 0 ∧ 0 < w b := by
                  simp [h1pos]
                have hcard : 1 ≤ (Finset.univ.filter fun b : Fin 2 => b ≠ 0 ∧ 0 < w b).card :=
                  Finset.card_pos.mpr ⟨1, hmem⟩
                omega
              · omega
            · rw [ha0] at hw_bd hw_other_le1
              have h0 := hw_other_le1 0 (by decide)
              have h0nn := hw_nn 0
              have h1nn := hw_nn 1
              by_cases h0pos : 0 < w 0
              · have hmem : (0 : Fin 2) ∈ Finset.univ.filter fun b : Fin 2 => b ≠ 1 ∧ 0 < w b := by
                  simp [h0pos]
                have hcard : 1 ≤ (Finset.univ.filter fun b : Fin 2 => b ≠ 1 ∧ 0 < w b).card :=
                  Finset.card_pos.mpr ⟨0, hmem⟩
                omega
              · omega
          -- And `w 0 + w 1 = 1 + (-E(y_i, e_m) - E(y_h, e_m))`!
          have hstep_le0 : (-(E F (sf.yRay i) (F.edgeStep σ_a0 m)) : ℝ) +
              (-(E F (sf.yRay h) (F.edgeStep σ_a0 m)) : ℝ) ≤ 0 := by
            have hwi : w 0 = D L (sf.yRay i) (L.vertex σ_a0) - E F (sf.yRay i) (F.edgeStep σ_a0 m) := by
              simp [w, w_pt, D_add]
            have hwh : w 1 = D L (sf.yRay h) (L.vertex σ_a0) - E F (sf.yRay h) (F.edgeStep σ_a0 m) := by
              simp [w, w_pt, D_add]
            have h1_int : D L (sf.yRay i) (L.vertex σ_a0) + D L (sf.yRay h) (L.vertex σ_a0) = 1 := by
              have h : ((D L (sf.yRay i) (L.vertex σ_a0) + D L (sf.yRay h) (L.vertex σ_a0) : ℤ) : ℝ) = 1 := by
                simpa [DR_toReal] using hva0_sum
              exact_mod_cast h
            have hint : -E F (sf.yRay i) (F.edgeStep σ_a0 m) + -E F (sf.yRay h) (F.edgeStep σ_a0 m) ≤ 0 := by
              omega
            have hr : (((-E F (sf.yRay i) (F.edgeStep σ_a0 m) + -E F (sf.yRay h) (F.edgeStep σ_a0 m) : ℤ)) : ℝ) ≤ 0 := by
              exact_mod_cast hint
            simpa using hr
          exact mul_nonpos_of_nonpos_of_nonneg hstep_le0 (mem_toSet_iff_DR.mp hptG0.1.1 _)
      linarith
    -- Now BOTH `L.edgeLength σ_top m_i = 1` AND `L.edgeLength σ_top m_h = 1`!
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
    -- Opposite facet `uRay = oppRay F σ_top m_i` satisfies `U = 1 - y_i + c_h y_h + q W` on `G`.
    let uRay : F.RayIdx := oppRay F σ_top m_i
    let c_h : ℤ := -E F uRay (F.edgeStep σ_top m_h)
    let q : ℤ := -E F uRay (F.edgeStep σ_top m_W)
    have hU_on_G : ∀ pt ∈ G,
        DR L uRay pt = 1 - DR L (sf.yRay i) pt + (c_h : ℝ) * DR L (sf.yRay h) pt +
          (q : ℝ) * DR L (sf.termRay l) pt := by
      intro pt hptG
      dsimp only [uRay]
      rw [DR_oppRay_eq L σ_top m_i pt, hlen_i, hm_i]
      have hsub : ({m_h, m_W} : Finset (Fin d)) ⊆ Finset.univ.erase m_i := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rcases hm with rfl | rfl
        · exact hm_ih.symm
        · exact hm_iW.symm
      rw [← Finset.sum_subset hsub, Finset.sum_pair hm_hW, hm_h, hm_W]
      · dsimp only [c_h, q, uRay]; push_cast; ring
      · intro m hm_er hm_not
        have hmi' : m ≠ m_i := (Finset.mem_erase.mp hm_er).1
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
        obtain ⟨k, hkl, hki, hkh, hray⟩ := hother_rays m hm_not.2 hmi' hm_not.1
        rw [hray, hptG.2 k hkl hki hkh, mul_zero]
    -- Show `c_h = -1`: test `L.vertex σ_h ∈ G` (`-1 ≤ c_h`) and releasing `y_h` at `σ_i` (`c_h ≤ -1`).
    have hch_ge : -1 ≤ c_h := by
      have hnn : 0 ≤ DR L uRay (toReal (L.vertex σ_h)) :=
        mem_toSet_iff_DR.mp (L.vertex_mem σ_h) uRay
      rw [hU_on_G _ hvh_G0.1, hvh_i, hvh_h, hvh_G0.2] at hnn
      have : (-1 : ℝ) ≤ (c_h : ℝ) := by linarith
      exact_mod_cast this
    have hch_le : c_h ≤ -1 := by
      obtain ⟨m_h', hm_h'⟩ := F.adj_shares σ_top m_i m_h hm_ih.symm
      rw [hm_h] at hm_h'
      let pt_step : Fin d → ℝ := toReal (L.vertex σ_i + F.edgeStep σ_i m_h')
      have hstepL : pt_step ∈ L.toSet := L.first_step_mem σ_i m_h'
      have hslack_step : ∀ m : Fin d, DR L (F.coneRays σ_i m) pt_step = if m = m_h' then 1 else 0 := by
        intro m; dsimp only [pt_step]
        rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_i m_h')), DR_add_smul_int, DR_tight]
        dsimp only [E]
        rw [F.intPairing_coneRay_edgeStep]
        split_ifs <;> simp
      have hstep_W : DR L (sf.termRay l) pt_step = 0 := by
        obtain ⟨m_W', hm_W'⟩ := F.adj_shares σ_top m_i m_W hm_iW.symm
        rw [hm_W] at hm_W'
        rw [← hm_W', hslack_step m_W']
        have hne : m_W' ≠ m_h' := fun e => by
          have : sf.termRay l = sf.yRay h := hm_W'.symm.trans (e ▸ hm_h')
          exact oppRay_ne_coneRays F (sf.baseCone l) (sf.xIdx l) (sf.basePerm l h)
            (by rw [sf.coneRays_yIdx l h hhl, ← this]; rfl)
        simp [hne]
      have hstep_k : ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt_step = 0 := by
        intro k hkl hki hkh
        obtain ⟨m_k, hm_k⟩ := hother_slot k hkl
        have hmk_ne : m_k ≠ m_i := fun e => hki (sf.yRay_injective (hm_k.symm.trans (e ▸ hm_i)))
        obtain ⟨m_k', hm_k'⟩ := F.adj_shares σ_top m_i m_k hmk_ne
        rw [hm_k] at hm_k'
        rw [← hm_k', hslack_step m_k']
        have hne : m_k' ≠ m_h' := fun e => hkh (sf.yRay_injective (hm_k'.symm.trans (e ▸ hm_h')))
        simp [hne]
      have hstep_U : DR L uRay pt_step = 0 := by
        dsimp only [uRay, oppRay]
        change DR L (F.coneRays σ_i (oppIdx F σ_top m_i)) pt_step = 0
        rw [hslack_step]
        have hne : oppIdx F σ_top m_i ≠ m_h' := fun e =>
          oppRay_ne_coneRays F σ_top m_i m_h (by rw [hm_h, ← hm_h', ← e]; rfl)
        simp [hne]
      have hstep_h : DR L (sf.yRay h) pt_step = 1 := by rw [← hm_h', hslack_step m_h']; simp
      have hstep_G0 : pt_step ∈ G0 := ⟨⟨hstepL, hstep_k⟩, hstep_W⟩
      have hU0 := hU_on_G pt_step hstep_G0.1
      rw [hstep_U, hstep_h, hstep_W] at hU0
      have hsum1 := hG0_sum_le1 pt_step hstep_G0
      rw [hstep_h] at hsum1
      have : (c_h : ℝ) ≤ -1 := by linarith
      exact_mod_cast this
    have hch : c_h = -1 := le_antisymm hch_le hch_ge
    have hU_eq : ∀ pt ∈ G,
        DR L uRay pt = 1 - DR L (sf.yRay i) pt - DR L (sf.yRay h) pt +
          (q : ℝ) * DR L (sf.termRay l) pt := by
      intro pt hptG
      have h := hU_on_G pt hptG
      rw [hch] at h; push_cast at h; linarith
    -- Testing `pt_low ∈ G` gives `1 ≤ q * W(pt_low)`, forcing `1 ≤ q`!
    have hq_ge1 : 1 ≤ q := by
      have hnn : 0 ≤ DR L uRay pt_low := mem_toSet_iff_DR.mp hlowL uRay
      rw [hU_eq pt_low ⟨hlowL, hlowk⟩, hlowi, hlowh] at hnn
      have hW_nn : 0 ≤ DR L (sf.termRay l) pt_low := mem_toSet_iff_DR.mp hlowL (sf.termRay l)
      by_contra hq_le0
      push Not at hq_le0
      have hqr : (q : ℝ) ≤ 0 := by exact_mod_cast (by omega : q ≤ 0)
      have hmul : (q : ℝ) * DR L (sf.termRay l) pt_low ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hqr hW_nn
      linarith
    have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    -- `uRay` is also a ray of `σ_h` (since `D L uRay (L.vertex σ_h) = 0`).
    have hu_in_σh : ∃ m_u : Fin d, F.coneRays σ_h m_u = uRay := by
      refine exists_coneRay_of_D_eq_zero (L := L) ?_
      have h := hU_eq (toReal (L.vertex σ_h)) hvh_G0.1
      rw [hvh_i, hvh_h, hvh_G0.2, DR_toReal] at h
      have h0 : ((D L uRay (L.vertex σ_h) : ℤ) : ℝ) = 0 := by linarith
      exact_mod_cast h0
    -- Lift `σ_i` to `W = 1`: `(W, y_i, y_h) = (1, 1 + q, 0)`.
    obtain ⟨m_Wi, hm_Wi⟩ := F.adj_shares σ_top m_i m_W hm_iW.symm
    rw [hm_W] at hm_Wi
    let pt_lift_i : Fin d → ℝ := toReal (L.vertex σ_i + F.edgeStep σ_i m_Wi)
    have hli_L : pt_lift_i ∈ L.toSet := L.first_step_mem σ_i m_Wi
    have hli_slack : ∀ m : Fin d, DR L (F.coneRays σ_i m) pt_lift_i = if m = m_Wi then 1 else 0 := by
      intro m; dsimp only [pt_lift_i]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_i m_Wi)), DR_add_smul_int, DR_tight]
      dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]
      split_ifs <;> simp
    have hli_W : DR L (sf.termRay l) pt_lift_i = 1 := by rw [← hm_Wi, hli_slack m_Wi]; simp
    have hli_h : DR L (sf.yRay h) pt_lift_i = 0 := by
      obtain ⟨m_h', hm_h'⟩ := F.adj_shares σ_top m_i m_h hm_ih.symm
      rw [hm_h] at hm_h'
      rw [← hm_h', hli_slack m_h']
      have hne : m_h' ≠ m_Wi := fun e =>
        oppRay_ne_coneRays F (sf.baseCone l) (sf.xIdx l) (sf.basePerm l h)
          (by rw [sf.coneRays_yIdx l h hhl, ← hm_h', e, hm_Wi]; rfl)
      simp [hne]
    have hli_k : ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt_lift_i = 0 := by
      intro k hkl hki hkh
      obtain ⟨m_k, hm_k⟩ := hother_slot k hkl
      have hmk_ne : m_k ≠ m_i := fun e => hki (sf.yRay_injective (hm_k.symm.trans (e ▸ hm_i)))
      obtain ⟨m_k', hm_k'⟩ := F.adj_shares σ_top m_i m_k hmk_ne
      rw [hm_k] at hm_k'
      rw [← hm_k', hli_slack m_k']
      have hne : m_k' ≠ m_Wi := fun e =>
        oppRay_ne_coneRays F (sf.baseCone l) (sf.xIdx l) (sf.basePerm l k)
          (by rw [sf.coneRays_yIdx l k hkl, ← hm_k', e, hm_Wi]; rfl)
      simp [hne]
    have hli_U : DR L uRay pt_lift_i = 0 := by
      dsimp only [uRay, oppRay]
      change DR L (F.coneRays σ_i (oppIdx F σ_top m_i)) pt_lift_i = 0
      rw [hli_slack]
      have hne : oppIdx F σ_top m_i ≠ m_Wi := fun e =>
        oppRay_ne_coneRays F σ_top m_i m_W (by rw [hm_W, ← hm_Wi, ← e]; rfl)
      simp [hne]
    have hli_i : DR L (sf.yRay i) pt_lift_i = 1 + (q : ℝ) := by
      have h := hU_eq pt_lift_i ⟨hli_L, hli_k⟩
      rw [hli_U, hli_h, hli_W] at h
      linarith
    -- Lift `σ_h` to `W = 1`: `(W, y_i, y_h) = (1, 0, 1 + q)`.
    obtain ⟨m_Wh, hm_Wh⟩ := F.adj_shares σ_top m_h m_W hm_hW.symm
    rw [hm_W] at hm_Wh
    let pt_lift_h : Fin d → ℝ := toReal (L.vertex σ_h + F.edgeStep σ_h m_Wh)
    have hlh_L : pt_lift_h ∈ L.toSet := L.first_step_mem σ_h m_Wh
    have hlh_slack : ∀ m : Fin d, DR L (F.coneRays σ_h m) pt_lift_h = if m = m_Wh then 1 else 0 := by
      intro m; dsimp only [pt_lift_h]
      rw [toReal_add, ← one_smul ℝ (toReal (F.edgeStep σ_h m_Wh)), DR_add_smul_int, DR_tight]
      dsimp only [E]
      rw [F.intPairing_coneRay_edgeStep]
      split_ifs <;> simp
    have hlh_W : DR L (sf.termRay l) pt_lift_h = 1 := by rw [← hm_Wh, hlh_slack m_Wh]; simp
    have hlh_i : DR L (sf.yRay i) pt_lift_h = 0 := by
      obtain ⟨m_i', hm_i'⟩ := F.adj_shares σ_top m_h m_i hm_ih
      rw [hm_i] at hm_i'
      rw [← hm_i', hlh_slack m_i']
      have hne : m_i' ≠ m_Wh := fun e =>
        oppRay_ne_coneRays F (sf.baseCone l) (sf.xIdx l) (sf.basePerm l i)
          (by rw [sf.coneRays_yIdx l i hil, ← hm_i', e, hm_Wh]; rfl)
      simp [hne]
    have hlh_k : ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt_lift_h = 0 := by
      intro k hkl hki hkh
      obtain ⟨m_k, hm_k⟩ := hother_slot k hkl
      have hmk_ne : m_k ≠ m_h := fun e => hkh (sf.yRay_injective (hm_k.symm.trans (e ▸ hm_h)))
      obtain ⟨m_k', hm_k'⟩ := F.adj_shares σ_top m_h m_k hmk_ne
      rw [hm_k] at hm_k'
      rw [← hm_k', hlh_slack m_k']
      have hne : m_k' ≠ m_Wh := fun e =>
        oppRay_ne_coneRays F (sf.baseCone l) (sf.xIdx l) (sf.basePerm l k)
          (by rw [sf.coneRays_yIdx l k hkl, ← hm_k', e, hm_Wh]; rfl)
      simp [hne]
    have hlh_U : DR L uRay pt_lift_h = 0 := by
      obtain ⟨m_u, hm_u⟩ := hu_in_σh
      rw [← hm_u, hlh_slack m_u]
      have hne : m_u ≠ m_Wh := fun e =>
        oppRay_ne_coneRays F σ_top m_i m_W (by rw [hm_W, ← hm_Wh, ← e, hm_u])
      simp [hne]
    have hlh_h : DR L (sf.yRay h) pt_lift_h = 1 + (q : ℝ) := by
      have h := hU_eq pt_lift_h ⟨hlh_L, hlh_k⟩
      rw [hlh_U, hlh_i, hlh_W] at h
      linarith
    -- Convex combination 1: `(1, 1, q) = (1/(1+q)) (1, 1+q, 0) + (q/(1+q)) (1, 0, 1+q)`.
    have hq1_pos : (0 : ℝ) < 1 + (q : ℝ) := by linarith
    have hq1_ne : (1 : ℝ) + (q : ℝ) ≠ 0 := ne_of_gt hq1_pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hsum_w1 : 1 / (1 + (q : ℝ)) + (q : ℝ) / (1 + (q : ℝ)) = 1 := by
      field_simp [hq1_ne]
    let pt_1q : Fin d → ℝ :=
      (1 / (1 + (q : ℝ))) • pt_lift_i + ((q : ℝ) / (1 + (q : ℝ))) • pt_lift_h
    have h1q_L : pt_1q ∈ L.toSet :=
      L.convex_toSet hli_L hlh_L (div_nonneg zero_le_one (le_of_lt hq1_pos))
        (div_nonneg (le_of_lt hq_pos) (le_of_lt hq1_pos)) hsum_w1
    have h1q_W : DR L (sf.termRay l) pt_1q = 1 := by
      dsimp only [pt_1q]; rw [DR_convex_comb L _ hsum_w1, hli_W, hlh_W]; linarith
    have h1q_i : DR L (sf.yRay i) pt_1q = 1 := by
      dsimp only [pt_1q]; rw [DR_convex_comb L _ hsum_w1, hli_i, hlh_i]
      field_simp [hq1_ne]; ring
    have h1q_h : DR L (sf.yRay h) pt_1q = (q : ℝ) := by
      dsimp only [pt_1q]; rw [DR_convex_comb L _ hsum_w1, hli_h, hlh_h]
      field_simp [hq1_ne]; ring
    have h1q_k : ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt_1q = 0 := by
      intro k hkl hki hkh
      dsimp only [pt_1q]; rw [DR_convex_comb L _ hsum_w1, hli_k k hkl hki hkh, hlh_k k hkl hki hkh]
      ring
    -- Convex combination 2: `(1/q, 1, 1) = (1 - 1/q)(0, 1, 0) + (1/q)(1, 1, q)`.
    have hq_inv_le1 : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hqr
    let pt_hi : Fin d → ℝ := (1 - 1 / (q : ℝ)) • toReal (L.vertex σ_i) + (1 / (q : ℝ)) • pt_1q
    have hhi_L : pt_hi ∈ L.toSet :=
      L.convex_toSet (L.vertex_mem σ_i) h1q_L (by linarith)
        (div_nonneg zero_le_one (le_of_lt hq_pos)) (by ring)
    have hhi_W : DR L (sf.termRay l) pt_hi = 1 / (q : ℝ) := by
      dsimp only [pt_hi]; rw [DR_convex_comb L _ (by ring), hvi_G0.2, h1q_W]; ring
    have hhi_i : DR L (sf.yRay i) pt_hi = 1 := by
      dsimp only [pt_hi]; rw [DR_convex_comb L _ (by ring), hvi_i, h1q_i]; ring
    have hhi_h : DR L (sf.yRay h) pt_hi = 1 := by
      dsimp only [pt_hi]; rw [DR_convex_comb L _ (by ring), hvi_h, h1q_h]
      field_simp [hq_ne]; ring
    have hhi_k : ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → DR L (sf.yRay k) pt_hi = 0 := by
      intro k hkl hki hkh
      dsimp only [pt_hi]
      rw [DR_convex_comb L _ (by ring), hvi_G0.1.2 k hkl hki hkh, h1q_k k hkl hki hkh]
      ring
    have hhi_x : DR L sf.xRay pt_hi = (D_l : ℝ) + (α_i : ℝ) + (α_h : ℝ) - 1 / (q : ℝ) := by
      have h := hW_on_G pt_hi hhi_k
      rw [hhi_W, hhi_i, hhi_h] at h
      linarith
    exact hinterp pt_hi hhi_L hhi_i hhi_h hhi_k t ht1 (by linarith)

/-- Integer lattice-point corollary of Lemma `twomass` (`two_prescribed_masses`). -/
theorem two_prescribed_masses_int (sf : SimplexFacet F) (L : SmoothPolytopeD F)
    {l i h : Fin d} (hil : i ≠ l) (hhl : h ≠ l) (hih : i ≠ h)
    (hab : 2 ≤ sf.a L + sf.b)
    (t : ℤ) (ht1 : 1 ≤ t) (httop : t ≤ sf.axisLen L l + sf.β l i + sf.β l h - 1) :
    ∃ p : Fin d → ℤ, InP L p ∧ D L sf.xRay p = t ∧
      D L (sf.yRay i) p = 1 ∧ D L (sf.yRay h) p = 1 ∧
      ∀ k : Fin d, k ≠ l → k ≠ i → k ≠ h → D L (sf.yRay k) p = 0 := by
  have : Nonempty (Fin d) := ⟨l⟩
  have hreal := (two_prescribed_masses sf L hil hhl hih hab).1 (t : ℝ)
    (by exact_mod_cast ht1) (by
      have : (t : ℝ) ≤ ((sf.axisLen L l + sf.β l i + sf.β l h - 1 : ℤ) : ℝ) := by
        exact_mod_cast httop
      simpa using this)
  obtain ⟨pt, hptL, hptx, hpti, hpth, hptk⟩ := hreal
  let Y : Fin d → ℤ := fun k =>
    if k = i then 1 else if k = h then 1
    else if k = l then sf.a L + sf.b * t - 2 else 0
  have hpty : ∀ k : Fin d, DR L (sf.yRay k) pt = (Y k : ℝ) := by
    intro k
    dsimp only [Y]
    by_cases hki : k = i
    · subst hki; simp [hpti]
    · by_cases hkh : k = h
      · subst hkh; simp [hki, hpth]
      · by_cases hkl : k = l
        · subst hkl
          simp only [hki, hkh, ↓reduceIte]
          have hsum := sf.mass_sum_real L pt
          rw [hptx] at hsum
          have hsub : ({i, h, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub] at hsum
          · rw [Finset.sum_insert (by simp [hih, hil]), Finset.sum_insert (by simp [hhl]),
              Finset.sum_singleton, hpti, hpth] at hsum
            push_cast; linarith
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            exact hptk r hr.2.2 hr.1 hr.2.1
        · simp [hki, hkh, hkl, hptk k hkl hki hkh]
  obtain ⟨p, hpL, hpx, hpy⟩ := sf.exists_int_of_real_slice L ⟨pt, hptL, hptx, hpty⟩
  refine ⟨p, hpL, hpx, ?_, ?_, ?_⟩
  · rw [hpy i]; simp [Y]
  · rw [hpy h]; simp [Y, hih.symm]
  · intro k hkl hki hkh; rw [hpy k]; simp [Y, hkl, hki, hkh]

end TwoPrescribedMasses

/-! ### 6. Lemma `allone` (All-one target masses at a terminal marked tetrahedron, Section 6) -/

section AllOneTetrahedron

/-- **Lemma `allone` (Left side `L₀ = P`):**
    On a 4D simplex facet (marked tetrahedron) `sf`, suppose `H_R ≥ 5`, `H_x ≥ 1` (in particular
    `H_x ≥ 5` from Lemma `depth`), and `H_r = 1` for all `r ≠ l`.
    If `a_P + b ≥ 3` and `D_P + ∑_{r ≠ l} α_r ≤ 5`, then `Split P Q z` holds directly:
    place `(1; 1, 1, 1)` on the full first layer of `P` and `(H_x - 1; 0, 0, 0)` on the pure
    `l`-axis of `Q`. -/
theorem all_one_terminal_tetrahedron_left {F : SmoothFanD 4} (sf : SimplexFacet F)
    (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) (l : Fin 4)
    (hHR : 5 ≤ D (P.add Q) (sf.termRay l) z)
    (hHx : 1 ≤ D (P.add Q) sf.xRay z)
    (hHr : ∀ r : Fin 4, r ≠ l → D (P.add Q) (sf.yRay r) z = 1)
    (habP : 3 ≤ sf.a P + sf.b)
    (hDP : sf.axisLen P l + ∑ r ∈ Finset.univ.erase l, sf.β l r ≤ 5) :
    Split P Q z := by
  set Hx : ℤ := D (P.add Q) sf.xRay z
  -- Step 1: `5 ≤ H_R = D_P + D_Q - H_x + ∑_{r ≠ l} α_r ≤ 5 + D_Q - H_x`, so `H_x ≤ D_Q`.
  have hHx_le_DQ : Hx ≤ sf.axisLen Q l := by
    have hHR_eq := sf.D_termRay_add P Q l z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), sf.β_self, zero_mul, zero_add] at hHR_eq
    have hsum_eq : ∑ r ∈ Finset.univ.erase l, sf.β l r * D (P.add Q) (sf.yRay r) z
        = ∑ r ∈ Finset.univ.erase l, sf.β l r :=
      Finset.sum_congr rfl fun r hr => by rw [hHr r (Finset.mem_erase.mp hr).1, mul_one]
    rw [hsum_eq] at hHR_eq
    omega
  -- Step 2: Construct `p ∈ P ∩ ℤ^4` at `(x = 1, y_{r ≠ l} = 1, y_l = a_P + b - 3)` on the full first layer.
  let Y_P : Fin 4 → ℤ := fun r => if r = l then sf.a P + sf.b - 3 else 1
  have hYP_nn : ∀ r : Fin 4, (0 : ℝ) ≤ (Y_P r : ℝ) := fun r => by
    dsimp only [Y_P]; split_ifs
    · exact_mod_cast (by omega : (0 : ℤ) ≤ sf.a P + sf.b - 3)
    · norm_num
  have hYP_sum : ∑ r : Fin 4, (Y_P r : ℝ) = (sf.a P : ℝ) + (sf.b : ℝ) * 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    have hcard : (Finset.univ.erase l).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
    have hrest : ∑ r ∈ Finset.univ.erase l, (Y_P r : ℝ) = 3 := by
      have hterm : ∀ r ∈ Finset.univ.erase l, (Y_P r : ℝ) = 1 := fun r hr => by
        dsimp only [Y_P]; simp [(Finset.mem_erase.mp hr).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]; norm_num
    rw [hrest]
    dsimp only [Y_P]; simp only [↓reduceIte]; push_cast; ring
  have hfullP1 : ∀ k : Fin 4, (1 : ℝ) ≤ (sf.axisLen P k : ℝ) := fun k => by
    exact_mod_cast sf.axisLen_pos P k
  have htotP1 : (0 : ℝ) < (sf.a P : ℝ) + (sf.b : ℝ) * 1 := by
    have : (3 : ℝ) ≤ (sf.a P : ℝ) + (sf.b : ℝ) := by exact_mod_cast habP
    linarith
  obtain ⟨ptP, hptPL, hptPx, hptPy⟩ :=
    sf.mem_full_layer P zero_le_one hfullP1 htotP1 (fun r => (Y_P r : ℝ)) hYP_nn hYP_sum
  obtain ⟨p, hpP, hpx, hpy⟩ :=
    sf.exists_int_of_real_slice P (m := (1 : ℤ)) ⟨ptP, hptPL, by rw [Int.cast_one]; exact hptPx, hptPy⟩
  -- Step 3: Construct `q ∈ Q ∩ ℤ^4` at `(x = H_x - 1, y_{r ≠ l} = 0)` on the pure `l`-axis of `Q`.
  let q : Fin 4 → ℤ := Q.vertex (sf.baseCone l) + (Hx - 1) • F.edgeStep (sf.baseCone l) (sf.xIdx l)
  have hqQ : InP Q q := by
    refine inP_iff.mpr ?_
    have hq_real : toReal q = sf.purePtR Q l ((Hx - 1 : ℤ) : ℝ) := by
      dsimp only [q, SimplexFacet.purePtR]
      rw [toReal_add, toReal_smul]
    rw [hq_real]
    exact sf.purePtR_mem Q l (by exact_mod_cast (by omega : (0 : ℤ) ≤ Hx - 1))
      (by exact_mod_cast (by omega : Hx - 1 ≤ sf.axisLen Q l))
  have hqx : D Q sf.xRay q = Hx - 1 := by
    dsimp only [q]
    rw [D_add, ← sf.coneRays_xIdx l, D_tight, E_smul]
    dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]
    simp
  have hqy : ∀ r : Fin 4, r ≠ l → D Q (sf.yRay r) q = 0 := by
    intro r hrl
    dsimp only [q]
    rw [D_add, ← sf.coneRays_yIdx l r hrl, D_tight, E_smul]
    dsimp only [E]
    rw [F.intPairing_coneRay_edgeStep]
    have hne : sf.basePerm l r ≠ sf.xIdx l := fun e => hrl ((sf.basePerm l).injective e)
    simp [hne]
  -- Step 4: Verify `p + q = z` by matching all 4 incident slacks at `sf.baseCone l`.
  have hpq_eq : p + q = z := by
    rw [← chartPt_coords (P.add Q) (sf.baseCone l) (p + q),
        ← chartPt_coords (P.add Q) (sf.baseCone l) z]
    congr 1
    funext idx
    set r := (sf.basePerm l).symm idx
    have hidx : idx = sf.basePerm l r := ((sf.basePerm l).apply_symm_apply idx).symm
    have hray : F.coneRays (sf.baseCone l) idx = if r = l then sf.xRay else sf.yRay r := by
      conv_lhs => rw [hidx]
      exact sf.baseCone_ray l r
    have hD_add : ∀ ray : F.RayIdx, D (P.add Q) ray (p + q) = D P ray p + D Q ray q := by
      intro ray; simp only [D, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hray, hD_add]
    by_cases hrl : r = l
    · rw [hrl]; simp only [↓reduceIte, hpx, hqx]; dsimp only [Hx]; omega
    · simp only [hrl, ↓reduceIte, hpy r, hqy r hrl, hHr r hrl]
      dsimp only [Y_P]; simp [hrl]
  exact ⟨p, q, hpP, hqQ, hpq_eq⟩

/-- **Lemma `allone` (Symmetric statement for `L₀ ∈ {P, Q}`, Section 6):**
    At a marked tetrahedron `sf`, given `H_R ≥ 5`, `H_x ≥ 5` (even `H_x ≥ 1` suffices), and
    `H_r = 1` for all `r ≠ l`, if on either side `L₀ ∈ {P, Q}` we have `a_{L₀} + b ≥ 3` and
    `D_{L₀} + ∑_{r ≠ l} α_r ≤ 5`, then `Split P Q z`. -/
theorem all_one_terminal_tetrahedron {F : SmoothFanD 4} (sf : SimplexFacet F)
    (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) (l : Fin 4)
    (hHR : 5 ≤ D (P.add Q) (sf.termRay l) z)
    (hHx : 5 ≤ D (P.add Q) sf.xRay z)
    (hHr : ∀ r : Fin 4, r ≠ l → D (P.add Q) (sf.yRay r) z = 1)
    (hside : (3 ≤ sf.a P + sf.b ∧ sf.axisLen P l + ∑ r ∈ Finset.univ.erase l, sf.β l r ≤ 5) ∨
             (3 ≤ sf.a Q + sf.b ∧ sf.axisLen Q l + ∑ r ∈ Finset.univ.erase l, sf.β l r ≤ 5)) :
    Split P Q z := by
  rcases hside with ⟨habP, hDP⟩ | ⟨habQ, hDQ⟩
  · exact all_one_terminal_tetrahedron_left sf P Q z l hHR (by omega) hHr habP hDP
  · have hD_comm : ∀ ray : F.RayIdx, D (Q.add P) ray z = D (P.add Q) ray z := by
      intro ray; simp only [D, SmoothPolytopeD.add]; ring
    exact (all_one_terminal_tetrahedron_left sf Q P z l
      (by rwa [hD_comm]) (by rw [hD_comm]; omega) (fun r hrl => by rw [hD_comm]; exact hHr r hrl)
      habQ hDQ).flip

end AllOneTetrahedron

end Oda4D
