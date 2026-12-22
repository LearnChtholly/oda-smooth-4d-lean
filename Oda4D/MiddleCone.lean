/-
  Oda4D/MiddleCone.lean
  Parallel opposite facets of width 2 (`ParallelSlab2`), Lemma `middlecone`
  (middle section integrality and tangent-cone step property), exact edge splitting
  (`slab2_slice_add`), Proposition `narrow`(2) (`narrow_simplex_middle_split` and 4D
  specialization), and Appendix B.2 (`missing_middle_corner_is_two_simplex`,
  `missing_middle_corner_splits`).
-/
import Oda4D.Defs
import Oda4D.Combinatorics
import Oda4D.Geometry
import Oda4D.LinkFan4D
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Order.Compact

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  mem_convexHull_range_iff_exists_weights)

/-! ### 0. General small algebraic and topological helpers -/

private lemma intPairing_neg_left' {d : ℕ} (u x : Fin d → ℤ) :
    intPairing (-u) x = -intPairing u x := by
  simp [intPairing, Finset.sum_neg_distrib]

private lemma pairing_neg_left' {d : ℕ} (u x : Fin d → ℝ) :
    pairing (-u) x = -pairing u x := by
  simp [pairing, Finset.sum_neg_distrib]

private lemma DR_toReal {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (r : F.RayIdx)
    (p : Fin d → ℤ) :
    DR L r (toReal p) = (D L r p : ℝ) := by
  simp [DR, D, pairing_toReal]

private lemma mem_slice_iff_DR {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    {r : F.RayIdx} {h : ℝ} {x : Fin d → ℝ} :
    x ∈ slice L r h ↔ x ∈ L.toSet ∧ DR L r x = h := by
  constructor
  · rintro ⟨hx, heq⟩; refine ⟨hx, ?_⟩; unfold DR; linarith
  · rintro ⟨hx, heq⟩; refine ⟨hx, ?_⟩; unfold DR at heq; linarith

private lemma DR_convex_comb {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (r : F.RayIdx)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → Fin d → ℝ)
    (hw1 : ∑ i ∈ s, w i = 1) :
    DR L r (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i * DR L r (x i) := by
  unfold DR
  rw [pairing_sum_right]
  have h1 : ∑ i ∈ s, w i * ((L.h r : ℝ) - pairing (toReal (F.ray r)) (x i))
      = (∑ i ∈ s, w i) * (L.h r : ℝ) - ∑ i ∈ s, w i * pairing (toReal (F.ray r)) (x i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1, hw1, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_smul_right]

private lemma mem_convexHull_finite_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hfin : S.Finite) {x : E} :
    x ∈ convexHull ℝ S ↔
      ∃ (s : Finset E) (w : E → ℝ),
        (↑s : Set E) ⊆ S ∧ (∀ y ∈ s, 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x := by
  classical
  constructor
  · intro hx
    let _ : Fintype S := hfin.fintype
    have hx' : x ∈ convexHull ℝ (Set.range (Subtype.val : S → E)) := by
      simpa [Subtype.range_coe_subtype] using hx
    obtain ⟨lam, hlam0, hlam1, hxeq⟩ := mem_convexHull_range_iff_exists_weights _ hx'
    let s : Finset E := hfin.toFinset
    let w : E → ℝ := fun y => if hy : y ∈ S then lam ⟨y, hy⟩ else 0
    refine ⟨s, w, by simp [s], fun y hy => ?_, ?_, ?_⟩
    · have hyS : y ∈ S := hfin.mem_toFinset.mp hy
      simp [w, hyS, hlam0 ⟨y, hyS⟩]
    · calc ∑ y ∈ s, w y
          = ∑ y : S, lam y := by
            refine Finset.sum_bij (fun y hy => ⟨y, hfin.mem_toFinset.mp hy⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun y _ => ⟨y.1, hfin.mem_toFinset.mpr y.2, Subtype.ext rfl⟩)
              (fun y hy => by simp [w, hfin.mem_toFinset.mp hy])
        _ = 1 := hlam1
    · calc ∑ y ∈ s, w y • y
          = ∑ y : S, lam y • y.1 := by
            refine Finset.sum_bij (fun y hy => ⟨y, hfin.mem_toFinset.mp hy⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun y _ => ⟨y.1, hfin.mem_toFinset.mpr y.2, Subtype.ext rfl⟩)
              (fun y hy => by simp [w, hfin.mem_toFinset.mp hy])
        _ = x := hxeq
  · rintro ⟨s, w, hs, hw0, hw1, hxeq⟩
    rw [← hxeq]
    exact (convex_convexHull ℝ S).sum_mem hw0 hw1 fun y hy => subset_convexHull ℝ S (hs hy)

/-- Minimum of a finite maximum of affine functions `t ↦ max_i (b i + t * c i)` when slopes
    take both signs: attained at some `t*` with active indices of both signs `c i₁ ≤ 0 ≤ c i₂`. -/
private lemma exists_min_finset_affine {ι : Type*} [Fintype ι] [Nonempty ι]
    (b c : ι → ℝ) (hneg : ∃ i : ι, c i < 0) (hpos : ∃ i : ι, 0 < c i) :
    ∃ (tStar M : ℝ),
      (∀ i : ι, b i + tStar * c i ≤ M) ∧
      (∃ i₁ : ι, b i₁ + tStar * c i₁ = M ∧ c i₁ ≤ 0) ∧
      (∃ i₂ : ι, b i₂ + tStar * c i₂ = M ∧ 0 ≤ c i₂) := by
  classical
  let f : ℝ → ℝ := fun t => Finset.univ.sup' Finset.univ_nonempty (fun i => b i + t * c i)
  have hf_le : ∀ (t : ℝ) (i : ι), b i + t * c i ≤ f t := fun t i =>
    Finset.le_sup' (f := fun j => b j + t * c j) (Finset.mem_univ i)
  have hf_att : ∀ t : ℝ, ∃ i : ι, b i + t * c i = f t := fun t => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => b j + t * c j)
    exact ⟨i, hi.symm⟩
  have hf_cont : Continuous f := by
    have hgen : ∀ (s : Finset ι) (hs : s.Nonempty),
        Continuous (fun t : ℝ => s.sup' hs (fun i => b i + t * c i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
      | @insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simpa using (show Continuous (fun t : ℝ => b a + t * c a) by fun_prop)
        · have heq : (fun t : ℝ => (insert a s).sup' (Finset.insert_nonempty a s) (fun i => b i + t * c i))
              = fun t : ℝ => max (b a + t * c a) (s.sup' hne (fun i => b i + t * c i)) := by
            ext t; rw [Finset.sup'_insert hne]
          rw [heq]
          exact (show Continuous (fun t : ℝ => b a + t * c a) by fun_prop).max (ih hne)
    exact hgen Finset.univ Finset.univ_nonempty
  obtain ⟨iNeg, hiNeg⟩ := hneg
  obtain ⟨iPos, hiPos⟩ := hpos
  let R : ℝ := max 1 (max ((f 0 - b iPos) / c iPos + 1) ((f 0 - b iNeg) / (-c iNeg) + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hcompact : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hne_Icc : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨tStar, htStar_mem, htStar_min⟩ := hcompact.exists_isMinOn hne_Icc hf_cont.continuousOn
  have hglobal : ∀ t : ℝ, f tStar ≤ f t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-R) R
    · exact htStar_min ht
    · have ht0 : f tStar ≤ f 0 := htStar_min ⟨by linarith, by linarith⟩
      rcases lt_or_ge t (-R) with hlt | hge
      · have hR_neg : (f 0 - b iNeg) / (-c iNeg) + 1 ≤ R :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hcpos : 0 < -c iNeg := by linarith
        have hmul : (f 0 - b iNeg) + (-c iNeg) ≤ R * (-c iNeg) := by
          have := (div_le_iff₀ hcpos).mp (show (f 0 - b iNeg) / (-c iNeg) ≤ R - 1 by linarith)
          linarith
        have hbound : f 0 ≤ b iNeg + t * c iNeg := by nlinarith
        exact ht0.trans (hbound.trans (hf_le t iNeg))
      · have hgt : R < t := by
          by_contra hle; push Not at hle; exact ht ⟨hge, hle⟩
        have hR_p : (f 0 - b iPos) / c iPos + 1 ≤ R :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hmul : (f 0 - b iPos) + c iPos ≤ R * c iPos := by
          have := (div_le_iff₀ hiPos).mp (show (f 0 - b iPos) / c iPos ≤ R - 1 by linarith)
          linarith
        have hbound : f 0 ≤ b iPos + t * c iPos := by nlinarith
        exact ht0.trans (hbound.trans (hf_le t iPos))
  let M : ℝ := f tStar
  refine ⟨tStar, M, fun i => hf_le tStar i, ?_, ?_⟩
  · by_contra hno; push Not at hno
    -- Every active index at `tStar` has `c i > 0`. Decreasing `tStar` strictly decreases `f`.
    let Inactive : Finset ι := Finset.univ.filter fun i => b i + tStar * c i < M
    let Active : Finset ι := Finset.univ.filter fun i => b i + tStar * c i = M
    have hAct_ne : Active.Nonempty := by
      obtain ⟨i, hi⟩ := hf_att tStar
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hstep_pos : ∃ ε : ℝ, 0 < ε ∧ ∀ i : ι, b i + (tStar - ε) * c i < M := by
      by_cases hIn_ne : Inactive.Nonempty
      · let gap : ι → ℝ := fun i => (M - (b i + tStar * c i)) / (|c i| + 1)
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Inactive.exists_min_image gap hIn_ne
        have hi₀_lt : b i₀ + tStar * c i₀ < M := (Finset.mem_filter.mp hi₀_mem).2
        have hgap_pos : 0 < gap i₀ := by
          dsimp [gap]
          exact div_pos (by linarith) (by positivity)
        refine ⟨gap i₀ / 2, by linarith, fun i => ?_⟩
        by_cases hiA : b i + tStar * c i = M
        · have hci : 0 < c i := hno i hiA
          nlinarith
        · have hiI : i ∈ Inactive := Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, lt_of_le_of_ne (hf_le tStar i) hiA⟩
          have hle := hi₀_min i hiI
          have hden : 0 < |c i| + 1 := by positivity
          have hmul : gap i₀ * (|c i| + 1) ≤ M - (b i + tStar * c i) := by
            dsimp [gap] at hle
            exact (le_div_iff₀ hden).mp hle
          have hnegc : -c i ≤ |c i| := neg_le_abs (c i)
          nlinarith
      · refine ⟨1, zero_lt_one, fun i => ?_⟩
        have hiA : b i + tStar * c i = M := by
          by_contra hne
          exact hIn_ne ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, lt_of_le_of_ne (hf_le tStar i) hne⟩⟩
        have hci : 0 < c i := hno i hiA
        linarith
    obtain ⟨ε, _, hε⟩ := hstep_pos
    obtain ⟨i, hi⟩ := hf_att (tStar - ε)
    have hlt : f (tStar - ε) < M := hi ▸ hε i
    linarith [hglobal (tStar - ε)]
  · by_contra hno; push Not at hno
    -- Every active index at `tStar` has `c i < 0`. Increasing `tStar` strictly decreases `f`.
    let Inactive : Finset ι := Finset.univ.filter fun i => b i + tStar * c i < M
    have hstep_pos : ∃ ε : ℝ, 0 < ε ∧ ∀ i : ι, b i + (tStar + ε) * c i < M := by
      by_cases hIn_ne : Inactive.Nonempty
      · let gap : ι → ℝ := fun i => (M - (b i + tStar * c i)) / (|c i| + 1)
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Inactive.exists_min_image gap hIn_ne
        have hi₀_lt : b i₀ + tStar * c i₀ < M := (Finset.mem_filter.mp hi₀_mem).2
        have hgap_pos : 0 < gap i₀ := by
          dsimp [gap]
          exact div_pos (by linarith) (by positivity)
        refine ⟨gap i₀ / 2, by linarith, fun i => ?_⟩
        by_cases hiA : b i + tStar * c i = M
        · have hci : c i < 0 := hno i hiA
          nlinarith
        · have hiI : i ∈ Inactive := Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, lt_of_le_of_ne (hf_le tStar i) hiA⟩
          have hle := hi₀_min i hiI
          have hden : 0 < |c i| + 1 := by positivity
          have hmul : gap i₀ * (|c i| + 1) ≤ M - (b i + tStar * c i) := by
            dsimp [gap] at hle
            exact (le_div_iff₀ hden).mp hle
          have hposc : c i ≤ |c i| := le_abs_self (c i)
          nlinarith
      · refine ⟨1, zero_lt_one, fun i => ?_⟩
        have hiA : b i + tStar * c i = M := by
          by_contra hne
          exact hIn_ne ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, lt_of_le_of_ne (hf_le tStar i) hne⟩⟩
        have hci : c i < 0 := hno i hiA
        linarith
    obtain ⟨ε, _, hε⟩ := hstep_pos
    obtain ⟨i, hi⟩ := hf_att (tStar + ε)
    have hlt : f (tStar + ε) < M := hi ▸ hε i
    linarith [hglobal (tStar + ε)]

/-! ### 1. General Polytope Slice Decomposition along Vertices and Edges -/

/-- Generators of the section `slice L r h`: vertices of `L` at height `h`, and
    edge intersections of edges `[L.vertex σ, L.vertex (F.adj σ j)]` strictly crossing `h`. -/
def SliceGen {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (r : F.RayIdx) (h : ℝ) :
    Set (Fin d → ℝ) :=
  { x | (∃ σ : F.ConeIdx, (D L r (L.vertex σ) : ℝ) = h ∧ x = toReal (L.vertex σ)) ∨
        (∃ (σ : F.ConeIdx) (j : Fin d),
          (D L r (L.vertex σ) : ℝ) < h ∧
          h < (D L r (L.vertex (F.adj σ j)) : ℝ) ∧
          let t : ℝ := (h - (D L r (L.vertex σ) : ℝ)) /
            ((D L r (L.vertex (F.adj σ j)) : ℝ) - (D L r (L.vertex σ) : ℝ))
          x = (1 - t) • toReal (L.vertex σ) + t • toReal (L.vertex (F.adj σ j))) }

lemma sliceGen_finite {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (r : F.RayIdx) (h : ℝ) :
    (SliceGen L r h).Finite := by
  let S1 : Set (Fin d → ℝ) := Set.range (fun σ : F.ConeIdx => toReal (L.vertex σ))
  let S2 : Set (Fin d → ℝ) := Set.range (fun p : F.ConeIdx × Fin d =>
    let t : ℝ := (h - (D L r (L.vertex p.1) : ℝ)) /
      ((D L r (L.vertex (F.adj p.1 p.2)) : ℝ) - (D L r (L.vertex p.1) : ℝ))
    (1 - t) • toReal (L.vertex p.1) + t • toReal (L.vertex (F.adj p.1 p.2)))
  refine ((Set.finite_range _).union (Set.finite_range _)).subset (s := S1 ∪ S2) ?_
  rintro x (⟨σ, _, rfl⟩ | ⟨σ, j, _, _, rfl⟩)
  · exact Or.inl ⟨σ, rfl⟩
  · exact Or.inr ⟨(σ, j), rfl⟩

lemma sliceGen_subset_slice {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F) (r : F.RayIdx)
    (h : ℝ) : SliceGen L r h ⊆ slice L r h := by
  rintro x (⟨σ, hσ, rfl⟩ | ⟨σ, j, hlo, hhi, rfl⟩)
  · rw [mem_slice_iff_DR]
    exact ⟨L.vertex_mem σ, by rw [DR_toReal, hσ]⟩
  · set a : ℝ := (D L r (L.vertex σ) : ℝ)
    set b : ℝ := (D L r (L.vertex (F.adj σ j)) : ℝ)
    set t : ℝ := (h - a) / (b - a)
    have hba : 0 < b - a := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hba)
    have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
    rw [mem_slice_iff_DR]
    refine ⟨L.convex_toSet (L.vertex_mem σ) (L.vertex_mem (F.adj σ j))
      (by linarith) ht0 (by ring), ?_⟩
    unfold DR
    rw [pairing_add_right, pairing_smul_right, pairing_smul_right, pairing_toReal, pairing_toReal]
    have ha' : (intPairing (F.ray r) (L.vertex σ) : ℝ) = (L.h r : ℝ) - a := by
      dsimp only [a, D]; push_cast; ring
    have hb' : (intPairing (F.ray r) (L.vertex (F.adj σ j)) : ℝ) = (L.h r : ℝ) - b := by
      dsimp only [b, D]; push_cast; ring
    rw [ha', hb']
    have hne : b - a ≠ 0 := ne_of_gt hba
    dsimp only [t]
    field_simp [hne]
    ring

/-- **General polytope slice decomposition**: for any smooth polytope `L`, facet ray `r`, and
    real height `h`, `slice L r h` is the convex hull of its vertices at height `h` and the
    intersections of edges strictly crossing height `h`. -/
theorem slice_eq_convexHull_verts_and_edges {d : ℕ} {F : SmoothFanD d}
    (L : SmoothPolytopeD F) (r : F.RayIdx) (h : ℝ) :
    slice L r h = convexHull ℝ (SliceGen L r h) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min (sliceGen_subset_slice L r h) (slice_convex L r h))
  intro z hz
  have hz_mem : z ∈ L.toSet := hz.1
  have hz_DR : DR L r z = h := (mem_slice_iff_DR.mp hz).2
  by_cases hall_ge : ∀ σ : F.ConeIdx, h ≤ (D L r (L.vertex σ) : ℝ)
  · have hz_hull : z ∈ convexHull ℝ (Set.range (fun σ : F.ConeIdx => toReal (L.vertex σ))) := by
      rwa [← L.toSet_eq_convexHull_vertices]
    obtain ⟨lam, hlam0, hlam1, hz_eq⟩ := mem_convexHull_range_iff_exists_weights _ hz_hull
    have hsum_zero : ∑ σ : F.ConeIdx, lam σ * ((D L r (L.vertex σ) : ℝ) - h) = 0 := by
      have h1 : ∑ σ : F.ConeIdx, lam σ * (D L r (L.vertex σ) : ℝ) = h := by
        calc ∑ σ : F.ConeIdx, lam σ * (D L r (L.vertex σ) : ℝ)
            = ∑ σ : F.ConeIdx, lam σ * DR L r (toReal (L.vertex σ)) := by
              simp only [DR_toReal]
          _ = DR L r (∑ σ : F.ConeIdx, lam σ • toReal (L.vertex σ)) :=
              (DR_convex_comb L r Finset.univ lam _ hlam1).symm
          _ = DR L r z := by rw [hz_eq]
          _ = h := hz_DR
      calc ∑ σ : F.ConeIdx, lam σ * ((D L r (L.vertex σ) : ℝ) - h)
          = (∑ σ : F.ConeIdx, lam σ * (D L r (L.vertex σ) : ℝ)) - (∑ σ : F.ConeIdx, lam σ) * h := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = h - 1 * h := by rw [h1, hlam1]
        _ = 0 := by ring
    let Spos : Finset F.ConeIdx := Finset.univ.filter fun σ => 0 < lam σ
    have hsum_Spos : ∑ σ ∈ Spos, lam σ = 1 := by
      rw [← hlam1]
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hlam0 σ)
    have hz_Spos : ∑ σ ∈ Spos, lam σ • toReal (L.vertex σ) = z := by
      rw [← hz_eq]
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      rw [le_antisymm hnot (hlam0 σ), zero_smul]
    rw [← hz_Spos]
    refine (convex_convexHull ℝ (SliceGen L r h)).sum_mem (fun σ _ => hlam0 σ) hsum_Spos fun σ hσ => ?_
    have hpos : 0 < lam σ := (Finset.mem_filter.mp hσ).2
    have hterm0 : lam σ * ((D L r (L.vertex σ) : ℝ) - h) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
        mul_nonneg (hlam0 τ) (sub_nonneg.mpr (hall_ge τ))).mp hsum_zero σ (Finset.mem_univ σ)
    have hDh : (D L r (L.vertex σ) : ℝ) = h := by
      rcases mul_eq_zero.mp hterm0 with h0 | h0
      · linarith
      · linarith
    exact subset_convexHull ℝ _ (Or.inl ⟨σ, hDh, rfl⟩)
  · by_cases hall_le : ∀ σ : F.ConeIdx, (D L r (L.vertex σ) : ℝ) ≤ h
    · have hz_hull : z ∈ convexHull ℝ (Set.range (fun σ : F.ConeIdx => toReal (L.vertex σ))) := by
        rwa [← L.toSet_eq_convexHull_vertices]
      obtain ⟨lam, hlam0, hlam1, hz_eq⟩ := mem_convexHull_range_iff_exists_weights _ hz_hull
      have hsum_zero : ∑ σ : F.ConeIdx, lam σ * (h - (D L r (L.vertex σ) : ℝ)) = 0 := by
        have h1 : ∑ σ : F.ConeIdx, lam σ * (D L r (L.vertex σ) : ℝ) = h := by
          calc ∑ σ : F.ConeIdx, lam σ * (D L r (L.vertex σ) : ℝ)
              = ∑ σ : F.ConeIdx, lam σ * DR L r (toReal (L.vertex σ)) := by
                simp only [DR_toReal]
            _ = DR L r (∑ σ : F.ConeIdx, lam σ • toReal (L.vertex σ)) :=
                (DR_convex_comb L r Finset.univ lam _ hlam1).symm
            _ = DR L r z := by rw [hz_eq]
            _ = h := hz_DR
        calc ∑ σ : F.ConeIdx, lam σ * (h - (D L r (L.vertex σ) : ℝ))
            = (∑ σ : F.ConeIdx, lam σ) * h - ∑ σ : F.ConeIdx, lam σ * (D L r (L.vertex σ) : ℝ) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = 1 * h - h := by rw [h1, hlam1]
          _ = 0 := by ring
      let Spos : Finset F.ConeIdx := Finset.univ.filter fun σ => 0 < lam σ
      have hsum_Spos : ∑ σ ∈ Spos, lam σ = 1 := by
        rw [← hlam1]
        refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hlam0 σ)
      have hz_Spos : ∑ σ ∈ Spos, lam σ • toReal (L.vertex σ) = z := by
        rw [← hz_eq]
        refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        rw [le_antisymm hnot (hlam0 σ), zero_smul]
      rw [← hz_Spos]
      refine (convex_convexHull ℝ (SliceGen L r h)).sum_mem (fun σ _ => hlam0 σ) hsum_Spos fun σ hσ => ?_
      have hpos : 0 < lam σ := (Finset.mem_filter.mp hσ).2
      have hterm0 : lam σ * (h - (D L r (L.vertex σ) : ℝ)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun τ _ =>
          mul_nonneg (hlam0 τ) (sub_nonneg.mpr (hall_le τ))).mp hsum_zero σ (Finset.mem_univ σ)
      have hDh : (D L r (L.vertex σ) : ℝ) = h := by
        rcases mul_eq_zero.mp hterm0 with h0 | h0
        · linarith
        · linarith
      exact subset_convexHull ℝ _ (Or.inl ⟨σ, hDh, rfl⟩)
    · -- Strict crossing case: vertices lie strictly on both sides of `h`.
      push Not at hall_ge hall_le
      by_contra hnot
      have hcomp : IsCompact (convexHull ℝ (SliceGen L r h)) :=
        (sliceGen_finite L r h).isCompact_convexHull (𝕜 := ℝ)
      obtain ⟨f, u, hfu, hfz⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ _) hcomp.isClosed hnot
      let w : Fin d → ℝ := fun k => f (Pi.single k 1)
      have hf_eq : ∀ x : Fin d → ℝ, f x = pairing w x := by
        intro x
        have hx : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
        conv_lhs => rw [hx]
        rw [map_sum]
        simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
      let b : F.ConeIdx → ℝ := fun σ => pairing w (toReal (L.vertex σ))
      let c : F.ConeIdx → ℝ := fun σ => (D L r (L.vertex σ) : ℝ) - h
      have hneg : ∃ σ : F.ConeIdx, c σ < 0 := by
        obtain ⟨σ, hσ⟩ := hall_ge; exact ⟨σ, by dsimp [c]; linarith⟩
      have hpos : ∃ σ : F.ConeIdx, 0 < c σ := by
        obtain ⟨σ, hσ⟩ := hall_le; exact ⟨σ, by dsimp [c]; linarith⟩
      obtain ⟨tStar, M, hM_le, ⟨σ₁, hσ₁_eq, hσ₁_le⟩, ⟨σ₂, hσ₂_eq, hσ₂_ge⟩⟩ :=
        exists_min_finset_affine b c hneg hpos
      let W : Fin d → ℝ := w - tStar • toReal (F.ray r)
      have hW_eval : ∀ x : Fin d → ℝ,
          pairing W x = pairing w x + tStar * (DR L r x - h) - tStar * ((L.h r : ℝ) - h) := by
        intro x
        dsimp only [W, DR]
        have hsub : pairing (w - tStar • toReal (F.ray r)) x
            = pairing w x - tStar * pairing (toReal (F.ray r)) x := by
          rw [sub_eq_add_neg, pairing_add_left, pairing_neg_left', pairing_smul_left]; ring
        rw [hsub]; ring
      have hW_vert : ∀ σ : F.ConeIdx,
          pairing W (toReal (L.vertex σ)) = b σ + tStar * c σ - tStar * ((L.h r : ℝ) - h) := by
        intro σ
        rw [hW_eval, DR_toReal]
      have hW_le_L : ∀ x ∈ L.toSet, pairing W x ≤ M - tStar * ((L.h r : ℝ) - h) := by
        intro x hx
        have hx_hull : x ∈ convexHull ℝ (Set.range (fun σ : F.ConeIdx => toReal (L.vertex σ))) := by
          rwa [← L.toSet_eq_convexHull_vertices]
        obtain ⟨lam, hlam0, hlam1, hx_eq⟩ := mem_convexHull_range_iff_exists_weights _ hx_hull
        rw [← hx_eq, pairing_sum_right]
        calc ∑ σ : F.ConeIdx, pairing W (lam σ • toReal (L.vertex σ))
            = ∑ σ : F.ConeIdx, lam σ * pairing W (toReal (L.vertex σ)) := by
              refine Finset.sum_congr rfl fun σ _ => pairing_smul_right _ _ _
          _ ≤ ∑ σ : F.ConeIdx, lam σ * (M - tStar * ((L.h r : ℝ) - h)) := by
              refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hlam0 σ)
              rw [hW_vert]; linarith [hM_le σ]
          _ = M - tStar * ((L.h r : ℝ) - h) := by rw [← Finset.sum_mul, hlam1, one_mul]
      have hu_lt_M : u < M := by
        have hWz := hW_le_L z hz_mem
        rw [hW_eval z, hz_DR, sub_self, mul_zero, add_zero] at hWz
        rw [hf_eq z] at hfz
        linarith
      -- Check if `σ₁` or `σ₂` already lies at height `h`.
      rcases hσ₁_le.eq_or_lt with h1_eq | h1_lt
      · have hgen : toReal (L.vertex σ₁) ∈ SliceGen L r h :=
          Or.inl ⟨σ₁, by dsimp [c] at h1_eq; linarith, rfl⟩
        have hlt := hfu _ (subset_convexHull ℝ _ hgen)
        rw [hf_eq] at hlt
        change b σ₁ < u at hlt
        rw [h1_eq, mul_zero, add_zero] at hσ₁_eq
        linarith
      rcases hσ₂_ge.eq_or_lt with h2_eq | h2_gt
      · have hgen : toReal (L.vertex σ₂) ∈ SliceGen L r h :=
          Or.inl ⟨σ₂, by dsimp [c] at h2_eq; linarith, rfl⟩
        have hlt := hfu _ (subset_convexHull ℝ _ hgen)
        rw [hf_eq] at hlt
        change b σ₂ < u at hlt
        rw [← h2_eq, mul_zero, add_zero] at hσ₂_eq
        linarith
      -- Pick `σ` among active vertices with `c σ < 0` maximizing `c σ`.
      let LowFace : Finset F.ConeIdx :=
        Finset.univ.filter fun σ => b σ + tStar * c σ = M ∧ c σ < 0
      have hLow_ne : LowFace.Nonempty :=
        ⟨σ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₁, hσ₁_eq, h1_lt⟩⟩
      obtain ⟨σ, hσ_mem, hσ_max⟩ := LowFace.exists_max_image c hLow_ne
      have hσ_eq : b σ + tStar * c σ = M := (Finset.mem_filter.mp hσ_mem).2.1
      have hσ_lt : c σ < 0 := (Finset.mem_filter.mp hσ_mem).2.2
      -- Expand `L.vertex σ₂ - L.vertex σ` in the edge basis at `σ`.
      have hexp : L.vertex σ₂ - L.vertex σ
          = ∑ j : Fin d, D L (F.coneRays σ j) (L.vertex σ₂) • F.edgeStep σ j := by
        have h1 := F.expand_in_edgeBasis σ (L.vertex σ₂ - L.vertex σ)
        rw [h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [intPairing_sub_right, L.vertex_tight σ j]
        unfold D; ring
      have hW_step_le : ∀ j : Fin d, pairing W (toReal (F.edgeStep σ j)) ≤ 0 := by
        intro j
        have hstep := hW_le_L _ (L.first_step_mem σ j)
        rw [toReal_add, pairing_add_right, hW_vert σ, hσ_eq] at hstep
        linarith
      have hW_diff0 : ∑ j : Fin d, (D L (F.coneRays σ j) (L.vertex σ₂) : ℝ) *
          pairing W (toReal (F.edgeStep σ j)) = 0 := by
        have hdiff : toReal (L.vertex σ₂) - toReal (L.vertex σ)
            = ∑ j : Fin d, (D L (F.coneRays σ j) (L.vertex σ₂) : ℝ) • toReal (F.edgeStep σ j) := by
          rw [← toReal_sub, hexp, toReal_sum]
          refine Finset.sum_congr rfl fun j _ => toReal_smul _ _
        have h0 : pairing W (toReal (L.vertex σ₂) - toReal (L.vertex σ)) = 0 := by
          rw [pairing_sub_right, hW_vert σ₂, hW_vert σ, hσ₂_eq, hσ_eq, sub_self]
        rw [hdiff, pairing_sum_right] at h0
        simpa [pairing_smul_right] using h0
      have hW_active_step : ∀ j : Fin d, 0 < D L (F.coneRays σ j) (L.vertex σ₂) →
          pairing W (toReal (F.edgeStep σ j)) = 0 := by
        intro j hj
        have hterm : (D L (F.coneRays σ j) (L.vertex σ₂) : ℝ) *
            (-pairing W (toReal (F.edgeStep σ j))) = 0 := by
          have hsum_neg : ∑ l : Fin d, (D L (F.coneRays σ l) (L.vertex σ₂) : ℝ) *
              (-pairing W (toReal (F.edgeStep σ l))) = 0 := by
            simp_rw [mul_neg, Finset.sum_neg_distrib, hW_diff0, neg_zero]
          exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
            mul_nonneg (by exact_mod_cast InP.vert L σ₂ (F.coneRays σ l))
              (neg_nonneg.mpr (hW_step_le l))).mp hsum_neg j (Finset.mem_univ j)
        have hjr : (0 : ℝ) < (D L (F.coneRays σ j) (L.vertex σ₂) : ℝ) := by exact_mod_cast hj
        rcases mul_eq_zero.mp hterm with h0 | h0
        · linarith
        · linarith
      -- Find an edge step `j` active in `L.vertex σ₂ - L.vertex σ` that strictly increases `D L r`.
      have hD_diff : D L r (L.vertex σ₂) - D L r (L.vertex σ)
          = ∑ j : Fin d, D L (F.coneRays σ j) (L.vertex σ₂) * (-E F r (F.edgeStep σ j)) := by
        have hpair := congrArg (intPairing (F.ray r)) hexp
        rw [intPairing_sub_right, intPairing_sum_right] at hpair
        have hsum : ∑ j : Fin d, intPairing (F.ray r)
              (D L (F.coneRays σ j) (L.vertex σ₂) • F.edgeStep σ j)
            = ∑ j : Fin d, D L (F.coneRays σ j) (L.vertex σ₂) * E F r (F.edgeStep σ j) := by
          refine Finset.sum_congr rfl fun j _ => intPairing_smul_right _ _ _
        rw [hsum] at hpair
        have hD_eq : D L r (L.vertex σ₂) - D L r (L.vertex σ)
            = -(intPairing (F.ray r) (L.vertex σ₂) - intPairing (F.ray r) (L.vertex σ)) := by
          unfold D; ring
        rw [hD_eq, hpair, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hex_j : ∃ j : Fin d, 0 < D L (F.coneRays σ j) (L.vertex σ₂) ∧
          E F r (F.edgeStep σ j) < 0 := by
        by_contra hno; push Not at hno
        have hle0 : D L r (L.vertex σ₂) - D L r (L.vertex σ) ≤ 0 := by
          rw [hD_diff]
          refine Finset.sum_nonpos fun j _ => ?_
          have hnonneg : 0 ≤ D L (F.coneRays σ j) (L.vertex σ₂) := InP.vert L σ₂ _
          rcases hnonneg.eq_or_lt with h0 | hpos_j
          · rw [← h0, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos_j) (by linarith [hno j hpos_j])
        have hle0_r : (D L r (L.vertex σ₂) : ℝ) - (D L r (L.vertex σ) : ℝ) ≤ 0 := by
          exact_mod_cast hle0
        dsimp [c] at hσ_lt h2_gt
        linarith
      obtain ⟨j, hj_pos, hj_asc⟩ := hex_j
      let τ := F.adj σ j
      have hW_τ : b τ + tStar * c τ = M := by
        have h1 : pairing W (toReal (L.vertex τ)) = pairing W (toReal (L.vertex σ)) := by
          rw [L.vertex_adj_eq σ j, toReal_add, toReal_smul, pairing_add_right, pairing_smul_right,
            hW_active_step j hj_pos, mul_zero, add_zero]
        rw [hW_vert τ, hW_vert σ, hσ_eq] at h1
        linarith
      have hc_τ_gt : c σ < c τ := by
        have hDτ : D L r (L.vertex τ) = D L r (L.vertex σ) - L.edgeLength σ j * E F r (F.edgeStep σ j) := by
          rw [L.vertex_adj_eq σ j, D_add, E_smul]
        have hlen : 1 ≤ L.edgeLength σ j := L.edgeLength_pos σ j
        have hlt_int : D L r (L.vertex σ) < D L r (L.vertex τ) := by nlinarith
        dsimp [c]
        have : (D L r (L.vertex σ) : ℝ) < (D L r (L.vertex τ) : ℝ) := by exact_mod_cast hlt_int
        linarith
      have hc_τ_ge : 0 ≤ c τ := by
        by_contra hlt; push Not at hlt
        have hτ_mem : τ ∈ LowFace := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hW_τ, hlt⟩
        linarith [hσ_max τ hτ_mem]
      rcases hc_τ_ge.eq_or_lt with hτ0 | hτ_pos
      · have hgen : toReal (L.vertex τ) ∈ SliceGen L r h :=
          Or.inl ⟨τ, by dsimp [c] at hτ0; linarith, rfl⟩
        have hlt := hfu _ (subset_convexHull ℝ _ hgen)
        rw [hf_eq] at hlt
        change b τ < u at hlt
        rw [← hτ0, mul_zero, add_zero] at hW_τ
        linarith
      · -- Edge `[σ, τ]` strictly crosses `h`!
        have hlo : (D L r (L.vertex σ) : ℝ) < h := by dsimp [c] at hσ_lt; linarith
        have hhi : h < (D L r (L.vertex τ) : ℝ) := by dsimp [c] at hτ_pos; linarith
        set t : ℝ := (h - (D L r (L.vertex σ) : ℝ)) /
          ((D L r (L.vertex τ) : ℝ) - (D L r (L.vertex σ) : ℝ))
        let p : Fin d → ℝ := (1 - t) • toReal (L.vertex σ) + t • toReal (L.vertex τ)
        have hp_gen : p ∈ SliceGen L r h := Or.inr ⟨σ, j, hlo, hhi, rfl⟩
        have hlt := hfu p (subset_convexHull ℝ _ hp_gen)
        rw [hf_eq] at hlt
        have hcomb_c : (1 - t) * c σ + t * c τ = 0 := by
          dsimp only [t, c]
          have hne : (D L r (L.vertex τ) : ℝ) - (D L r (L.vertex σ) : ℝ) ≠ 0 := by linarith
          field_simp [hne]; ring
        have hwp : pairing w p = M := by
          dsimp only [p]
          rw [pairing_add_right, pairing_smul_right, pairing_smul_right]
          change (1 - t) * b σ + t * b τ = M
          have hbσ : b σ = M - tStar * c σ := by linarith
          have hbτ : b τ = M - tStar * c τ := by linarith
          rw [hbσ, hbτ]
          calc (1 - t) * (M - tStar * c σ) + t * (M - tStar * c τ)
              = M - tStar * ((1 - t) * c σ + t * c τ) := by ring
            _ = M := by rw [hcomb_c, mul_zero, sub_zero]
        linarith

/-! ### 2. Parallel Opposite Facets of Width 2 (`ParallelSlab2`) & Lemma `middlecone` -/

/-- A smooth polytope `P` having parallel opposite facets `r0, r1` of lattice width `2`. -/
structure ParallelSlab2 {d : ℕ} {F : SmoothFanD d} (P : SmoothPolytopeD F) where
  r0 : F.RayIdx
  r1 : F.RayIdx
  hopp : F.ray r1 = -F.ray r0
  hwidth : P.h r0 + P.h r1 = 2

namespace ParallelSlab2

variable {d : ℕ} {F : SmoothFanD d} {P : SmoothPolytopeD F}

lemma r0_ne_r1 (S : ParallelSlab2 P) : S.r0 ≠ S.r1 := by
  intro h
  obtain ⟨σ, j, hj⟩ := F.ray_in_cone S.r0
  have hp := F.intPairing_coneRay_edgeStep σ j j
  simp only [ite_true, hj] at hp
  have hneg : intPairing (F.ray S.r0) (F.edgeStep σ j)
      = -intPairing (F.ray S.r0) (F.edgeStep σ j) := by
    conv_lhs => rw [h, S.hopp]
    exact intPairing_neg_left' (F.ray S.r0) (F.edgeStep σ j)
  omega

lemma no_cone_both (S : ParallelSlab2 P) (σ : F.ConeIdx) (j l : Fin d)
    (hj : F.coneRays σ j = S.r0) (hl : F.coneRays σ l = S.r1) : False := by
  have hjl : l ≠ j := fun e => S.r0_ne_r1 (hj.symm.trans (e ▸ hl))
  have h1 := F.intPairing_coneRay_edgeStep σ j j
  have h2 := F.intPairing_coneRay_edgeStep σ l j
  simp only [ite_true, hj] at h1
  simp only [ite_eq_right hjl, hl, S.hopp, intPairing_neg_left'] at h2
  omega

lemma D_add_opp (S : ParallelSlab2 P) (L : SmoothPolytopeD F) (p : Fin d → ℤ) :
    D L S.r0 p + D L S.r1 p = L.h S.r0 + L.h S.r1 := by
  unfold D
  rw [S.hopp, intPairing_neg_left']
  ring

lemma DR_add_opp (S : ParallelSlab2 P) (L : SmoothPolytopeD F) (x : Fin d → ℝ) :
    DR L S.r0 x + DR L S.r1 x = (L.h S.r0 : ℝ) + (L.h S.r1 : ℝ) := by
  unfold DR
  rw [S.hopp, toReal_neg, pairing_neg_left']
  ring

lemma D_P_add_opp (S : ParallelSlab2 P) (p : Fin d → ℤ) :
    D P S.r0 p + D P S.r1 p = 2 := by
  rw [S.D_add_opp P p, S.hwidth]

lemma DR_P_add_opp (S : ParallelSlab2 P) (x : Fin d → ℝ) :
    DR P S.r0 x + DR P S.r1 x = 2 := by
  rw [S.DR_add_opp P x]
  exact_mod_cast S.hwidth

lemma width_pos (S : ParallelSlab2 P) (L : SmoothPolytopeD F) :
    1 ≤ L.h S.r0 + L.h S.r1 := by
  obtain ⟨σ, j, hj⟩ := F.ray_in_cone S.r0
  have hlen : 1 ≤ L.edgeLength σ j := L.edgeLength_pos σ j
  have h0 : D L S.r0 (L.vertex (F.adj σ j)) = L.edgeLength σ j := by
    unfold SmoothPolytopeD.edgeLength D; rw [hj]
  have h1 : 0 ≤ D L S.r1 (L.vertex (F.adj σ j)) := InP.vert L (F.adj σ j) S.r1
  linarith [S.D_add_opp L (L.vertex (F.adj σ j))]

lemma D_P_bounds (S : ParallelSlab2 P) {p : Fin d → ℤ} (hp : InP P p) :
    0 ≤ D P S.r0 p ∧ D P S.r0 p ≤ 2 := by
  have h0 := hp S.r0
  have h1 := hp S.r1
  have hsum := S.D_P_add_opp p
  omega

lemma vertex_height_cases (S : ParallelSlab2 P) (σ : F.ConeIdx) :
    D P S.r0 (P.vertex σ) = 0 ∨ D P S.r0 (P.vertex σ) = 1 ∨ D P S.r0 (P.vertex σ) = 2 := by
  have ⟨h0, h2⟩ := S.D_P_bounds (InP.vert P σ)
  omega

lemma vertex_height_zero_iff (S : ParallelSlab2 P) (σ : F.ConeIdx) :
    D P S.r0 (P.vertex σ) = 0 ↔ ∃ j : Fin d, F.coneRays σ j = S.r0 := by
  constructor
  · intro h
    by_contra hno; push Not at hno
    exact (sub_pos.mpr (P.vertex_strict σ S.r0 hno)).ne' h
  · rintro ⟨j, hj⟩; rw [← hj]; exact D_tight P σ j

lemma vertex_height_two_iff (S : ParallelSlab2 P) (σ : F.ConeIdx) :
    D P S.r0 (P.vertex σ) = 2 ↔ ∃ j : Fin d, F.coneRays σ j = S.r1 := by
  have hiff : D P S.r0 (P.vertex σ) = 2 ↔ D P S.r1 (P.vertex σ) = 0 := by
    have := S.D_P_add_opp (P.vertex σ); omega
  rw [hiff]
  constructor
  · intro h
    by_contra hno; push Not at hno
    exact (sub_pos.mpr (P.vertex_strict σ S.r1 hno)).ne' h
  · rintro ⟨j, hj⟩; rw [← hj]; exact D_tight P σ j

lemma vertex_height_one_iff (S : ParallelSlab2 P) (σ : F.ConeIdx) :
    D P S.r0 (P.vertex σ) = 1 ↔
      (∀ j : Fin d, F.coneRays σ j ≠ S.r0) ∧ (∀ j : Fin d, F.coneRays σ j ≠ S.r1) := by
  constructor
  · intro h
    constructor
    · intro j hj; have := (S.vertex_height_zero_iff σ).mpr ⟨j, hj⟩; omega
    · intro j hj; have := (S.vertex_height_two_iff σ).mpr ⟨j, hj⟩; omega
  · rintro ⟨h0, h1⟩
    rcases S.vertex_height_cases σ with h | h | h
    · obtain ⟨j, hj⟩ := (S.vertex_height_zero_iff σ).mp h; exact (h0 j hj).elim
    · exact h
    · obtain ⟨j, hj⟩ := (S.vertex_height_two_iff σ).mp h; exact (h1 j hj).elim

/-- On a width-2 parallel slab, every primitive edge step changes `u = D P r0` by `-1, 0,` or `+1`. -/
lemma edgeStep_height_change (S : ParallelSlab2 P) (σ : F.ConeIdx) (j : Fin d) :
    E F S.r0 (F.edgeStep σ j) = -1 ∨ E F S.r0 (F.edgeStep σ j) = 0 ∨
    E F S.r0 (F.edgeStep σ j) = 1 := by
  rcases S.vertex_height_cases σ with h0 | h1 | h2
  · obtain ⟨l, hl⟩ := (S.vertex_height_zero_iff σ).mp h0
    have hp : E F S.r0 (F.edgeStep σ j) = if l = j then -1 else 0 := by
      unfold E; rw [← hl]; exact F.intPairing_coneRay_edgeStep σ l j
    rw [hp]; split_ifs <;> simp
  · have ⟨hlo, hhi⟩ := S.D_P_bounds (InP.step P σ j)
    rw [D_add, h1] at hlo hhi
    omega
  · obtain ⟨l, hl⟩ := (S.vertex_height_two_iff σ).mp h2
    have hp : E F S.r1 (F.edgeStep σ j) = if l = j then -1 else 0 := by
      unfold E; rw [← hl]; exact F.intPairing_coneRay_edgeStep σ l j
    have hop : E F S.r0 (F.edgeStep σ j) = -E F S.r1 (F.edgeStep σ j) := by
      unfold E; rw [S.hopp, intPairing_neg_left']; ring
    rw [hop, hp]; split_ifs <;> simp

lemma edge_crossing_params (S : ParallelSlab2 P) (σ : F.ConeIdx) (j : Fin d)
    (h0 : D P S.r0 (P.vertex σ) = 0) (h2 : D P S.r0 (P.vertex (F.adj σ j)) = 2) :
    F.coneRays σ j = S.r0 ∧ E F S.r0 (F.edgeStep σ j) = -1 ∧ P.edgeLength σ j = 2 := by
  have hstep : D P S.r0 (P.vertex (F.adj σ j))
      = D P S.r0 (P.vertex σ) - P.edgeLength σ j * E F S.r0 (F.edgeStep σ j) := by
    rw [P.vertex_adj_eq σ j, D_add, E_smul]
  rw [h0, h2] at hstep
  have hlen : 1 ≤ P.edgeLength σ j := P.edgeLength_pos σ j
  have hE : E F S.r0 (F.edgeStep σ j) = -1 := by
    rcases S.edgeStep_height_change σ j with h | h | h
    · exact h
    · rw [h] at hstep; omega
    · rw [h] at hstep; omega
  have hlen2 : P.edgeLength σ j = 2 := by rw [hE] at hstep; omega
  obtain ⟨l, hl⟩ := (S.vertex_height_zero_iff σ).mp h0
  have hlj : l = j := by
    have hp := F.intPairing_coneRay_edgeStep σ l j
    rw [hl] at hp
    change E F S.r0 (F.edgeStep σ j) = if l = j then -1 else 0 at hp
    rw [hE] at hp
    by_contra hne
    simp [hne] at hp
  exact ⟨hlj ▸ hl, hE, hlen2⟩

/-- Lattice vertices of the middle section `P₁ = slice P S.r0 1`: ambient vertices at height `1`,
    and midpoints `P.vertex σ + F.edgeStep σ j` of `[0, 2]` edges. -/
def MiddleVertSet (S : ParallelSlab2 P) : Set (Fin d → ℤ) :=
  { v | (∃ σ : F.ConeIdx, D P S.r0 (P.vertex σ) = 1 ∧ v = P.vertex σ) ∨
        (∃ (σ : F.ConeIdx) (j : Fin d),
          D P S.r0 (P.vertex σ) = 0 ∧ D P S.r0 (P.vertex (F.adj σ j)) = 2 ∧
          v = P.vertex σ + F.edgeStep σ j) }

lemma middleVertSet_finite (S : ParallelSlab2 P) : (MiddleVertSet S).Finite := by
  let S1 : Set (Fin d → ℤ) := Set.range (fun σ : F.ConeIdx => P.vertex σ)
  let S2 : Set (Fin d → ℤ) := Set.range (fun p : F.ConeIdx × Fin d =>
    P.vertex p.1 + F.edgeStep p.1 p.2)
  refine ((Set.finite_range _).union (Set.finite_range _)).subset (s := S1 ∪ S2) ?_
  rintro v (⟨σ, _, rfl⟩ | ⟨σ, j, _, _, rfl⟩)
  · exact Or.inl ⟨σ, rfl⟩
  · exact Or.inr ⟨(σ, j), rfl⟩

lemma middleVertSet_mem_slice (S : ParallelSlab2 P) {v : Fin d → ℤ} (hv : v ∈ MiddleVertSet S) :
    toReal v ∈ slice P S.r0 1 := by
  rw [mem_slice_iff_DR, DR_toReal]
  rcases hv with ⟨σ, h1, rfl⟩ | ⟨σ, j, h0, h2, rfl⟩
  · exact ⟨P.vertex_mem σ, by exact_mod_cast h1⟩
  · obtain ⟨_, hE, _⟩ := S.edge_crossing_params σ j h0 h2
    refine ⟨P.first_step_mem σ j, ?_⟩
    rw [D_add, h0, hE]
    norm_num

lemma sliceGen_one_eq_toReal_middleVertSet (S : ParallelSlab2 P) :
    SliceGen P S.r0 1 = toReal '' MiddleVertSet S := by
  ext x
  constructor
  · rintro (⟨σ, h1, rfl⟩ | ⟨σ, j, hlo, hhi, rfl⟩)
    · have h1i : D P S.r0 (P.vertex σ) = 1 := by exact_mod_cast h1
      exact ⟨P.vertex σ, Or.inl ⟨σ, h1i, rfl⟩, rfl⟩
    · have hloi : D P S.r0 (P.vertex σ) < 1 := by exact_mod_cast hlo
      have hhii : 1 < D P S.r0 (P.vertex (F.adj σ j)) := by exact_mod_cast hhi
      have h0 : D P S.r0 (P.vertex σ) = 0 := by
        rcases S.vertex_height_cases σ with h | h | h <;> omega
      have h2 : D P S.r0 (P.vertex (F.adj σ j)) = 2 := by
        rcases S.vertex_height_cases (F.adj σ j) with h | h | h <;> omega
      obtain ⟨_, _, hlen⟩ := S.edge_crossing_params σ j h0 h2
      refine ⟨P.vertex σ + F.edgeStep σ j, Or.inr ⟨σ, j, h0, h2, rfl⟩, ?_⟩
      rw [h0, h2, P.vertex_adj_eq σ j, hlen, toReal_add, toReal_add, toReal_smul]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_zero, Int.cast_ofNat]
      ring
  · rintro ⟨v, (⟨σ, h1, rfl⟩ | ⟨σ, j, h0, h2, rfl⟩), rfl⟩
    · exact Or.inl ⟨σ, by exact_mod_cast h1, rfl⟩
    · obtain ⟨_, _, hlen⟩ := S.edge_crossing_params σ j h0 h2
      refine Or.inr ⟨σ, j, by rw [h0]; norm_num, by rw [h2]; norm_num, ?_⟩
      rw [h0, h2, P.vertex_adj_eq σ j, hlen, toReal_add, toReal_add, toReal_smul]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_zero, Int.cast_ofNat]
      ring

/-- **Lemma `middlecone` (Part 1 — integrality of the middle section):**
    `P₁ = slice P S.r0 1` is the convex hull of the finite set of lattice points `MiddleVertSet S`. -/
theorem middle_section_integral (S : ParallelSlab2 P) :
    slice P S.r0 1 = convexHull ℝ (toReal '' MiddleVertSet S) := by
  rw [slice_eq_convexHull_verts_and_edges P S.r0 1, S.sliceGen_one_eq_toReal_middleVertSet]

lemma middle_section_isCompact (S : ParallelSlab2 P) : IsCompact (slice P S.r0 1) := by
  rw [S.middle_section_integral]
  exact ((S.middleVertSet_finite).image toReal).isCompact_convexHull (𝕜 := ℝ)

lemma middle_section_nonempty (S : ParallelSlab2 P) : (slice P S.r0 1).Nonempty := by
  obtain ⟨σ, j, hj⟩ := F.ray_in_cone S.r0
  refine ⟨toReal (P.vertex σ + F.edgeStep σ j), ?_⟩
  rw [mem_slice_iff_DR, DR_toReal, D_add]
  have h0 : D P S.r0 (P.vertex σ) = 0 := (S.vertex_height_zero_iff σ).mpr ⟨j, hj⟩
  have hE : E F S.r0 (F.edgeStep σ j) = -1 := by
    unfold E; rw [← hj]; simpa using F.intPairing_coneRay_edgeStep σ j j
  refine ⟨P.first_step_mem σ j, ?_⟩
  rw [h0, hE]; norm_num

/-- Nonnegative equal-sum matching via outer product `α_i * β_j / total`. -/
private lemma equal_sum_bilinear_decomp {d : ℕ} (A B : Finset (Fin d))
    (α β : Fin d → ℝ) (hα : ∀ i ∈ A, 0 ≤ α i) (hβ : ∀ j ∈ B, 0 ≤ β j)
    (heq : ∑ i ∈ A, α i = ∑ j ∈ B, β j) :
    ∃ w : Fin d → Fin d → ℝ,
      (∀ i ∈ A, ∀ j ∈ B, 0 ≤ w i j) ∧
      (∀ i ∈ A, ∑ j ∈ B, w i j = α i) ∧
      (∀ j ∈ B, ∑ i ∈ A, w i j = β j) := by
  set T : ℝ := ∑ i ∈ A, α i
  have hT0 : 0 ≤ T := Finset.sum_nonneg hα
  rcases hT0.eq_or_lt with h0 | hpos
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => le_rfl, fun i hi => ?_, fun j hj => ?_⟩
    · simp [(Finset.sum_eq_zero_iff_of_nonneg hα).mp h0.symm i hi]
    · simp [(Finset.sum_eq_zero_iff_of_nonneg hβ).mp (heq.symm.trans h0.symm) j hj]
  · refine ⟨fun i j => α i * β j / T, fun i hi j hj => div_nonneg (mul_nonneg (hα i hi) (hβ j hj)) hT0,
      fun i hi => ?_, fun j hj => ?_⟩
    · calc ∑ j ∈ B, α i * β j / T
          = α i * (∑ j ∈ B, β j) / T := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = α i * T / T := by rw [← heq]
        _ = α i := mul_div_cancel_right₀ _ (ne_of_gt hpos)
    · calc ∑ i ∈ A, α i * β j / T
          = (∑ i ∈ A, α i) * β j / T := by
            rw [← Finset.sum_div, ← Finset.sum_mul]
        _ = T * β j / T := rfl
        _ = β j := mul_div_cancel_left₀ _ (ne_of_gt hpos)

/-- Direct extreme-ray lattice-step lemma: if `toReal v + ε • toReal e ∈ slice P S.r0 1` for some
    `ε > 0`, `e` has coordinate `1` on some `l0` in the edge basis at `σ`, and every `u ∈ MiddleVertSet S`
    with `u - v` contributing to `e` must be a nonnegative multiple of `e` (expressed via vanishing of
    a linear functional `φ ≥ 0` on `slice P S.r0 1 - v` that vanishes on `e` and whose zero set in
    `slice P S.r0 1 - v` lies in `ℝ_{\ge 0} • e`), then `toReal (v + e) ∈ slice P S.r0 1`. -/
private lemma step_mem_middle_of_exposed (S : ParallelSlab2 P)
    (v : Fin d → ℤ) (hv : toReal v ∈ slice P S.r0 1)
    (σ : F.ConeIdx) (e : Fin d → ℤ)
    (he_small : ∃ ε : ℝ, 0 < ε ∧ toReal v + ε • toReal e ∈ slice P S.r0 1)
    (l0 : Fin d) (hl0 : -E F (F.coneRays σ l0) e = 1)
    (φ : (Fin d → ℝ) → ℝ)
    (hφ_add : ∀ x y, φ (x + y) = φ x + φ y)
    (hφ_smul : ∀ (a : ℝ) x, φ (a • x) = a * φ x)
    (hφ_nonneg : ∀ u ∈ MiddleVertSet S, 0 ≤ φ (toReal u - toReal v))
    (hφ_e0 : φ (toReal e) = 0)
    (hφ_zero_ray : ∀ u ∈ MiddleVertSet S, φ (toReal u - toReal v) = 0 →
      ∃ c : ℝ, 0 ≤ c ∧ toReal u - toReal v = c • toReal e) :
    toReal (v + e) ∈ slice P S.r0 1 := by
  classical
  obtain ⟨ε, hε_pos, hε_mem⟩ := he_small
  rw [S.middle_section_integral] at hε_mem
  obtain ⟨s, w, hs_sub, hw0, hw1, hxeq⟩ :=
    (mem_convexHull_finite_iff ((S.middleVertSet_finite).image toReal)).mp hε_mem
  -- Rewrite `ε • toReal e = ∑ y ∈ s, w y • (y - toReal v)`.
  have hdiff : ε • toReal e = ∑ y ∈ s, w y • (y - toReal v) := by
    have h1 : ∑ y ∈ s, w y • (y - toReal v) = (∑ y ∈ s, w y • y) - (∑ y ∈ s, w y) • toReal v := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [h1, hxeq, hw1, one_smul]
    abel
  have hφ_sum : ∀ (t : Finset (Fin d → ℝ)) (f : (Fin d → ℝ) → Fin d → ℝ),
      φ (∑ y ∈ t, f y) = ∑ y ∈ t, φ (f y) := by
    intro t f
    induction t using Finset.induction_on with
    | empty =>
      have h0 : φ 0 = 0 := by
        have := hφ_smul 0 (0 : Fin d → ℝ); simpa using this
      simp [h0]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, hφ_add, ih, Finset.sum_insert ha]
  have hsum0 : ∑ y ∈ s, w y * φ (y - toReal v) = 0 := by
    have h := congrArg φ hdiff
    rw [hφ_smul, hφ_e0, mul_zero, hφ_sum] at h
    simpa [hφ_smul] using h.symm
  -- Find some `y ∈ s` with `w y > 0` and `y - toReal v ≠ 0` (since `ε • toReal e ≠ 0`).
  have he_ne0 : toReal e ≠ 0 := by
    intro h0
    have hp := congrArg (pairing (toReal (F.ray (F.coneRays σ l0)))) h0
    rw [pairing_toReal] at hp
    have hzero : pairing (toReal (F.ray (F.coneRays σ l0))) 0 = 0 := by
      simp [pairing]
    rw [hzero] at hp
    have : E F (F.coneRays σ l0) e = 0 := by unfold E; exact_mod_cast hp
    omega
  have hex_y : ∃ y ∈ s, 0 < w y ∧ y - toReal v ≠ 0 := by
    by_contra hno; push Not at hno
    have hzero : ε • toReal e = 0 := by
      rw [hdiff]
      refine Finset.sum_eq_zero fun y hy => ?_
      rcases (hw0 y hy).eq_or_lt with hwy0 | hwy_pos
      · rw [← hwy0, zero_smul]
      · rw [hno y hy hwy_pos, smul_zero]
    exact he_ne0 ((smul_eq_zero.mp hzero).resolve_left (ne_of_gt hε_pos))
  obtain ⟨y, hys, hwy_pos, hy_ne⟩ := hex_y
  obtain ⟨u, huM, rfl⟩ := hs_sub hys
  have hterm0 : w (toReal u) * φ (toReal u - toReal v) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun z hz => ?_).mp hsum0 (toReal u) hys
    obtain ⟨u', hu'M, rfl⟩ := hs_sub hz
    exact mul_nonneg (hw0 _ hz) (hφ_nonneg u' hu'M)
  have hφu0 : φ (toReal u - toReal v) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwy_pos)
  obtain ⟨c, hc0, hu_eq⟩ := hφ_zero_ray u huM hφu0
  have hc_pos : 0 < c := by
    rcases hc0.eq_or_lt with rfl | hpos
    · rw [zero_smul] at hu_eq; exact (hy_ne hu_eq).elim
    · exact hpos
  -- Compute `c` as an integer by pairing with `-F.ray (F.coneRays σ l0)`!
  have hc_int : c = ((-intPairing (F.ray (F.coneRays σ l0)) (u - v) : ℤ) : ℝ) := by
    have hp := congrArg (fun x => -pairing (toReal (F.ray (F.coneRays σ l0))) x) hu_eq
    rw [← toReal_sub, pairing_toReal, pairing_smul_right, pairing_toReal] at hp
    have hE1 : -(intPairing (F.ray (F.coneRays σ l0)) e : ℝ) = 1 := by
      unfold E at hl0; exact_mod_cast hl0
    push_cast
    nlinarith
  let k : ℤ := -intPairing (F.ray (F.coneRays σ l0)) (u - v)
  have hk_pos : 1 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) := by rw [← hc_int]; exact hc_pos
    have : 0 < k := by exact_mod_cast this
    omega
  have hk_r : (1 : ℝ) ≤ c := by rw [hc_int]; exact_mod_cast hk_pos
  -- Convex combination `(1 - 1/c) • toReal v + (1/c) • toReal u = toReal (v + e)`!
  have hcomb : toReal (v + e) = (1 - c⁻¹) • toReal v + c⁻¹ • toReal u := by
    have hne : c ≠ 0 := ne_of_gt hc_pos
    have h1 : toReal u = toReal v + c • toReal e := eq_add_of_sub_eq' hu_eq
    rw [toReal_add, h1]
    ext idx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hne]; ring
  rw [hcomb]
  exact slice_convex P S.r0 1 hv (S.middleVertSet_mem_slice huM)
    (by have : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_r; linarith)
    (inv_nonneg.mpr (le_of_lt hc_pos)) (by ring)

/-- **Lemma `middlecone` at a direct edge crossing `v = P.vertex σ + F.edgeStep σ j0`:**
    The primitive extreme steps in `P₁` are `{F.edgeStep σ l | l ≠ j0}`. Each stays in `P₁`,
    increases every vanishing ambient slack by `0` or `1`, and their nonnegative cone contains
    `P₁ - v`. -/
theorem middlecone_direct_crossing (S : ParallelSlab2 P) (σ : F.ConeIdx) (j0 : Fin d)
    (h0 : D P S.r0 (P.vertex σ) = 0) (h2 : D P S.r0 (P.vertex (F.adj σ j0)) = 2) :
    let v : Fin d → ℤ := P.vertex σ + F.edgeStep σ j0
    (∀ l : Fin d, l ≠ j0 →
      E F S.r0 (F.edgeStep σ l) = 0 ∧
      toReal (v + F.edgeStep σ l) ∈ slice P S.r0 1 ∧
      ∀ r : F.RayIdx, D P r v = 0 → D P r (v + F.edgeStep σ l) ≤ 1) ∧
    (∀ x ∈ slice P S.r0 1,
      x - toReal v = ∑ l ∈ Finset.univ.erase j0,
        DR P (F.coneRays σ l) x • toReal (F.edgeStep σ l)) := by
  classical
  intro v
  obtain ⟨hj0_r0, hE_j0, hlen2⟩ := S.edge_crossing_params σ j0 h0 h2
  have hv_mem : toReal v ∈ slice P S.r0 1 := S.middleVertSet_mem_slice (Or.inr ⟨σ, j0, h0, h2, rfl⟩)
  -- Vanishing ambient facets at `v` are precisely `{F.coneRays σ l | l ≠ j0}`.
  have htight_iff : ∀ r : F.RayIdx, D P r v = 0 ↔ ∃ l : Fin d, l ≠ j0 ∧ F.coneRays σ l = r := by
    intro r
    constructor
    · intro hr0
      have hmid : 2 * D P r v = D P r (P.vertex σ) + D P r (P.vertex (F.adj σ j0)) := by
        rw [P.vertex_adj_eq σ j0, hlen2]; simp only [v, D_add, E_smul]; ring
      have hσ_ge : 0 ≤ D P r (P.vertex σ) := InP.vert P σ r
      have hτ_ge : 0 ≤ D P r (P.vertex (F.adj σ j0)) := InP.vert P (F.adj σ j0) r
      have hσ0 : D P r (P.vertex σ) = 0 := by omega
      have hτ0 : D P r (P.vertex (F.adj σ j0)) = 0 := by omega
      have hex : ∃ l : Fin d, F.coneRays σ l = r := by
        by_contra hno; push Not at hno
        exact (sub_pos.mpr (P.vertex_strict σ r hno)).ne' hσ0
      obtain ⟨l, rfl⟩ := hex
      have hne : l ≠ j0 := by
        rintro rfl
        exact (sub_pos.mpr (P.vertex_strict (F.adj σ l) (F.coneRays σ l) (F.adj_not_mem σ l))).ne' hτ0
      exact ⟨l, hne, rfl⟩
    · rintro ⟨l, hne, rfl⟩
      dsimp only [v]
      rw [D_add, D_tight]
      have hE : E F (F.coneRays σ l) (F.edgeStep σ j0) = 0 := by
        unfold E; rw [F.intPairing_coneRay_edgeStep σ l j0, ite_eq_right hne]
      omega
  -- Expansion of `x - toReal v` for any `x ∈ slice P S.r0 1`.
  have hexpand : ∀ x ∈ slice P S.r0 1,
      x - toReal v = ∑ l ∈ Finset.univ.erase j0,
        DR P (F.coneRays σ l) x • toReal (F.edgeStep σ l) := by
    intro x hx
    have h := F.expand_real_in_edgeBasis σ (x - toReal v)
    have hcoeff : ∀ l : Fin d,
        -pairing (toReal (F.ray (F.coneRays σ l))) (x - toReal v)
          = if l = j0 then 0 else DR P (F.coneRays σ l) x := by
      intro l
      rw [pairing_sub_right, pairing_toReal]
      by_cases hlj : l = j0
      · subst hlj
        rw [ite_eq_left rfl]
        have hx1 : DR P (F.coneRays σ l) x = 1 := by rw [hj0_r0]; exact (mem_slice_iff_DR.mp hx).2
        have hv1 : D P (F.coneRays σ l) v = 1 := by
          dsimp only [v]; rw [D_add, D_tight]
          have hE : E F (F.coneRays σ l) (F.edgeStep σ l) = -1 := by
            unfold E; simp [F.intPairing_coneRay_edgeStep]
          omega
        unfold DR at hx1; unfold D at hv1
        have hv1r : (P.h (F.coneRays σ l) : ℝ) - (intPairing (F.ray (F.coneRays σ l)) v : ℝ) = 1 := by
          exact_mod_cast hv1
        linarith
      · rw [ite_eq_right hlj]
        have hv0 : D P (F.coneRays σ l) v = 0 := (htight_iff _).mpr ⟨l, hlj, rfl⟩
        unfold D at hv0; unfold DR
        have hv0r : (intPairing (F.ray (F.coneRays σ l)) v : ℝ) = (P.h (F.coneRays σ l) : ℝ) := by
          have : intPairing (F.ray (F.coneRays σ l)) v = P.h (F.coneRays σ l) := by omega
          exact_mod_cast this
        linarith
    rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    rw [hcoeff j0, ite_eq_left rfl, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hcoeff l, ite_eq_right (Finset.mem_erase.mp hl).1]
  refine ⟨fun l hlj => ?_, hexpand⟩
  have hE0 : E F S.r0 (F.edgeStep σ l) = 0 := by
    unfold E; rw [← hj0_r0, F.intPairing_coneRay_edgeStep σ j0 l, ite_eq_right hlj.symm]
  -- Small positive step along `F.edgeStep σ l` stays in `slice P S.r0 1`.
  have hsmall : ∃ ε : ℝ, 0 < ε ∧ toReal v + ε • toReal (F.edgeStep σ l) ∈ slice P S.r0 1 := by
    let NonTight : Finset F.RayIdx := Finset.univ.filter fun r => 0 < D P r v
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ NonTight,
        ε * (E F r (F.edgeStep σ l) : ℝ) ≤ (D P r v : ℝ) := by
      by_cases hne : NonTight.Nonempty
      · let bound : F.RayIdx → ℝ := fun r => (D P r v : ℝ) / (|(E F r (F.edgeStep σ l) : ℝ)| + 1)
        obtain ⟨r0', hr0'_mem, hr0'_min⟩ := NonTight.exists_min_image bound hne
        have hr0'_pos : 0 < D P r0' v := (Finset.mem_filter.mp hr0'_mem).2
        have hb_pos : 0 < bound r0' :=
          div_pos (by exact_mod_cast hr0'_pos) (by positivity)
        refine ⟨bound r0', hb_pos, fun r hr => ?_⟩
        have hle := hr0'_min r hr
        dsimp [bound] at hle
        have hden : 0 < |(E F r (F.edgeStep σ l) : ℝ)| + 1 := by positivity
        have hmul := (le_div_iff₀ hden).mp hle
        have habs := le_abs_self (E F r (F.edgeStep σ l) : ℝ)
        nlinarith
      · exact ⟨1, zero_lt_one, fun r hr => (hne ⟨r, hr⟩).elim⟩
    obtain ⟨ε, hε_pos, hε_bd⟩ := hε_ex
    refine ⟨ε, hε_pos, mem_slice_iff_DR.mpr ⟨?_, ?_⟩⟩
    · rw [mem_toSet_iff_DR]
      intro r
      have hDR : DR P r (toReal v + ε • toReal (F.edgeStep σ l))
          = (D P r v : ℝ) - ε * (E F r (F.edgeStep σ l) : ℝ) := by
        unfold DR E
        rw [pairing_add_right, pairing_smul_right, pairing_toReal, pairing_toReal]
        unfold D; push_cast; ring
      rw [hDR]
      have hDr0 : 0 ≤ D P r v := inP_iff.mpr hv_mem.1 r
      rcases hDr0.eq_or_lt with h0' | hpos'
      · obtain ⟨l', _, rfl⟩ := (htight_iff r).mp h0'.symm
        have hE' : E F (F.coneRays σ l') (F.edgeStep σ l) = if l' = l then -1 else 0 :=
          F.intPairing_coneRay_edgeStep σ l' l
        rw [← h0', hE']
        split_ifs
        · simp; linarith
        · simp
      · have hrN : r ∈ NonTight := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos'⟩
        linarith [hε_bd r hrN]
    · unfold DR
      rw [pairing_add_right, pairing_smul_right, pairing_toReal, pairing_toReal]
      have hE0' : intPairing (F.ray S.r0) (F.edgeStep σ l) = 0 := hE0
      rw [hE0', Int.cast_zero, mul_zero, add_zero]
      have hv1 := (mem_slice_iff_DR.mp hv_mem).2
      unfold DR at hv1; rw [pairing_toReal] at hv1; exact hv1
  -- Apply `step_mem_middle_of_exposed` with `φ x = ∑ l' ∈ (univ.erase j0).erase l, -⟨ray l', x⟩`.
  let φ : (Fin d → ℝ) → ℝ := fun x =>
    ∑ l' ∈ (Finset.univ.erase j0).erase l, -pairing (toReal (F.ray (F.coneRays σ l'))) x
  have hmem : toReal (v + F.edgeStep σ l) ∈ slice P S.r0 1 := by
    refine S.step_mem_middle_of_exposed v hv_mem σ (F.edgeStep σ l) hsmall l ?_ φ ?_ ?_ ?_ ?_ ?_
    · unfold E; simp [F.intPairing_coneRay_edgeStep]
    · intro x y; dsimp [φ]; simp_rw [pairing_add_right, neg_add, Finset.sum_add_distrib]
    · intro a x; dsimp [φ]; simp_rw [pairing_smul_right, ← mul_neg, ← Finset.mul_sum]
    · intro u huM
      dsimp [φ]
      refine Finset.sum_nonneg fun l' hl' => ?_
      have hl'j0 : l' ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl').2).1
      have hv0 : D P (F.coneRays σ l') v = 0 := (htight_iff _).mpr ⟨l', hl'j0, rfl⟩
      have hu0 : 0 ≤ D P (F.coneRays σ l') u := inP_iff.mpr (S.middleVertSet_mem_slice huM).1 _
      rw [← toReal_sub, pairing_toReal, intPairing_sub_right]
      unfold D at hv0 hu0
      have : 0 ≤ -(intPairing (F.ray (F.coneRays σ l')) u - intPairing (F.ray (F.coneRays σ l')) v) := by omega
      exact_mod_cast this
    · dsimp [φ]
      refine Finset.sum_eq_zero fun l' hl' => ?_
      have hl'l : l' ≠ l := (Finset.mem_erase.mp hl').1
      rw [pairing_toReal, F.intPairing_coneRay_edgeStep σ l' l, ite_eq_right hl'l]; simp
    · intro u huM hφ0
      have hu_slice := S.middleVertSet_mem_slice huM
      have hexp_u := hexpand (toReal u) hu_slice
      have hterm0 : ∀ l' ∈ (Finset.univ.erase j0).erase l, DR P (F.coneRays σ l') (toReal u) = 0 := by
        intro l' hl'
        have hl'j0 : l' ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl').2).1
        have hv0 : D P (F.coneRays σ l') v = 0 := (htight_iff _).mpr ⟨l', hl'j0, rfl⟩
        have h0_eq : -pairing (toReal (F.ray (F.coneRays σ l'))) (toReal u - toReal v) = 0 := by
          refine (Finset.sum_eq_zero_iff_of_nonneg fun m hm => ?_).mp hφ0 l' hl'
          have hmj0 : m ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          have hvm0 : D P (F.coneRays σ m) v = 0 := (htight_iff _).mpr ⟨m, hmj0, rfl⟩
          have hum0 : 0 ≤ D P (F.coneRays σ m) u := inP_iff.mpr hu_slice.1 _
          rw [← toReal_sub, pairing_toReal, intPairing_sub_right]
          unfold D at hvm0 hum0
          have : 0 ≤ -(intPairing (F.ray (F.coneRays σ m)) u - intPairing (F.ray (F.coneRays σ m)) v) := by omega
          exact_mod_cast this
        rw [DR_toReal]
        rw [← toReal_sub, pairing_toReal, intPairing_sub_right] at h0_eq
        unfold D at hv0 ⊢
        have hv0r : (intPairing (F.ray (F.coneRays σ l')) v : ℝ) = (P.h (F.coneRays σ l') : ℝ) := by
          have : intPairing (F.ray (F.coneRays σ l')) v = P.h (F.coneRays σ l') := by omega
          exact_mod_cast this
        push_cast at h0_eq ⊢; linarith
      refine ⟨DR P (F.coneRays σ l) (toReal u), mem_toSet_iff_DR.mp hu_slice.1 _, ?_⟩
      rw [hexp_u, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)]
      have hrest : ∑ l' ∈ (Finset.univ.erase j0).erase l,
          DR P (F.coneRays σ l') (toReal u) • toReal (F.edgeStep σ l') = 0 :=
        Finset.sum_eq_zero fun l' hl' => by rw [hterm0 l' hl', zero_smul]
      rw [hrest, add_zero]
  refine ⟨hE0, hmem, fun r hr0 => ?_⟩
  obtain ⟨l', _, rfl⟩ := (htight_iff r).mp hr0
  rw [D_add, hr0]
  have hE' : E F (F.coneRays σ l') (F.edgeStep σ l) = if l' = l then -1 else 0 :=
    F.intPairing_coneRay_edgeStep σ l' l
  rw [hE']; split_ifs <;> omega

/-- **Lemma `middlecone` at an ambient middle vertex `v = P.vertex σ` (`D P r0 v = 1`):**
    Let `Desc = {i | E F r0 e_i = 1}`, `Asc = {j | E F r0 e_j = -1}`, `Horiz = {k | E F r0 e_k = 0}`.
    Then `Desc` and `Asc` are nonempty, every `e_i + e_j` (`i ∈ Desc, j ∈ Asc`) and every `e_k`
    (`k ∈ Horiz`) keeps `v + step ∈ P₁` and increases each vanishing ambient slack by `0` or `1`,
    and their nonnegative cone contains `P₁ - v`. -/
theorem middlecone_ambient_vertex (S : ParallelSlab2 P) (σ : F.ConeIdx)
    (h1 : D P S.r0 (P.vertex σ) = 1) :
    let Desc : Finset (Fin d) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 1
    let Asc : Finset (Fin d) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = -1
    let Horiz : Finset (Fin d) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 0
    Desc.Nonempty ∧ Asc.Nonempty ∧
    (∀ i ∈ Desc, ∀ j ∈ Asc,
      E F S.r0 (F.edgeStep σ i + F.edgeStep σ j) = 0 ∧
      toReal (P.vertex σ + (F.edgeStep σ i + F.edgeStep σ j)) ∈ slice P S.r0 1 ∧
      ∀ r : F.RayIdx, D P r (P.vertex σ) = 0 →
        D P r (P.vertex σ + (F.edgeStep σ i + F.edgeStep σ j)) ≤ 1) ∧
    (∀ k ∈ Horiz,
      E F S.r0 (F.edgeStep σ k) = 0 ∧
      toReal (P.vertex σ + F.edgeStep σ k) ∈ slice P S.r0 1 ∧
      ∀ r : F.RayIdx, D P r (P.vertex σ) = 0 →
        D P r (P.vertex σ + F.edgeStep σ k) ≤ 1) ∧
    (∀ x ∈ slice P S.r0 1,
      ∃ w : Fin d → Fin d → ℝ,
        (∀ i ∈ Desc, ∀ j ∈ Asc, 0 ≤ w i j) ∧
        x - toReal (P.vertex σ) =
          (∑ i ∈ Desc, ∑ j ∈ Asc, w i j • toReal (F.edgeStep σ i + F.edgeStep σ j)) +
          (∑ k ∈ Horiz, DR P (F.coneRays σ k) x • toReal (F.edgeStep σ k))) := by
  classical
  intro Desc Asc Horiz
  have hv_mem : toReal (P.vertex σ) ∈ slice P S.r0 1 :=
    S.middleVertSet_mem_slice (Or.inl ⟨σ, h1, rfl⟩)
  have hpart : ∀ l : Fin d, l ∈ Desc ∨ l ∈ Asc ∨ l ∈ Horiz := by
    intro l
    rcases S.edgeStep_height_change σ l with h | h | h
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
  have hDA : Disjoint Desc Asc :=
    Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
  have hDH : Disjoint Desc Horiz :=
    Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
  have hAH : Disjoint Asc Horiz :=
    Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
  have huniv_eq : (Finset.univ : Finset (Fin d)) = Desc ∪ (Asc ∪ Horiz) := by
    ext l; simp only [Finset.mem_univ, Finset.mem_union, true_iff]; exact hpart l
  have hsum_splitR : ∀ (f : Fin d → ℝ),
      ∑ l : Fin d, f l = (∑ i ∈ Desc, f i) + (∑ j ∈ Asc, f j) + (∑ k ∈ Horiz, f k) := by
    intro f
    rw [huniv_eq, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hDA, hDH⟩),
      Finset.sum_union hAH, add_assoc]
  have hsum_splitV : ∀ (f : Fin d → Fin d → ℝ),
      ∑ l : Fin d, f l = (∑ i ∈ Desc, f i) + (∑ j ∈ Asc, f j) + (∑ k ∈ Horiz, f k) := by
    intro f
    rw [huniv_eq, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hDA, hDH⟩),
      Finset.sum_union hAH, add_assoc]
  -- Vanishing ambient facets at `P.vertex σ` are precisely `F.coneRays σ l`.
  have htight_iff : ∀ r : F.RayIdx, D P r (P.vertex σ) = 0 ↔ ∃ l : Fin d, F.coneRays σ l = r := by
    intro r
    constructor
    · intro hr0
      by_contra hno; push Not at hno
      exact (sub_pos.mpr (P.vertex_strict σ r hno)).ne' hr0
    · rintro ⟨l, rfl⟩; exact D_tight P σ l
  -- For every `x ∈ slice P S.r0 1`, `x - toReal (P.vertex σ) = ∑_l DR P (coneRays σ l) x • e_l`
  -- and `∑_{i ∈ Desc} c_i = ∑_{j ∈ Asc} c_j`.
  have hexp_real : ∀ x : Fin d → ℝ,
      x - toReal (P.vertex σ) = ∑ l : Fin d, DR P (F.coneRays σ l) x • toReal (F.edgeStep σ l) := by
    intro x
    have h := F.expand_real_in_edgeBasis σ (x - toReal (P.vertex σ))
    rw [h]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [pairing_sub_right, pairing_toReal, P.vertex_tight σ l]
    unfold DR; ring
  have hbal : ∀ x ∈ slice P S.r0 1,
      ∑ i ∈ Desc, DR P (F.coneRays σ i) x = ∑ j ∈ Asc, DR P (F.coneRays σ j) x := by
    intro x hx
    have h0 : pairing (toReal (F.ray S.r0)) (x - toReal (P.vertex σ)) = 0 := by
      rw [pairing_sub_right, pairing_toReal]
      have hx1 := (mem_slice_iff_DR.mp hx).2
      unfold DR at hx1; unfold D at h1
      have h1r : (P.h S.r0 : ℝ) - (intPairing (F.ray S.r0) (P.vertex σ) : ℝ) = 1 := by
        exact_mod_cast h1
      linarith
    rw [hexp_real x, pairing_sum_right] at h0
    have hterm : ∀ l : Fin d,
        pairing (toReal (F.ray S.r0)) (DR P (F.coneRays σ l) x • toReal (F.edgeStep σ l))
          = DR P (F.coneRays σ l) x * (E F S.r0 (F.edgeStep σ l) : ℝ) := by
      intro l; rw [pairing_smul_right, pairing_toReal]; rfl
    simp_rw [hterm] at h0
    rw [hsum_splitR] at h0
    have hD : ∑ i ∈ Desc, DR P (F.coneRays σ i) x * (E F S.r0 (F.edgeStep σ i) : ℝ)
        = ∑ i ∈ Desc, DR P (F.coneRays σ i) x :=
      Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]; simp
    have hA : ∑ j ∈ Asc, DR P (F.coneRays σ j) x * (E F S.r0 (F.edgeStep σ j) : ℝ)
        = -(∑ j ∈ Asc, DR P (F.coneRays σ j) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => by
        rw [(Finset.mem_filter.mp hj).2]; simp
    have hH : ∑ k ∈ Horiz, DR P (F.coneRays σ k) x * (E F S.r0 (F.edgeStep σ k) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [(Finset.mem_filter.mp hk).2]; simp
    rw [hD, hA, hH] at h0
    linarith
  -- `Desc` is nonempty (using a vertex on `r0`).
  have hDesc_ne : Desc.Nonempty := by
    obtain ⟨τ, j, hj⟩ := F.ray_in_cone S.r0
    have h0 : D P S.r0 (P.vertex τ) = 0 := (S.vertex_height_zero_iff τ).mpr ⟨j, hj⟩
    have hpair : pairing (toReal (F.ray S.r0)) (toReal (P.vertex τ) - toReal (P.vertex σ)) = 1 := by
      rw [pairing_sub_right, pairing_toReal, pairing_toReal]
      unfold D at h0 h1
      have : intPairing (F.ray S.r0) (P.vertex τ) - intPairing (F.ray S.r0) (P.vertex σ) = 1 := by omega
      exact_mod_cast this
    rw [hexp_real (toReal (P.vertex τ)), pairing_sum_right] at hpair
    by_contra hno
    have hDesc0 : Desc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hno
    have hle0 : ∑ l : Fin d, pairing (toReal (F.ray S.r0))
        (DR P (F.coneRays σ l) (toReal (P.vertex τ)) • toReal (F.edgeStep σ l)) ≤ 0 := by
      refine Finset.sum_nonpos fun l _ => ?_
      rw [pairing_smul_right, pairing_toReal]
      have hc0 : 0 ≤ DR P (F.coneRays σ l) (toReal (P.vertex τ)) :=
        mem_toSet_iff_DR.mp (P.vertex_mem τ) _
      have hEle : E F S.r0 (F.edgeStep σ l) ≤ 0 := by
        rcases S.edgeStep_height_change σ l with h | h | h
        · omega
        · omega
        · exfalso
          have : l ∈ Desc := Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩
          rw [hDesc0] at this; exact Finset.notMem_empty l this
      have hEler : (intPairing (F.ray S.r0) (F.edgeStep σ l) : ℝ) ≤ 0 := by exact_mod_cast hEle
      exact mul_nonpos_of_nonneg_of_nonpos hc0 hEler
    linarith
  -- `Asc` is nonempty (using a vertex on `r1`).
  have hAsc_ne : Asc.Nonempty := by
    obtain ⟨τ, j, hj⟩ := F.ray_in_cone S.r1
    have h2 : D P S.r0 (P.vertex τ) = 2 := (S.vertex_height_two_iff τ).mpr ⟨j, hj⟩
    have hpair : pairing (toReal (F.ray S.r0)) (toReal (P.vertex τ) - toReal (P.vertex σ)) = -1 := by
      rw [pairing_sub_right, pairing_toReal, pairing_toReal]
      unfold D at h2 h1
      have : intPairing (F.ray S.r0) (P.vertex τ) - intPairing (F.ray S.r0) (P.vertex σ) = -1 := by omega
      exact_mod_cast this
    rw [hexp_real (toReal (P.vertex τ)), pairing_sum_right] at hpair
    by_contra hno
    have hAsc0 : Asc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hno
    have hge0 : 0 ≤ ∑ l : Fin d, pairing (toReal (F.ray S.r0))
        (DR P (F.coneRays σ l) (toReal (P.vertex τ)) • toReal (F.edgeStep σ l)) := by
      refine Finset.sum_nonneg fun l _ => ?_
      rw [pairing_smul_right, pairing_toReal]
      have hc0 : 0 ≤ DR P (F.coneRays σ l) (toReal (P.vertex τ)) :=
        mem_toSet_iff_DR.mp (P.vertex_mem τ) _
      have hEge : 0 ≤ E F S.r0 (F.edgeStep σ l) := by
        rcases S.edgeStep_height_change σ l with h | h | h
        · exfalso
          have : l ∈ Asc := Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩
          rw [hAsc0] at this; exact Finset.notMem_empty l this
        · omega
        · omega
      have hEger : (0 : ℝ) ≤ (intPairing (F.ray S.r0) (F.edgeStep σ l) : ℝ) := by exact_mod_cast hEge
      exact mul_nonneg hc0 hEger
    linarith
  -- Helper: any step `e` with `E F S.r0 e = 0` and `-E F (coneRays σ l) e ≥ 0` for all `l`
  -- has `toReal (P.vertex σ) + ε • toReal e ∈ slice P S.r0 1` for small `ε > 0`.
  have hsmall_gen : ∀ e : Fin d → ℤ, E F S.r0 e = 0 →
      (∀ l : Fin d, E F (F.coneRays σ l) e ≤ 0) →
      ∃ ε : ℝ, 0 < ε ∧ toReal (P.vertex σ) + ε • toReal e ∈ slice P S.r0 1 := by
    intro e he0 he_in
    let NonTight : Finset F.RayIdx := Finset.univ.filter fun r => 0 < D P r (P.vertex σ)
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ NonTight, ε * (E F r e : ℝ) ≤ (D P r (P.vertex σ) : ℝ) := by
      by_cases hne : NonTight.Nonempty
      · let bound : F.RayIdx → ℝ := fun r => (D P r (P.vertex σ) : ℝ) / (|(E F r e : ℝ)| + 1)
        obtain ⟨r0', hr0'_mem, hr0'_min⟩ := NonTight.exists_min_image bound hne
        have hr0'_pos : 0 < D P r0' (P.vertex σ) := (Finset.mem_filter.mp hr0'_mem).2
        have hb_pos : 0 < bound r0' := div_pos (by exact_mod_cast hr0'_pos) (by positivity)
        refine ⟨bound r0', hb_pos, fun r hr => ?_⟩
        have hle := hr0'_min r hr
        dsimp [bound] at hle
        have hden : 0 < |(E F r e : ℝ)| + 1 := by positivity
        have hmul := (le_div_iff₀ hden).mp hle
        have habs := le_abs_self (E F r e : ℝ)
        nlinarith
      · exact ⟨1, zero_lt_one, fun r hr => (hne ⟨r, hr⟩).elim⟩
    obtain ⟨ε, hε_pos, hε_bd⟩ := hε_ex
    refine ⟨ε, hε_pos, mem_slice_iff_DR.mpr ⟨?_, ?_⟩⟩
    · rw [mem_toSet_iff_DR]
      intro r
      have hDR : DR P r (toReal (P.vertex σ) + ε • toReal e)
          = (D P r (P.vertex σ) : ℝ) - ε * (E F r e : ℝ) := by
        unfold DR E D
        rw [pairing_add_right, pairing_smul_right, pairing_toReal, pairing_toReal]
        push_cast; ring
      rw [hDR]
      have hDr0 : 0 ≤ D P r (P.vertex σ) := InP.vert P σ r
      rcases hDr0.eq_or_lt with h0' | hpos'
      · obtain ⟨l, rfl⟩ := (htight_iff r).mp h0'.symm
        have hle : (E F (F.coneRays σ l) e : ℝ) ≤ 0 := by exact_mod_cast he_in l
        rw [← h0']; push_cast; nlinarith
      · exact sub_nonneg.mpr (hε_bd r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos'⟩))
    · unfold DR
      rw [pairing_add_right, pairing_smul_right, pairing_toReal, pairing_toReal]
      have hE0' : intPairing (F.ray S.r0) e = 0 := he0
      rw [hE0', Int.cast_zero, mul_zero, add_zero]
      have hv1 := (mem_slice_iff_DR.mp hv_mem).2
      unfold DR at hv1; rw [pairing_toReal] at hv1; exact hv1
  refine ⟨hDesc_ne, hAsc_ne, ?_, ?_, ?_⟩
  · -- Part 1: `e_i + e_j` for `i ∈ Desc`, `j ∈ Asc`.
    intro i hi j hj
    have hij : i ≠ j := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj)
    have he0 : E F S.r0 (F.edgeStep σ i + F.edgeStep σ j) = 0 := by
      unfold E; rw [intPairing_add_right]
      have hi' : E F S.r0 (F.edgeStep σ i) = 1 := (Finset.mem_filter.mp hi).2
      have hj' : E F S.r0 (F.edgeStep σ j) = -1 := (Finset.mem_filter.mp hj).2
      unfold E at hi' hj'; omega
    have he_pair : ∀ l : Fin d,
        E F (F.coneRays σ l) (F.edgeStep σ i + F.edgeStep σ j)
          = (if l = i then -1 else 0) + (if l = j then -1 else 0) := by
      intro l
      unfold E; rw [intPairing_add_right, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
    have hsmall := hsmall_gen (F.edgeStep σ i + F.edgeStep σ j) he0 fun l => by
      rw [he_pair l]; split_ifs <;> omega
    let φ : (Fin d → ℝ) → ℝ := fun x =>
      ∑ l ∈ (Finset.univ.erase i).erase j, -pairing (toReal (F.ray (F.coneRays σ l))) x
    have hmem : toReal (P.vertex σ + (F.edgeStep σ i + F.edgeStep σ j)) ∈ slice P S.r0 1 := by
      refine S.step_mem_middle_of_exposed (P.vertex σ) hv_mem σ
        (F.edgeStep σ i + F.edgeStep σ j) hsmall i ?_ φ ?_ ?_ ?_ ?_ ?_
      · rw [he_pair i, ite_eq_left rfl, ite_eq_right hij]; norm_num
      · intro x y; dsimp [φ]; simp_rw [pairing_add_right, neg_add, Finset.sum_add_distrib]
      · intro a x; dsimp [φ]; simp_rw [pairing_smul_right, ← mul_neg, ← Finset.mul_sum]
      · intro u huM
        dsimp [φ]
        refine Finset.sum_nonneg fun l _ => ?_
        have hu0 : 0 ≤ DR P (F.coneRays σ l) (toReal u) :=
          mem_toSet_iff_DR.mp (S.middleVertSet_mem_slice huM).1 _
        rw [pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ l]
        unfold DR at hu0; rw [pairing_toReal] at hu0; linarith
      · dsimp [φ]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [pairing_toReal]
        change -(E F (F.coneRays σ l) (F.edgeStep σ i + F.edgeStep σ j) : ℝ) = 0
        rw [he_pair l, ite_eq_right hli, ite_eq_right hlj]; simp
      · intro u huM hφ0
        have hu_slice := S.middleVertSet_mem_slice huM
        have hterm0 : ∀ l ∈ (Finset.univ.erase i).erase j, DR P (F.coneRays σ l) (toReal u) = 0 := by
          intro l hl
          have h0_eq : -pairing (toReal (F.ray (F.coneRays σ l))) (toReal u - toReal (P.vertex σ)) = 0 := by
            refine (Finset.sum_eq_zero_iff_of_nonneg fun m _ => ?_).mp hφ0 l hl
            have hum : 0 ≤ DR P (F.coneRays σ m) (toReal u) := mem_toSet_iff_DR.mp hu_slice.1 _
            rw [pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ m]
            unfold DR at hum; rw [pairing_toReal] at hum; linarith
          rw [pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ l] at h0_eq
          unfold DR; rw [pairing_toReal]; linarith
        -- From balance `∑_{Desc} c = ∑_{Asc} c`, deduce `c_i = c_j`!
        have hbal_u := hbal (toReal u) hu_slice
        have hDi : ∑ i' ∈ Desc, DR P (F.coneRays σ i') (toReal u)
            = DR P (F.coneRays σ i) (toReal u) := by
          rw [← Finset.add_sum_erase _ _ hi]
          have : ∑ i' ∈ Desc.erase i, DR P (F.coneRays σ i') (toReal u) = 0 :=
            Finset.sum_eq_zero fun i' hi' => by
              have hi'i : i' ≠ i := (Finset.mem_erase.mp hi').1
              have hi'j : i' ≠ j := fun h => Finset.disjoint_left.mp hDA (Finset.mem_erase.mp hi').2 (h ▸ hj)
              exact hterm0 i' (Finset.mem_erase.mpr ⟨hi'j, Finset.mem_erase.mpr ⟨hi'i, Finset.mem_univ i'⟩⟩)
          rw [this, add_zero]
        have hAj : ∑ j' ∈ Asc, DR P (F.coneRays σ j') (toReal u)
            = DR P (F.coneRays σ j) (toReal u) := by
          rw [← Finset.add_sum_erase _ _ hj]
          have : ∑ j' ∈ Asc.erase j, DR P (F.coneRays σ j') (toReal u) = 0 :=
            Finset.sum_eq_zero fun j' hj' => by
              have hj'j : j' ≠ j := (Finset.mem_erase.mp hj').1
              have hj'i : j' ≠ i := fun h => Finset.disjoint_left.mp hDA hi (h ▸ (Finset.mem_erase.mp hj').2)
              exact hterm0 j' (Finset.mem_erase.mpr ⟨hj'j, Finset.mem_erase.mpr ⟨hj'i, Finset.mem_univ j'⟩⟩)
          rw [this, add_zero]
        have hci_eq_cj : DR P (F.coneRays σ i) (toReal u) = DR P (F.coneRays σ j) (toReal u) := by
          linarith
        refine ⟨DR P (F.coneRays σ i) (toReal u), mem_toSet_iff_DR.mp hu_slice.1 _, ?_⟩
        rw [hexp_real (toReal u), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase j,
            DR P (F.coneRays σ l) (toReal u) • toReal (F.edgeStep σ l) = 0 :=
          Finset.sum_eq_zero fun l hl => by rw [hterm0 l hl, zero_smul]
        rw [hrest, add_zero, ← hci_eq_cj, toReal_add, smul_add]
    refine ⟨he0, hmem, fun r hr0 => ?_⟩
    obtain ⟨l, rfl⟩ := (htight_iff r).mp hr0
    rw [D_add, D_tight, he_pair l]
    split_ifs <;> omega
  · -- Part 2: `e_k` for `k ∈ Horiz`.
    intro k hk
    have hk0 : E F S.r0 (F.edgeStep σ k) = 0 := (Finset.mem_filter.mp hk).2
    have hsmall := hsmall_gen (F.edgeStep σ k) hk0 fun l => by
      have h := F.intPairing_coneRay_edgeStep σ l k
      change E F (F.coneRays σ l) (F.edgeStep σ k) = if l = k then -1 else 0 at h
      rw [h]; split_ifs <;> omega
    let φ : (Fin d → ℝ) → ℝ := fun x =>
      ∑ l ∈ Finset.univ.erase k, -pairing (toReal (F.ray (F.coneRays σ l))) x
    have hmem : toReal (P.vertex σ + F.edgeStep σ k) ∈ slice P S.r0 1 := by
      refine S.step_mem_middle_of_exposed (P.vertex σ) hv_mem σ (F.edgeStep σ k) hsmall k ?_ φ ?_ ?_ ?_ ?_ ?_
      · unfold E; simp [F.intPairing_coneRay_edgeStep]
      · intro x y; dsimp [φ]; simp_rw [pairing_add_right, neg_add, Finset.sum_add_distrib]
      · intro a x; dsimp [φ]; simp_rw [pairing_smul_right, ← mul_neg, ← Finset.mul_sum]
      · intro u huM
        dsimp [φ]
        refine Finset.sum_nonneg fun l _ => ?_
        have hu0 : 0 ≤ DR P (F.coneRays σ l) (toReal u) :=
          mem_toSet_iff_DR.mp (S.middleVertSet_mem_slice huM).1 _
        rw [pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ l]
        unfold DR at hu0; rw [pairing_toReal] at hu0; linarith
      · dsimp [φ]
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [pairing_toReal, F.intPairing_coneRay_edgeStep σ l k, ite_eq_right (Finset.mem_erase.mp hl).1]; simp
      · intro u huM hφ0
        have hu_slice := S.middleVertSet_mem_slice huM
        have hterm0 : ∀ l ∈ Finset.univ.erase k, DR P (F.coneRays σ l) (toReal u) = 0 := by
          intro l hl
          have h0_eq : -pairing (toReal (F.ray (F.coneRays σ l))) (toReal u - toReal (P.vertex σ)) = 0 := by
            refine (Finset.sum_eq_zero_iff_of_nonneg fun m _ => ?_).mp hφ0 l hl
            have hum : 0 ≤ DR P (F.coneRays σ m) (toReal u) := mem_toSet_iff_DR.mp hu_slice.1 _
            rw [pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ m]
            unfold DR at hum; rw [pairing_toReal] at hum; linarith
          rw [pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ l] at h0_eq
          unfold DR; rw [pairing_toReal]; linarith
        refine ⟨DR P (F.coneRays σ k) (toReal u), mem_toSet_iff_DR.mp hu_slice.1 _, ?_⟩
        rw [hexp_real (toReal u), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ l ∈ Finset.univ.erase k,
            DR P (F.coneRays σ l) (toReal u) • toReal (F.edgeStep σ l) = 0 :=
          Finset.sum_eq_zero fun l hl => by rw [hterm0 l hl, zero_smul]
        rw [hrest, add_zero]
    refine ⟨hk0, hmem, fun r hr0 => ?_⟩
    obtain ⟨l, rfl⟩ := (htight_iff r).mp hr0
    rw [D_add, D_tight]
    have hE' : E F (F.coneRays σ l) (F.edgeStep σ k) = if l = k then -1 else 0 :=
      F.intPairing_coneRay_edgeStep σ l k
    rw [hE']; split_ifs <;> omega
  · -- Part 3: Cone representation of every `x ∈ slice P S.r0 1`.
    intro x hx
    obtain ⟨w, hw0, hwD, hwA⟩ := equal_sum_bilinear_decomp Desc Asc
      (fun i => DR P (F.coneRays σ i) x) (fun j => DR P (F.coneRays σ j) x)
      (fun i _ => mem_toSet_iff_DR.mp hx.1 _) (fun j _ => mem_toSet_iff_DR.mp hx.1 _) (hbal x hx)
    refine ⟨w, hw0, ?_⟩
    rw [hexp_real x, hsum_splitV]
    congr 1
    have hsplit : ∑ i ∈ Desc, ∑ j ∈ Asc, w i j • toReal (F.edgeStep σ i + F.edgeStep σ j)
        = (∑ i ∈ Desc, (∑ j ∈ Asc, w i j) • toReal (F.edgeStep σ i)) +
          (∑ j ∈ Asc, (∑ i ∈ Desc, w i j) • toReal (F.edgeStep σ j)) := by
      simp_rw [toReal_add, smul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_smul]
    rw [hsplit]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [hwD i hi]
    · exact Finset.sum_congr rfl fun j hj => by rw [hwA j hj]

/-- **Lemma `middlecone` (Unified statement):**
    `P₁ = slice P S.r0 1` is the convex hull of its lattice vertices `MiddleVertSet S`, and
    at every `v ∈ MiddleVertSet S` every `x ∈ P₁` lies in the nonnegative cone spanned by
    finitely many lattice points `w m ∈ P₁ ∩ ℤ^d` each increasing every ambient facet slack
    vanishing at `v` by at most `1`. -/
theorem middle_section_integral_and_step (S : ParallelSlab2 P) :
    slice P S.r0 1 = convexHull ℝ (toReal '' MiddleVertSet S) ∧
    ∀ v ∈ MiddleVertSet S, ∀ x ∈ slice P S.r0 1,
      ∃ (m : ℕ) (w : Fin m → Fin d → ℤ) (a : Fin m → ℝ),
        (∀ i, toReal (w i) ∈ slice P S.r0 1) ∧
        (∀ i, ∀ r : F.RayIdx, D P r v = 0 → D P r (w i) ≤ 1) ∧
        (∀ i, 0 ≤ a i) ∧
        x = toReal v + ∑ i : Fin m, a i • (toReal (w i) - toReal v) := by
  classical
  refine ⟨S.middle_section_integral, fun v hv x hx => ?_⟩
  rcases hv with ⟨σ, h1, rfl⟩ | ⟨σ, j0, h0, h2, rfl⟩
  · -- Ambient middle vertex `P.vertex σ`.
    obtain ⟨_, _, hDA_step, hH_step, hcone⟩ := S.middlecone_ambient_vertex σ h1
    set Desc : Finset (Fin d) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 1
    set Asc : Finset (Fin d) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = -1
    set Horiz : Finset (Fin d) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 0
    obtain ⟨w_mat, hw0, hxeq⟩ := hcone x hx
    let Idx := { p : Fin d × Fin d // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕ { k : Fin d // k ∈ Horiz }
    let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let pt : Idx → Fin d → ℤ := fun
      | Sum.inl ⟨⟨i, j⟩, _⟩ => P.vertex σ + (F.edgeStep σ i + F.edgeStep σ j)
      | Sum.inr ⟨k, _⟩ => P.vertex σ + F.edgeStep σ k
    let coeff : Idx → ℝ := fun
      | Sum.inl ⟨⟨i, j⟩, _⟩ => w_mat i j
      | Sum.inr ⟨k, _⟩ => DR P (F.coneRays σ k) x
    refine ⟨Fintype.card Idx, fun idx => pt (e.symm idx), fun idx => coeff (e.symm idx), ?_, ?_, ?_, ?_⟩
    · intro idx
      rcases h : e.symm idx with ⟨⟨i, j⟩, hi, hj⟩ | ⟨k, hk⟩
      · simp only [h, pt]; exact (hDA_step i hi j hj).2.1
      · simp only [h, pt]; exact (hH_step k hk).2.1
    · intro idx r hr0
      rcases h : e.symm idx with ⟨⟨i, j⟩, hi, hj⟩ | ⟨k, hk⟩
      · simp only [h, pt]; exact (hDA_step i hi j hj).2.2 r hr0
      · simp only [h, pt]; exact (hH_step k hk).2.2 r hr0
    · intro idx
      rcases h : e.symm idx with ⟨⟨i, j⟩, hi, hj⟩ | ⟨k, hk⟩
      · simp only [h, coeff]; exact hw0 i hi j hj
      · simp only [h, coeff]; exact mem_toSet_iff_DR.mp hx.1 _
    · have hsum_eq : ∑ idx : Fin (Fintype.card Idx),
            coeff (e.symm idx) • (toReal (pt (e.symm idx)) - toReal (P.vertex σ))
          = ∑ idx : Idx, coeff idx • (toReal (pt idx) - toReal (P.vertex σ)) :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      rw [hsum_eq]
      change x = toReal (P.vertex σ) +
        ∑ idx : { p : Fin d × Fin d // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕ { k : Fin d // k ∈ Horiz },
          coeff idx • (toReal (pt idx) - toReal (P.vertex σ))
      rw [Fintype.sum_sum_type]
      have hleft : ∑ p : { p : Fin d × Fin d // p.1 ∈ Desc ∧ p.2 ∈ Asc },
            coeff (Sum.inl p) • (toReal (pt (Sum.inl p)) - toReal (P.vertex σ))
          = ∑ i ∈ Desc, ∑ j ∈ Asc, w_mat i j • toReal (F.edgeStep σ i + F.edgeStep σ j) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => p.1)
          (fun p _ => Finset.mem_product.mpr p.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, Finset.mem_product.mp hp⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => ?_)
        dsimp only [coeff, pt]
        rw [toReal_add, add_sub_cancel_left]
      have hright : ∑ p : { k : Fin d // k ∈ Horiz },
            coeff (Sum.inr p) • (toReal (pt (Sum.inr p)) - toReal (P.vertex σ))
          = ∑ k ∈ Horiz, DR P (F.coneRays σ k) x • toReal (F.edgeStep σ k) := by
        refine Finset.sum_bij (fun p _ => p.1)
          (fun p _ => p.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => ?_)
        dsimp only [coeff, pt]
        rw [toReal_add, add_sub_cancel_left]
      rw [hleft, hright, ← hxeq]
      abel
  · -- Direct edge crossing `P.vertex σ + F.edgeStep σ j0`.
    obtain ⟨hsteps, hcone⟩ := S.middlecone_direct_crossing σ j0 h0 h2
    set v : Fin d → ℤ := P.vertex σ + F.edgeStep σ j0
    let Idx := { l : Fin d // l ≠ j0 }
    let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    refine ⟨Fintype.card Idx,
      fun idx => v + F.edgeStep σ (e.symm idx).1,
      fun idx => DR P (F.coneRays σ (e.symm idx).1) x, ?_, ?_, ?_, ?_⟩
    · intro idx
      exact (hsteps (e.symm idx).1 (e.symm idx).2).2.1
    · intro idx r hr0
      exact (hsteps (e.symm idx).1 (e.symm idx).2).2.2 r hr0
    · intro idx
      exact mem_toSet_iff_DR.mp hx.1 _
    · have hsum_eq : ∑ idx : Fin (Fintype.card Idx),
            DR P (F.coneRays σ (e.symm idx).1) x •
              (toReal (v + F.edgeStep σ (e.symm idx).1) - toReal v)
          = ∑ p : Idx,
            DR P (F.coneRays σ p.1) x • (toReal (v + F.edgeStep σ p.1) - toReal v) :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      rw [hsum_eq]
      have hsimp : ∑ p : Idx,
            DR P (F.coneRays σ p.1) x • (toReal (v + F.edgeStep σ p.1) - toReal v)
          = ∑ l ∈ Finset.univ.erase j0, DR P (F.coneRays σ l) x • toReal (F.edgeStep σ l) := by
        refine Finset.sum_bij (fun p _ => p.1)
          (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun l hl => ⟨⟨l, (Finset.mem_erase.mp hl).1⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => by rw [toReal_add, add_sub_cancel_left])
      rw [hsimp, ← hcone x hx]
      abel

/-! ### 3. Exact Splitting Along Edges (`slab2_slice_add`) -/

/-- **Exact splitting along edges (Appendix A.5):**
    For a width-2 parallel slab `P` and any partner `Q` of width `C = Q.h r0 + Q.h r1`,
    every real height `1 ≤ H ≤ C + 1` satisfies `(P + Q)_H = P₁ + Q_{H - 1}`. -/
theorem slab2_slice_add (S : ParallelSlab2 P) (Q : SmoothPolytopeD F) (H : ℝ)
    (hH1 : 1 ≤ H) (hH2 : H ≤ (Q.h S.r0 + Q.h S.r1 : ℝ) + 1) :
    slice (P.add Q) S.r0 H = slice P S.r0 1 + slice Q S.r0 (H - 1) := by
  apply Set.Subset.antisymm
  · rw [slice_eq_convexHull_verts_and_edges (P.add Q) S.r0 H]
    refine convexHull_min ?_ ((slice_convex P S.r0 1).add (slice_convex Q S.r0 (H - 1)))
    rintro x (⟨σ, hH_eq, rfl⟩ | ⟨σ, j, hlo, hhi, rfl⟩)
    · -- Ambient vertex `(P.add Q).vertex σ` at height `H`.
      have hsum_D : D (P.add Q) S.r0 ((P.add Q).vertex σ)
          = D P S.r0 (P.vertex σ) + D Q S.r0 (Q.vertex σ) := by
        simp only [D, SmoothPolytopeD.add, intPairing_add_right]; ring
      have hP1 : D P S.r0 (P.vertex σ) = 1 := by
        rcases S.vertex_height_cases σ with h0 | h1 | h2
        · exfalso
          obtain ⟨j, hj⟩ := (S.vertex_height_zero_iff σ).mp h0
          have hQ0 : D Q S.r0 (Q.vertex σ) = 0 := by rw [← hj]; exact D_tight Q σ j
          rw [hsum_D, h0, hQ0, add_zero, Int.cast_zero] at hH_eq
          linarith
        · exact h1
        · exfalso
          obtain ⟨j, hj⟩ := (S.vertex_height_two_iff σ).mp h2
          have hQ1 : D Q S.r1 (Q.vertex σ) = 0 := by rw [← hj]; exact D_tight Q σ j
          have hQ0 : D Q S.r0 (Q.vertex σ) = Q.h S.r0 + Q.h S.r1 := by
            linarith [S.D_add_opp Q (Q.vertex σ)]
          rw [hsum_D, h2, hQ0] at hH_eq
          push_cast at hH_eq
          linarith
      have hQ_eq : (D Q S.r0 (Q.vertex σ) : ℝ) = H - 1 := by
        rw [hsum_D, hP1] at hH_eq; push_cast at hH_eq; linarith
      refine ⟨toReal (P.vertex σ), ?_, toReal (Q.vertex σ), ?_, by
        simp [SmoothPolytopeD.add, toReal_add]⟩
      · rw [mem_slice_iff_DR, DR_toReal]; exact ⟨P.vertex_mem σ, by exact_mod_cast hP1⟩
      · rw [mem_slice_iff_DR, DR_toReal]; exact ⟨Q.vertex_mem σ, hQ_eq⟩
    · -- Rising edge `[σ, τ]` of `P + Q` strictly crossing height `H`.
      set τ := F.adj σ j
      have hD_step_PQ : D (P.add Q) S.r0 ((P.add Q).vertex τ)
          = D (P.add Q) S.r0 ((P.add Q).vertex σ)
            - (P.add Q).edgeLength σ j * E F S.r0 (F.edgeStep σ j) := by
        rw [(P.add Q).vertex_adj_eq σ j, D_add, E_smul]
      have hE_neg1 : E F S.r0 (F.edgeStep σ j) = -1 := by
        have hlt_int : D (P.add Q) S.r0 ((P.add Q).vertex σ)
            < D (P.add Q) S.r0 ((P.add Q).vertex τ) := by
          have : (D (P.add Q) S.r0 ((P.add Q).vertex σ) : ℝ)
              < (D (P.add Q) S.r0 ((P.add Q).vertex τ) : ℝ) := hlo.trans hhi
          exact_mod_cast this
        have hlen := (P.add Q).edgeLength_pos σ j
        rcases S.edgeStep_height_change σ j with h | h | h
        · exact h
        · rw [h] at hD_step_PQ; omega
        · rw [h] at hD_step_PQ; nlinarith
      -- Therefore `u_L(τ) = u_L(σ) + L.edgeLength σ j` for `L ∈ {P, Q, P.add Q}`!
      have hstep_L : ∀ L : SmoothPolytopeD F,
          D L S.r0 (L.vertex τ) = D L S.r0 (L.vertex σ) + L.edgeLength σ j := fun L => by
        rw [L.vertex_adj_eq σ j, D_add, E_smul, hE_neg1]; ring
      have hlen_add : (P.add Q).edgeLength σ j = P.edgeLength σ j + Q.edgeLength σ j := by
        simp only [SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
      have hsum_D : ∀ ρ : F.ConeIdx,
          D (P.add Q) S.r0 ((P.add Q).vertex ρ) = D P S.r0 (P.vertex ρ) + D Q S.r0 (Q.vertex ρ) :=
        fun ρ => by simp only [D, SmoothPolytopeD.add, intPairing_add_right]; ring
      -- Bound `u_P(σ) ≤ 1 ≤ u_P(τ)`.
      have hP_lo : D P S.r0 (P.vertex σ) ≤ 1 := by
        have := hstep_L P; have := P.edgeLength_pos σ j
        have := (S.D_P_bounds (InP.vert P τ)).2; omega
      have hP_hi : 1 ≤ D P S.r0 (P.vertex τ) := by
        have := hstep_L P; have := P.edgeLength_pos σ j
        have := (S.D_P_bounds (InP.vert P σ)).1; omega
      -- Bound `u_Q(σ) ≤ H - 1 ≤ u_Q(τ)`.
      have hQ_lo : (D Q S.r0 (Q.vertex σ) : ℝ) ≤ H - 1 := by
        rcases S.vertex_height_cases σ with h0 | h1 | h2
        · obtain ⟨l, hl⟩ := (S.vertex_height_zero_iff σ).mp h0
          have hQ0 : D Q S.r0 (Q.vertex σ) = 0 := by rw [← hl]; exact D_tight Q σ l
          rw [hQ0, Int.cast_zero]; linarith
        · rw [hsum_D σ, h1] at hlo; push_cast at hlo; linarith
        · omega
      have hQ_hi : H - 1 ≤ (D Q S.r0 (Q.vertex τ) : ℝ) := by
        rcases S.vertex_height_cases τ with h0 | h1 | h2
        · omega
        · rw [hsum_D τ, h1] at hhi; push_cast at hhi; linarith
        · obtain ⟨l, hl⟩ := (S.vertex_height_two_iff τ).mp h2
          have hQ1 : D Q S.r1 (Q.vertex τ) = 0 := by rw [← hl]; exact D_tight Q τ l
          have hQ0 : D Q S.r0 (Q.vertex τ) = Q.h S.r0 + Q.h S.r1 := by
            linarith [S.D_add_opp Q (Q.vertex τ)]
          rw [hQ0]; push_cast; linarith
      set sP : ℝ := 1 - (D P S.r0 (P.vertex σ) : ℝ)
      set sQ : ℝ := (H - 1) - (D Q S.r0 (Q.vertex σ) : ℝ)
      let xP : Fin d → ℝ := toReal (P.vertex σ) + sP • toReal (F.edgeStep σ j)
      let xQ : Fin d → ℝ := toReal (Q.vertex σ) + sQ • toReal (F.edgeStep σ j)
      -- Helper: `toReal (L.vertex σ) + s • toReal (F.edgeStep σ j) ∈ slice L S.r0 (u_L(σ) + s)`.
      have hseg_mem : ∀ (L : SmoothPolytopeD F) (s : ℝ),
          0 ≤ s → s ≤ (L.edgeLength σ j : ℝ) →
          toReal (L.vertex σ) + s • toReal (F.edgeStep σ j) ∈
            slice L S.r0 ((D L S.r0 (L.vertex σ) : ℝ) + s) := by
        intro L s hs0 hslen
        have hlen_pos : (0 : ℝ) < (L.edgeLength σ j : ℝ) := by exact_mod_cast L.edgeLength_pos σ j
        set lam : ℝ := s / (L.edgeLength σ j : ℝ)
        have hlam0 : 0 ≤ lam := div_nonneg hs0 (le_of_lt hlen_pos)
        have hlam1 : lam ≤ 1 := (div_le_one hlen_pos).mpr hslen
        have heq : toReal (L.vertex σ) + s • toReal (F.edgeStep σ j)
            = (1 - lam) • toReal (L.vertex σ) + lam • toReal (L.vertex τ) := by
          rw [L.vertex_adj_eq σ j, toReal_add, toReal_smul]
          ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
          have hne : (L.edgeLength σ j : ℝ) ≠ 0 := ne_of_gt hlen_pos
          field_simp [hne]; ring
        rw [mem_slice_iff_DR]
        refine ⟨?_, ?_⟩
        · rw [heq]
          exact L.convex_toSet (L.vertex_mem σ) (L.vertex_mem τ) (by linarith) hlam0 (by ring)
        · unfold DR
          rw [pairing_add_right, pairing_smul_right, pairing_toReal, pairing_toReal]
          have hE' : intPairing (F.ray S.r0) (F.edgeStep σ j) = -1 := hE_neg1
          rw [hE']; unfold D; push_cast; ring
      have hsP0 : 0 ≤ sP := by
        have : (D P S.r0 (P.vertex σ) : ℝ) ≤ 1 := by exact_mod_cast hP_lo
        dsimp [sP]; linarith
      have hsP_le : sP ≤ (P.edgeLength σ j : ℝ) := by
        have h1 : 1 ≤ D P S.r0 (P.vertex σ) + P.edgeLength σ j := by rw [← hstep_L P]; exact hP_hi
        have h1r : (1 : ℝ) ≤ (D P S.r0 (P.vertex σ) : ℝ) + (P.edgeLength σ j : ℝ) := by exact_mod_cast h1
        dsimp [sP]; linarith
      have hsQ0 : 0 ≤ sQ := by dsimp [sQ]; linarith
      have hsQ_le : sQ ≤ (Q.edgeLength σ j : ℝ) := by
        have h1r : (D Q S.r0 (Q.vertex τ) : ℝ) = (D Q S.r0 (Q.vertex σ) : ℝ) + (Q.edgeLength σ j : ℝ) := by
          exact_mod_cast hstep_L Q
        dsimp [sQ]; linarith
      have hxP_mem : xP ∈ slice P S.r0 1 := by
        have := hseg_mem P sP hsP0 hsP_le
        have heq : (D P S.r0 (P.vertex σ) : ℝ) + sP = 1 := by dsimp [sP]; ring
        rwa [heq] at this
      have hxQ_mem : xQ ∈ slice Q S.r0 (H - 1) := by
        have := hseg_mem Q sQ hsQ0 hsQ_le
        have heq : (D Q S.r0 (Q.vertex σ) : ℝ) + sQ = H - 1 := by dsimp [sQ]; ring
        rwa [heq] at this
      refine ⟨xP, hxP_mem, xQ, hxQ_mem, ?_⟩
      -- Show `xP + xQ` equals the convex combination on the `(P.add Q)` edge.
      have hlen_pos : (0 : ℝ) < ((P.add Q).edgeLength σ j : ℝ) := by
        exact_mod_cast (P.add Q).edgeLength_pos σ j
      have hdiff_D : (D (P.add Q) S.r0 ((P.add Q).vertex τ) : ℝ)
          - (D (P.add Q) S.r0 ((P.add Q).vertex σ) : ℝ) = ((P.add Q).edgeLength σ j : ℝ) := by
        have := hstep_L (P.add Q)
        have h' : (D (P.add Q) S.r0 ((P.add Q).vertex τ) : ℝ)
            = (D (P.add Q) S.r0 ((P.add Q).vertex σ) : ℝ) + ((P.add Q).edgeLength σ j : ℝ) := by
          exact_mod_cast this
        linarith
      rw [hdiff_D, (P.add Q).vertex_adj_eq σ j, toReal_add, toReal_smul]
      have hsPQ : sP + sQ = H - (D (P.add Q) S.r0 ((P.add Q).vertex σ) : ℝ) := by
        dsimp only [sP, sQ]; rw [hsum_D σ]; push_cast; ring
      have hv_add : toReal ((P.add Q).vertex σ) = toReal (P.vertex σ) + toReal (Q.vertex σ) :=
        toReal_add _ _
      ext k
      dsimp only [xP, xQ]
      rw [hv_add]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hne : ((P.add Q).edgeLength σ j : ℝ) ≠ 0 := ne_of_gt hlen_pos
      field_simp [hne]
      rw [← hsPQ]
      ring
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [mem_slice_iff_DR] at hx hy ⊢
    refine ⟨?_, ?_⟩
    · intro i
      rw [pairing_add_right]
      simp only [SmoothPolytopeD.add, Int.cast_add]
      exact add_le_add (hx.1 i) (hy.1 i)
    · unfold DR at hx hy ⊢
      rw [pairing_add_right]
      simp only [SmoothPolytopeD.add, Int.cast_add]
      linarith [hx.2, hy.2]

end ParallelSlab2

export ParallelSlab2 (middle_section_integral middle_section_integral_and_step slab2_slice_add)

/-! ### 4. Proposition `narrow`(2): Simplex Middle Section (`narrow_simplex_middle_split`) -/

/-- Witness that the middle section `P₁ = slice P S.r0 1` is an `n`-simplex in ambient
    dimension `n + 1` (e.g., a 3-simplex when `n = 3`, ambient dimension `4`). -/
structure IsMiddleSimplex {n : ℕ} {F : SmoothFanD (n + 1)} {P : SmoothPolytopeD F}
    (S : ParallelSlab2 P) where
  verts : Fin (n + 1) → (Fin (n + 1) → ℝ)
  affInd : AffineIndependent ℝ verts
  hull_eq : slice P S.r0 1 = convexHull ℝ (Set.range verts)

section NarrowSimplex

variable {n : ℕ} {F : SmoothFanD (n + 1)} {P : SmoothPolytopeD F}

/-- Every vertex of a simplex middle section `P₁` belongs to `MiddleVertSet S`
    (hence is a lattice point: either an ambient middle vertex or a `[0, 2]` edge midpoint). -/
lemma isMiddleSimplex_verts_mem_middleVertSet (S : ParallelSlab2 P) (hs : IsMiddleSimplex S)
    (k : Fin (n + 1)) :
    ∃ v ∈ S.MiddleVertSet, toReal v = hs.verts k := by
  classical
  have hk_mem : hs.verts k ∈ slice P S.r0 1 := by
    rw [hs.hull_eq]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  rw [S.middle_section_integral] at hk_mem
  obtain ⟨s, w, hs_sub, hw0, hw1, hwk⟩ :=
    (mem_convexHull_finite_iff ((S.middleVertSet_finite).image toReal)).mp hk_mem
  have hβ_ex : ∀ y ∈ s, ∃ β : Fin (n + 1) → ℝ,
      (∀ j, 0 ≤ β j) ∧ ∑ j : Fin (n + 1), β j = 1 ∧ ∑ j : Fin (n + 1), β j • hs.verts j = y := by
    intro y hy
    obtain ⟨u, huM, rfl⟩ := hs_sub hy
    have hu_mem : toReal u ∈ convexHull ℝ (Set.range hs.verts) := by
      rw [← hs.hull_eq]; exact S.middleVertSet_mem_slice huM
    exact mem_convexHull_range_iff_exists_weights _ hu_mem
  let β : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y =>
    if hy : y ∈ s then Classical.choose (hβ_ex y hy) else fun _ => 0
  have hβ0 : ∀ y ∈ s, ∀ j, 0 ≤ β y j := fun y hy => by
    simp only [β, dite_eq_left hy]; exact (Classical.choose_spec (hβ_ex y hy)).1
  have hβ1 : ∀ y ∈ s, ∑ j : Fin (n + 1), β y j = 1 := fun y hy => by
    simp only [β, dite_eq_left hy]; exact (Classical.choose_spec (hβ_ex y hy)).2.1
  have hβeq : ∀ y ∈ s, ∑ j : Fin (n + 1), β y j • hs.verts j = y := fun y hy => by
    simp only [β, dite_eq_left hy]; exact (Classical.choose_spec (hβ_ex y hy)).2.2
  let c : Fin (n + 1) → ℝ := fun j => ∑ y ∈ s, w y * β y j
  have hc1 : ∑ j : Fin (n + 1), c j = 1 := by
    dsimp only [c]
    rw [Finset.sum_comm]
    calc ∑ y ∈ s, ∑ j : Fin (n + 1), w y * β y j
        = ∑ y ∈ s, w y * ∑ j : Fin (n + 1), β y j :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y ∈ s, w y := Finset.sum_congr rfl fun y hy => by rw [hβ1 y hy, mul_one]
      _ = 1 := hw1
  have hceq : ∑ j : Fin (n + 1), c j • hs.verts j = hs.verts k := by
    dsimp only [c]
    calc ∑ j : Fin (n + 1), (∑ y ∈ s, w y * β y j) • hs.verts j
        = ∑ j : Fin (n + 1), ∑ y ∈ s, w y • (β y j • hs.verts j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun y _ => mul_smul _ _ _
      _ = ∑ y ∈ s, ∑ j : Fin (n + 1), w y • (β y j • hs.verts j) := Finset.sum_comm
      _ = ∑ y ∈ s, w y • ∑ j : Fin (n + 1), β y j • hs.verts j :=
          Finset.sum_congr rfl fun y _ => (Finset.smul_sum).symm
      _ = ∑ y ∈ s, w y • y := Finset.sum_congr rfl fun y hy => by rw [hβeq y hy]
      _ = hs.verts k := hwk
  -- By affine independence, `c j = 0` for all `j ≠ k`, so `c k = 1`.
  have hlin : LinearIndependent ℝ (fun j : { j : Fin (n + 1) // j ≠ k } => hs.verts j.1 - hs.verts k) := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ hs.verts k).mp hs.affInd
    simpa only [vsub_eq_sub] using h
  have hsum_sub0 : ∑ j : { j : Fin (n + 1) // j ≠ k }, c j.1 • (hs.verts j.1 - hs.verts k) = 0 := by
    have hall : ∑ j : Fin (n + 1), c j • (hs.verts j - hs.verts k) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hceq, hc1, one_smul, sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, smul_zero, zero_add] at hall
    rw [← hall]
    refine Finset.sum_bij (fun j _ => j.1)
      (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hcj0 : ∀ j : Fin (n + 1), j ≠ k → c j = 0 := fun j hjk =>
    Fintype.linearIndependent_iff.mp hlin (fun j => c j.1) hsum_sub0 ⟨j, hjk⟩
  have hck1 : c k = 1 := by
    rw [← hc1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ j ∈ Finset.univ.erase k, c j = 0 :=
      Finset.sum_eq_zero fun j hj => hcj0 j (Finset.mem_erase.mp hj).1
    linarith
  -- Pick `y ∈ s` with `w y > 0`; then `β y k = 1`, hence `y = hs.verts k`.
  have hex_y : ∃ y ∈ s, 0 < w y := by
    by_contra hno; push Not at hno
    have : ∑ y ∈ s, w y = 0 := Finset.sum_eq_zero fun y hy => le_antisymm (hno y hy) (hw0 y hy)
    linarith
  obtain ⟨y, hys, hwy_pos⟩ := hex_y
  have hβk_le1 : ∀ y' ∈ s, β y' k ≤ 1 := fun y' hy' => by
    rw [← hβ1 y' hy']
    exact Finset.single_le_sum (fun j _ => hβ0 y' hy' j) (Finset.mem_univ k)
  have hsum_rem : ∑ y' ∈ s, w y' * (1 - β y' k) = 0 := by
    calc ∑ y' ∈ s, w y' * (1 - β y' k)
        = (∑ y' ∈ s, w y') - (∑ y' ∈ s, w y' * β y' k) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 1 - c k := by rw [hw1]
      _ = 0 := by rw [hck1, sub_self]
  have hterm0 : w y * (1 - β y k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y' hy' =>
      mul_nonneg (hw0 y' hy') (sub_nonneg.mpr (hβk_le1 y' hy'))).mp hsum_rem y hys
  have hβyk1 : β y k = 1 := by
    rcases mul_eq_zero.mp hterm0 with h0 | h0
    · linarith
    · linarith
  have hβyj0 : ∀ j : Fin (n + 1), j ≠ k → β y j = 0 := by
    intro j hjk
    have hrest : ∑ j' ∈ Finset.univ.erase k, β y j' = 0 := by
      have := hβ1 y hys
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hβyk1] at this
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hβ0 y hys j').mp hrest j
      (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
  have hy_eq : y = hs.verts k := by
    rw [← hβeq y hys, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hβyk1, one_smul]
    have hrest : ∑ j ∈ Finset.univ.erase k, β y j • hs.verts j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hβyj0 j (Finset.mem_erase.mp hj).1, zero_smul]
    rw [hrest, add_zero]
  obtain ⟨v, hvM, hveq⟩ := hs_sub hys
  exact ⟨v, hvM, hveq.trans hy_eq⟩

/-- Generic extreme-ray matching at a vertex `v` of a simplex middle section:
    any finite family `step : Idx → ℤ^{n+1}` of strictly exposed generating rays of `cone(P₁ - v)`
    is in bijection with `{j : Fin (n + 1) // j ≠ k}` via positive scaling of `verts j - verts k`. -/
private lemma simplex_cone_ray_bijection (S : ParallelSlab2 P) (hs : IsMiddleSimplex S)
    (k : Fin (n + 1)) (v : Fin (n + 1) → ℤ) (hv_eq : toReal v = hs.verts k)
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (step : Idx → Fin (n + 1) → ℤ)
    (hmem : ∀ a : Idx, toReal (v + step a) ∈ slice P S.r0 1)
    (hne0 : ∀ a : Idx, toReal (step a) ≠ 0)
    (hspan : ∀ x ∈ slice P S.r0 1, ∃ c : Idx → ℝ,
      (∀ a, 0 ≤ c a) ∧ x - toReal v = ∑ a : Idx, c a • toReal (step a))
    (hexp : ∀ a : Idx, ∃ u : Fin (n + 1) → ℝ, ∀ b : Idx,
      (b = a → pairing u (toReal (step b)) = 0) ∧
      (b ≠ a → 0 < pairing u (toReal (step b)))) :
    ∃ (e : Idx ≃ { j : Fin (n + 1) // j ≠ k }) (lam : Idx → ℝ),
      ∀ a : Idx, 0 < lam a ∧ hs.verts (e a).1 - hs.verts k = lam a • toReal (step a) := by
  classical
  let Other := { j : Fin (n + 1) // j ≠ k }
  let dvec : Other → Fin (n + 1) → ℝ := fun j => hs.verts j.1 - hs.verts k
  have hlin : LinearIndependent ℝ dvec := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ hs.verts k).mp hs.affInd
    simpa only [dvec, vsub_eq_sub] using h
  have hdvec_ne0 : ∀ j : Other, dvec j ≠ 0 := fun j => hlin.ne_zero j
  -- Every `x ∈ slice P S.r0 1` expands as `x - hs.verts k = ∑ j : Other, α j • dvec j` with `α ≥ 0`.
  have hsimplex_span : ∀ x ∈ slice P S.r0 1,
      ∃ α : Other → ℝ, (∀ j, 0 ≤ α j) ∧ x - hs.verts k = ∑ j : Other, α j • dvec j := by
    intro x hx
    rw [hs.hull_eq] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := mem_convexHull_range_iff_exists_weights _ hx
    refine ⟨fun j => w j.1, fun j => hw0 j.1, ?_⟩
    have h1 : x - hs.verts k = ∑ j : Fin (n + 1), w j • (hs.verts j - hs.verts k) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwx, hw1, one_smul]
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_self, smul_zero, zero_add]
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  -- For each `a : Idx`, find `j : Other` and `lam > 0` with `dvec j = lam • toReal (step a)`.
  have hmatch : ∀ a : Idx, ∃ j : Other, ∃ lam : ℝ, 0 < lam ∧ dvec j = lam • toReal (step a) := by
    intro a
    obtain ⟨u, hu⟩ := hexp a
    have hstep_mem : toReal v + toReal (step a) ∈ slice P S.r0 1 := by
      rw [← toReal_add]; exact hmem a
    obtain ⟨α, hα0, hαeq⟩ := hsimplex_span (toReal v + toReal (step a)) hstep_mem
    rw [hv_eq, add_sub_cancel_left] at hαeq
    -- For every `j : Other`, expand `dvec j` in `step` to see `pairing u (dvec j) ≥ 0`.
    have hdj_exp : ∀ j : Other, ∃ c : Idx → ℝ, (∀ b, 0 ≤ c b) ∧ dvec j = ∑ b : Idx, c b • toReal (step b) := by
      intro j
      have hj_mem : hs.verts j.1 ∈ slice P S.r0 1 := by
        rw [hs.hull_eq]; exact subset_convexHull ℝ _ ⟨j.1, rfl⟩
      simpa only [dvec, hv_eq] using hspan (hs.verts j.1) hj_mem
    have hu_dj_nonneg : ∀ j : Other, 0 ≤ pairing u (dvec j) := by
      intro j
      obtain ⟨c, hc0, hceq⟩ := hdj_exp j
      rw [hceq, pairing_sum_right]
      refine Finset.sum_nonneg fun b _ => ?_
      rw [pairing_smul_right]
      by_cases hba : b = a
      · rw [(hu b).1 hba, mul_zero]
      · exact mul_nonneg (hc0 b) (le_of_lt ((hu b).2 hba))
    -- Pick `j : Other` with `α j > 0`.
    have hex_j : ∃ j : Other, 0 < α j := by
      by_contra hno; push Not at hno
      have h0 : toReal (step a) = 0 := by
        rw [hαeq]
        exact Finset.sum_eq_zero fun j _ => by rw [le_antisymm (hno j) (hα0 j), zero_smul]
      exact hne0 a h0
    obtain ⟨j, hαj_pos⟩ := hex_j
    have hsum0 : ∑ j' : Other, α j' * pairing u (dvec j') = 0 := by
      have h0 := congrArg (pairing u) hαeq
      rw [(hu a).1 rfl, pairing_sum_right] at h0
      simpa [pairing_smul_right] using h0.symm
    have huj0 : pairing u (dvec j) = 0 := by
      have hterm0 : α j * pairing u (dvec j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
          mul_nonneg (hα0 j') (hu_dj_nonneg j')).mp hsum0 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hαj_pos)
    obtain ⟨c, hc0, hceq⟩ := hdj_exp j
    have hsum_c0 : ∑ b : Idx, c b * pairing u (toReal (step b)) = 0 := by
      have h0 := congrArg (pairing u) hceq
      rw [huj0, pairing_sum_right] at h0
      simpa [pairing_smul_right] using h0.symm
    have hcb0 : ∀ b : Idx, b ≠ a → c b = 0 := by
      intro b hba
      have hterm0 : c b * pairing u (toReal (step b)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => by
          by_cases h : b' = a
          · rw [(hu b').1 h, mul_zero]
          · exact mul_nonneg (hc0 b') (le_of_lt ((hu b').2 h))).mp hsum_c0 b (Finset.mem_univ b)
      exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt ((hu b).2 hba))
    have hdj_eq : dvec j = c a • toReal (step a) := by
      rw [hceq, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ b ∈ Finset.univ.erase a, c b • toReal (step b) = 0 :=
        Finset.sum_eq_zero fun b hb => by rw [hcb0 b (Finset.mem_erase.mp hb).1, zero_smul]
      rw [hrest, add_zero]
    have hca_pos : 0 < c a := by
      rcases (hc0 a).eq_or_lt with h0 | hpos
      · rw [← h0, zero_smul] at hdj_eq; exact (hdvec_ne0 j hdj_eq).elim
      · exact hpos
    exact ⟨j, c a, hca_pos, hdj_eq⟩
  choose f lam hlam_pos hlam_eq using hmatch
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    obtain ⟨u, hu⟩ := hexp a₁
    have h1 : lam a₁ • toReal (step a₁) = lam a₂ • toReal (step a₂) := by
      rw [← hlam_eq a₁, heq, hlam_eq a₂]
    have hp := congrArg (pairing u) h1
    rw [pairing_smul_right, pairing_smul_right, (hu a₁).1 rfl, mul_zero] at hp
    by_contra hne
    have hpos : 0 < lam a₂ * pairing u (toReal (step a₂)) :=
      mul_pos (hlam_pos a₂) ((hu a₂).2 (Ne.symm hne))
    linarith
  have hf_surj : Function.Surjective f := by
    intro j
    have hj_mem : hs.verts j.1 ∈ slice P S.r0 1 := by
      rw [hs.hull_eq]; exact subset_convexHull ℝ _ ⟨j.1, rfl⟩
    obtain ⟨c, _, hceq⟩ := hspan (hs.verts j.1) hj_mem
    rw [hv_eq] at hceq
    have hstep_eq : ∀ b : Idx, toReal (step b) = (lam b)⁻¹ • dvec (f b) := fun b => by
      rw [hlam_eq b, smul_smul, inv_mul_cancel₀ (ne_of_gt (hlam_pos b)), one_smul]
    let coeff : Other → ℝ := fun j' =>
      ∑ b ∈ Finset.univ.filter (fun b => f b = j'), c b * (lam b)⁻¹
    have hdvec_comb : dvec j = ∑ j' : Other, coeff j' • dvec j' := by
      change hs.verts j.1 - hs.verts k = _
      rw [hceq]
      calc ∑ b : Idx, c b • toReal (step b)
          = ∑ b : Idx, (c b * (lam b)⁻¹) • dvec (f b) :=
            Finset.sum_congr rfl fun b _ => by rw [hstep_eq b, smul_smul]
        _ = ∑ j' : Other, ∑ b ∈ Finset.univ.filter (fun b => f b = j'),
              (c b * (lam b)⁻¹) • dvec (f b) :=
            (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        _ = ∑ j' : Other, coeff j' • dvec j' := by
            refine Finset.sum_congr rfl fun j' _ => ?_
            dsimp only [coeff]
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [(Finset.mem_filter.mp hb).2]
    have hcoeff_j : coeff j = 1 := by
      have h0 : ∑ j' : Other, (coeff j' - if j' = j then 1 else 0) • dvec j' = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← hdvec_comb]
        have hsing : ∑ j' : Other, (if j' = j then (1 : ℝ) else 0) • dvec j' = dvec j := by
          simp
        rw [hsing, sub_self]
      have hjj := Fintype.linearIndependent_iff.mp hlin _ h0 j
      simp at hjj; linarith
    by_contra hno; push Not at hno
    have hempty : Finset.univ.filter (fun b : Idx => f b = j) = ∅ := by
      ext b; simp [hno b]
    dsimp only [coeff] at hcoeff_j
    rw [hempty, Finset.sum_empty] at hcoeff_j
    linarith
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, lam, fun a => ⟨hlam_pos a, hlam_eq a⟩⟩

/-- **Structural lemma for simplex middle sections (`min(r, t) = 1`):**
    At any ambient middle vertex `P.vertex σ` (`D P r0 = 1`) of a simplex middle section `P₁`,
    either there is a unique descending edge (`Desc.card = 1`) or a unique ascending edge
    (`Asc.card = 1`). -/
theorem isMiddleSimplex_ambient_min_eq_one (S : ParallelSlab2 P) (hs : IsMiddleSimplex S)
    (σ : F.ConeIdx) (h1 : D P S.r0 (P.vertex σ) = 1) :
    (Finset.univ.filter fun l : Fin (n + 1) => E F S.r0 (F.edgeStep σ l) = 1).card = 1 ∨
    (Finset.univ.filter fun l : Fin (n + 1) => E F S.r0 (F.edgeStep σ l) = -1).card = 1 := by
  classical
  set Desc : Finset (Fin (n + 1)) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 1
  set Asc : Finset (Fin (n + 1)) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = -1
  set Horiz : Finset (Fin (n + 1)) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 0
  obtain ⟨hDesc_ne, hAsc_ne, hDA_step, hH_step, hcone⟩ := S.middlecone_ambient_vertex σ h1
  -- First show `P.vertex σ` is one of the simplex vertices `hs.verts k`.
  have hσ_vert : ∃ k : Fin (n + 1), toReal (P.vertex σ) = hs.verts k := by
    have hmem : toReal (P.vertex σ) ∈ convexHull ℝ (Set.range hs.verts) := by
      rw [← hs.hull_eq]; exact S.middleVertSet_mem_slice (Or.inl ⟨σ, h1, rfl⟩)
    obtain ⟨w, hw0, hw1, hweq⟩ := mem_convexHull_range_iff_exists_weights _ hmem
    -- Maximize `∑ l, pairing (ray (coneRays σ l)) x` on `P`: uniquely attained at `P.vertex σ`!
    have hex_k : ∃ k : Fin (n + 1), 0 < w k := by
      by_contra hno; push Not at hno
      have : ∑ k, w k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hno k) (hw0 k)
      linarith
    obtain ⟨k, hwk_pos⟩ := hex_k
    refine ⟨k, ?_⟩
    have hDR0 : ∀ l : Fin (n + 1), DR P (F.coneRays σ l) (hs.verts k) = 0 := by
      intro l
      have hsum0 : ∑ m : Fin (n + 1), w m * DR P (F.coneRays σ l) (hs.verts m) = 0 := by
        rw [← DR_convex_comb P (F.coneRays σ l) Finset.univ w hs.verts hw1, hweq, DR_toReal, D_tight]
        norm_num
      have hterm0 : w k * DR P (F.coneRays σ l) (hs.verts k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ => by
          have hm : hs.verts m ∈ slice P S.r0 1 := by
            rw [hs.hull_eq]; exact subset_convexHull ℝ _ ⟨m, rfl⟩
          exact mul_nonneg (hw0 m) (mem_toSet_iff_DR.mp hm.1 _)).mp hsum0 k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwk_pos)
    have hdiff0 : hs.verts k - toReal (P.vertex σ) = 0 := by
      rw [F.expand_real_in_edgeBasis σ (hs.verts k - toReal (P.vertex σ))]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl0 := hDR0 l
      unfold DR at hl0
      rw [pairing_sub_right, pairing_toReal, P.vertex_tight σ l]
      have : -(pairing (toReal (F.ray (F.coneRays σ l))) (hs.verts k) - (P.h (F.coneRays σ l) : ℝ)) = 0 := by
        linarith
      rw [this, zero_smul]
    exact (sub_eq_zero.mp hdiff0).symm
  obtain ⟨k, hk_eq⟩ := hσ_vert
  let Idx := { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕ { m : Fin (n + 1) // m ∈ Horiz }
  let step : Idx → Fin (n + 1) → ℤ := fun
    | Sum.inl ⟨⟨i, j⟩, _⟩ => F.edgeStep σ i + F.edgeStep σ j
    | Sum.inr ⟨m, _⟩ => F.edgeStep σ m
  have hDA : Disjoint Desc Asc := Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
  have hDH : Disjoint Desc Horiz := Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
  have hAH : Disjoint Asc Horiz := Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
  have hpair_inl : ∀ (l i j : Fin (n + 1)) (h : i ∈ Desc ∧ j ∈ Asc),
      -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step (Sum.inl ⟨(i, j), h⟩)))
        = (if l = i then (1 : ℝ) else 0) + (if l = j then 1 else 0) := by
    intro l i j h
    dsimp only [step]
    rw [toReal_add, pairing_add_right, pairing_toReal, pairing_toReal,
      F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
    split_ifs <;> norm_num
  have hpair_inr : ∀ (l m : Fin (n + 1)) (h : m ∈ Horiz),
      -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step (Sum.inr ⟨m, h⟩)))
        = if l = m then (1 : ℝ) else 0 := by
    intro l m h
    dsimp only [step]
    rw [pairing_toReal, F.intPairing_coneRay_edgeStep]
    split_ifs <;> norm_num
  have hpair_nonneg : ∀ (l : Fin (n + 1)) (b : Idx),
      0 ≤ -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := by
    intro l b
    rcases b with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
    · rw [hpair_inl l i j ⟨hi, hj⟩]; split_ifs <;> norm_num
    · rw [hpair_inr l m hm]; split_ifs <;> norm_num
  obtain ⟨e, _, _⟩ := simplex_cone_ray_bijection S hs k (P.vertex σ) hk_eq step
    (fun a => by
      rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
      · exact (hDA_step i hi j hj).2.1
      · exact (hH_step m hm).2.1)
    (fun a h0 => by
      rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
      · have hp := hpair_inl i i j ⟨hi, hj⟩
        rw [h0] at hp
        have hz : pairing (toReal (F.ray (F.coneRays σ i))) 0 = 0 := by simp [pairing]
        rw [hz, neg_zero] at hp
        have hij : i ≠ j := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj)
        simp [hij] at hp
      · have hp := hpair_inr m m hm
        rw [h0] at hp
        have hz : pairing (toReal (F.ray (F.coneRays σ m))) 0 = 0 := by simp [pairing]
        rw [hz, neg_zero] at hp
        simp at hp)
    (fun x hx => by
      obtain ⟨w, hw0, hxeq⟩ := hcone x hx
      let c : Idx → ℝ := fun
        | Sum.inl ⟨⟨i, j⟩, _⟩ => w i j
        | Sum.inr ⟨m, _⟩ => DR P (F.coneRays σ m) x
      refine ⟨c, fun a => ?_, ?_⟩
      · rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, _⟩
        · exact hw0 i hi j hj
        · exact mem_toSet_iff_DR.mp hx.1 _
      · rw [hxeq]
        change _ = ∑ a : { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕
            { m : Fin (n + 1) // m ∈ Horiz }, c a • toReal (step a)
        rw [Fintype.sum_sum_type]
        congr 1
        · rw [← Finset.sum_product']
          refine (Finset.sum_bij (fun p _ => p.1)
            (fun p _ => Finset.mem_product.mpr p.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun p hp => ⟨⟨p, Finset.mem_product.mp hp⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        · refine (Finset.sum_bij (fun p _ => p.1)
            (fun p _ => p.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun m hm => ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm)
    (fun a => by
      rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
      · refine ⟨∑ l ∈ (Finset.univ.erase i).erase j, -toReal (F.ray (F.coneRays σ l)), fun b => ?_⟩
        have heval : pairing (∑ l ∈ (Finset.univ.erase i).erase j, -toReal (F.ray (F.coneRays σ l)))
            (toReal (step b))
            = ∑ l ∈ (Finset.univ.erase i).erase j,
                -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := by
          rw [pairing_sum_left]
          refine Finset.sum_congr rfl fun l _ => pairing_neg_left' _ _
        rw [heval]
        constructor
        · rintro rfl
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          rw [hpair_inl l i j ⟨hi, hj⟩]; simp [hli, hlj]
        · intro hne
          have hnonneg : ∀ l ∈ (Finset.univ.erase i).erase j,
              0 ≤ -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := fun l _ =>
            hpair_nonneg l b
          rcases b with ⟨⟨i', j'⟩, hi', hj'⟩ | ⟨m', hm'⟩
          · have hneq : i' ≠ i ∨ j' ≠ j := by
              by_contra h; push Not at h
              exact hne (congrArg Sum.inl (Subtype.ext (Prod.ext h.1 h.2)))
            rcases hneq with hi'i | hj'j
            · have hi'j : i' ≠ j := fun h => Finset.disjoint_left.mp hDA hi' (h ▸ hj)
              have hmem_s : i' ∈ (Finset.univ.erase i).erase j :=
                Finset.mem_erase.mpr ⟨hi'j, Finset.mem_erase.mpr ⟨hi'i, Finset.mem_univ _⟩⟩
              have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ i')))
                  (toReal (step (Sum.inl ⟨⟨i', j'⟩, hi', hj'⟩))) := by
                rw [hpair_inl i' i' j' ⟨hi', hj'⟩]; simp; split_ifs <;> norm_num
              exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
            · have hj'i : j' ≠ i := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj')
              have hmem_s : j' ∈ (Finset.univ.erase i).erase j :=
                Finset.mem_erase.mpr ⟨hj'j, Finset.mem_erase.mpr ⟨hj'i, Finset.mem_univ _⟩⟩
              have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ j')))
                  (toReal (step (Sum.inl ⟨⟨i', j'⟩, hi', hj'⟩))) := by
                rw [hpair_inl j' i' j' ⟨hi', hj'⟩]; simp; split_ifs <;> norm_num
              exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
          · have hm'i : m' ≠ i := fun h => Finset.disjoint_left.mp hDH hi (h ▸ hm')
            have hm'j : m' ≠ j := fun h => Finset.disjoint_left.mp hAH hj (h ▸ hm')
            have hmem_s : m' ∈ (Finset.univ.erase i).erase j :=
              Finset.mem_erase.mpr ⟨hm'j, Finset.mem_erase.mpr ⟨hm'i, Finset.mem_univ _⟩⟩
            have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ m')))
                (toReal (step (Sum.inr ⟨m', hm'⟩))) := by
              rw [hpair_inr m' m' hm']; simp
            exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
      · refine ⟨∑ l ∈ Finset.univ.erase m, -toReal (F.ray (F.coneRays σ l)), fun b => ?_⟩
        have heval : pairing (∑ l ∈ Finset.univ.erase m, -toReal (F.ray (F.coneRays σ l)))
            (toReal (step b))
            = ∑ l ∈ Finset.univ.erase m,
                -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := by
          rw [pairing_sum_left]
          refine Finset.sum_congr rfl fun l _ => pairing_neg_left' _ _
        rw [heval]
        constructor
        · rintro rfl
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [hpair_inr l m hm]; simp [(Finset.mem_erase.mp hl).1]
        · intro hne
          have hnonneg : ∀ l ∈ Finset.univ.erase m,
              0 ≤ -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := fun l _ =>
            hpair_nonneg l b
          rcases b with ⟨⟨i', j'⟩, hi', hj'⟩ | ⟨m', hm'⟩
          · have hi'm : i' ≠ m := fun h => Finset.disjoint_left.mp hDH hi' (h ▸ hm)
            have hmem_s : i' ∈ Finset.univ.erase m :=
              Finset.mem_erase.mpr ⟨hi'm, Finset.mem_univ _⟩
            have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ i')))
                (toReal (step (Sum.inl ⟨⟨i', j'⟩, hi', hj'⟩))) := by
              rw [hpair_inl i' i' j' ⟨hi', hj'⟩]; simp; split_ifs <;> norm_num
            exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
          · have hm'm : m' ≠ m := fun h => hne (congrArg Sum.inr (Subtype.ext h))
            have hmem_s : m' ∈ Finset.univ.erase m :=
              Finset.mem_erase.mpr ⟨hm'm, Finset.mem_univ _⟩
            have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ m')))
                (toReal (step (Sum.inr ⟨m', hm'⟩))) := by
              rw [hpair_inr m' m' hm']; simp
            exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s))
  -- Compare cardinalities: `Desc.card * Asc.card + Horiz.card = n` and `Desc.card + Asc.card + Horiz.card = n + 1`.
  have hcard_eq : Fintype.card Idx = Fintype.card { j : Fin (n + 1) // j ≠ k } :=
    Fintype.card_congr e
  have hcard_other : Fintype.card { j : Fin (n + 1) // j ≠ k } = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  have hcard_idx : Fintype.card Idx = Desc.card * Asc.card + Horiz.card := by
    change Fintype.card ({ p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕
      { m : Fin (n + 1) // m ∈ Horiz }) = _
    rw [Fintype.card_sum]
    have h1' : Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc }
        = Desc.card * Asc.card := by
      have heq : Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc }
          = (Desc ×ˢ Asc).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun p => ⟨p.1, Finset.mem_product.mpr p.2⟩
            invFun := fun p => ⟨p.1, Finset.mem_product.mp p.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Finset.card_product]
    have h2' : Fintype.card { m : Fin (n + 1) // m ∈ Horiz } = Horiz.card :=
      Fintype.card_coe Horiz
    rw [h1', h2']
  have hcard_sum : Desc.card + Asc.card + Horiz.card = n + 1 := by
    have huniv : (Finset.univ : Finset (Fin (n + 1))) = Desc ∪ (Asc ∪ Horiz) := by
      ext l; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      rcases S.edgeStep_height_change σ l with h | h | h
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
    have htot : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
    rw [huniv, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDA, hDH⟩),
      Finset.card_union_of_disjoint hAH] at htot
    omega
  have hprod : Desc.card * Asc.card + 1 = Desc.card + Asc.card := by omega
  have hD_pos : 1 ≤ Desc.card := Finset.card_pos.mpr hDesc_ne
  have hA_pos : 1 ≤ Asc.card := Finset.card_pos.mpr hAsc_ne
  have hfac : (Desc.card - 1) * (Asc.card - 1) = 0 := by
    zify [hD_pos, hA_pos] at hprod ⊢
    nlinarith
  rcases mul_eq_zero.mp hfac with hD1 | hA1
  · left; omega
  · right; omega

/-- Per-vertex lattice basis and facet-restriction properties at every vertex `vInt k` of a
    simplex middle section `P₁`. -/
private lemma middleSimplex_vertex_basis (S : ParallelSlab2 P) (hs : IsMiddleSimplex S)
    (vInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hvInt_mem : ∀ k, vInt k ∈ S.MiddleVertSet)
    (hvInt_eq : ∀ k, toReal (vInt k) = hs.verts k)
    (k : Fin (n + 1)) :
    ∃ (e : { j : Fin (n + 1) // j ≠ k } → Fin (n + 1) → ℤ)
      (m : { j : Fin (n + 1) // j ≠ k } → ℤ),
      (∀ j, E F S.r0 (e j) = 0) ∧
      (∀ j, 1 ≤ m j ∧ vInt j.1 - vInt k = m j • e j) ∧
      (∀ w : Fin (n + 1) → ℤ, E F S.r0 w = 0 →
        ∃ c : { j : Fin (n + 1) // j ≠ k } → ℤ, w = ∑ j, c j • e j) ∧
      (∀ (r : F.RayIdx), D P r (vInt k) = 0 →
        ∀ j, -E F r (e j) = 0 ∨ -E F r (e j) = 1) ∧
      (∀ (r₁ r₂ : F.RayIdx), D P r₁ (vInt k) = 0 → D P r₂ (vInt k) = 0 →
        2 ≤ (Finset.univ.filter fun j : { j : Fin (n + 1) // j ≠ k } => -E F r₁ (e j) = 1).card →
        2 ≤ (Finset.univ.filter fun j : { j : Fin (n + 1) // j ≠ k } => -E F r₂ (e j) = 1).card →
        r₁ = r₂) := by
  classical
  rcases hvInt_mem k with ⟨σ, h1, hvk_eq⟩ | ⟨σ, j0, h0, h2, hvk_eq⟩
  · -- Ambient middle vertex `vInt k = P.vertex σ`.
    set Desc : Finset (Fin (n + 1)) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 1
    set Asc : Finset (Fin (n + 1)) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = -1
    set Horiz : Finset (Fin (n + 1)) := Finset.univ.filter fun l => E F S.r0 (F.edgeStep σ l) = 0
    obtain ⟨hDesc_ne, hAsc_ne, hDA_step, hH_step, hcone⟩ := S.middlecone_ambient_vertex σ h1
    have hmin1 : Desc.card = 1 ∨ Asc.card = 1 := isMiddleSimplex_ambient_min_eq_one S hs σ h1
    have hDA : Disjoint Desc Asc := Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
    have hDH : Disjoint Desc Horiz := Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
    have hAH : Disjoint Asc Horiz := Finset.disjoint_filter.mpr fun _ _ h1' h2' => by omega
    have hpart : ∀ l : Fin (n + 1), l ∈ Desc ∨ l ∈ Asc ∨ l ∈ Horiz := fun l => by
      rcases S.edgeStep_height_change σ l with h | h | h
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
    have htight_iff : ∀ r : F.RayIdx, D P r (P.vertex σ) = 0 ↔ ∃ l : Fin (n + 1), F.coneRays σ l = r := by
      intro r; constructor
      · intro hr0; by_contra hno; push Not at hno
        exact (sub_pos.mpr (P.vertex_strict σ r hno)).ne' hr0
      · rintro ⟨l, rfl⟩; exact D_tight P σ l
    let Idx := { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕
      { m : Fin (n + 1) // m ∈ Horiz }
    let step : Idx → Fin (n + 1) → ℤ := fun
      | Sum.inl ⟨⟨i, j⟩, _⟩ => F.edgeStep σ i + F.edgeStep σ j
      | Sum.inr ⟨m, _⟩ => F.edgeStep σ m
    have hpair_int_inl : ∀ (l i j : Fin (n + 1)) (h : i ∈ Desc ∧ j ∈ Asc),
        -E F (F.coneRays σ l) (step (Sum.inl ⟨(i, j), h⟩))
          = (if l = i then (1 : ℤ) else 0) + (if l = j then 1 else 0) := by
      intro l i j h
      dsimp only [step, E]
      rw [intPairing_add_right, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      split_ifs <;> omega
    have hpair_int_inr : ∀ (l m : Fin (n + 1)) (h : m ∈ Horiz),
        -E F (F.coneRays σ l) (step (Sum.inr ⟨m, h⟩)) = if l = m then (1 : ℤ) else 0 := by
      intro l m h
      dsimp only [step, E]
      rw [F.intPairing_coneRay_edgeStep]
      split_ifs <;> omega
    have hpair_real_inl : ∀ (l i j : Fin (n + 1)) (h : i ∈ Desc ∧ j ∈ Asc),
        -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step (Sum.inl ⟨(i, j), h⟩)))
          = (if l = i then (1 : ℝ) else 0) + (if l = j then 1 else 0) := by
      intro l i j h
      dsimp only [step]
      rw [toReal_add, pairing_add_right, pairing_toReal, pairing_toReal,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      split_ifs <;> norm_num
    have hpair_real_inr : ∀ (l m : Fin (n + 1)) (h : m ∈ Horiz),
        -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step (Sum.inr ⟨m, h⟩)))
          = if l = m then (1 : ℝ) else 0 := by
      intro l m h
      dsimp only [step]
      rw [pairing_toReal, F.intPairing_coneRay_edgeStep]
      split_ifs <;> norm_num
    have hpair_nonneg : ∀ (l : Fin (n + 1)) (b : Idx),
        0 ≤ -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := by
      intro l b
      rcases b with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
      · rw [hpair_real_inl l i j ⟨hi, hj⟩]; split_ifs <;> norm_num
      · rw [hpair_real_inr l m hm]; split_ifs <;> norm_num
    obtain ⟨bij, lam, hbij⟩ := simplex_cone_ray_bijection S hs k (vInt k) (hvInt_eq k) step
      (fun a => by
        rw [hvk_eq]
        rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
        · exact (hDA_step i hi j hj).2.1
        · exact (hH_step m hm).2.1)
      (fun a h0 => by
        rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
        · have hp := hpair_real_inl i i j ⟨hi, hj⟩
          rw [h0] at hp
          have hz : pairing (toReal (F.ray (F.coneRays σ i))) 0 = 0 := by simp [pairing]
          rw [hz, neg_zero] at hp
          have hij : i ≠ j := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj)
          simp [hij] at hp
        · have hp := hpair_real_inr m m hm
          rw [h0] at hp
          have hz : pairing (toReal (F.ray (F.coneRays σ m))) 0 = 0 := by simp [pairing]
          rw [hz, neg_zero] at hp
          simp at hp)
      (fun x hx => by
        rw [hvk_eq]
        obtain ⟨w, hw0, hxeq⟩ := hcone x hx
        let c : Idx → ℝ := fun
          | Sum.inl ⟨⟨i, j⟩, _⟩ => w i j
          | Sum.inr ⟨m, _⟩ => DR P (F.coneRays σ m) x
        refine ⟨c, fun a => ?_, ?_⟩
        · rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, _⟩
          · exact hw0 i hi j hj
          · exact mem_toSet_iff_DR.mp hx.1 _
        · rw [hxeq]
          change _ = ∑ a : { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕
              { m : Fin (n + 1) // m ∈ Horiz }, c a • toReal (step a)
          rw [Fintype.sum_sum_type]
          congr 1
          · rw [← Finset.sum_product']
            refine (Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_product.mpr p.2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, Finset.mem_product.mp hp⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)).symm
          · refine (Finset.sum_bij (fun p _ => p.1)
              (fun p _ => p.2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun m hm => ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)).symm)
      (fun a => by
        rcases a with ⟨⟨i, j⟩, hi, hj⟩ | ⟨m, hm⟩
        · refine ⟨∑ l ∈ (Finset.univ.erase i).erase j, -toReal (F.ray (F.coneRays σ l)), fun b => ?_⟩
          have heval : pairing (∑ l ∈ (Finset.univ.erase i).erase j, -toReal (F.ray (F.coneRays σ l)))
              (toReal (step b))
              = ∑ l ∈ (Finset.univ.erase i).erase j,
                  -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := by
            rw [pairing_sum_left]
            refine Finset.sum_congr rfl fun l _ => pairing_neg_left' _ _
          rw [heval]
          constructor
          · rintro rfl
            refine Finset.sum_eq_zero fun l hl => ?_
            have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
            have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            rw [hpair_real_inl l i j ⟨hi, hj⟩]; simp [hli, hlj]
          · intro hne
            have hnonneg : ∀ l ∈ (Finset.univ.erase i).erase j,
                0 ≤ -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := fun l _ =>
              hpair_nonneg l b
            rcases b with ⟨⟨i', j'⟩, hi', hj'⟩ | ⟨m', hm'⟩
            · have hneq : i' ≠ i ∨ j' ≠ j := by
                by_contra h; push Not at h
                exact hne (congrArg Sum.inl (Subtype.ext (Prod.ext h.1 h.2)))
              rcases hneq with hi'i | hj'j
              · have hi'j : i' ≠ j := fun h => Finset.disjoint_left.mp hDA hi' (h ▸ hj)
                have hmem_s : i' ∈ (Finset.univ.erase i).erase j :=
                  Finset.mem_erase.mpr ⟨hi'j, Finset.mem_erase.mpr ⟨hi'i, Finset.mem_univ _⟩⟩
                have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ i')))
                    (toReal (step (Sum.inl ⟨⟨i', j'⟩, hi', hj'⟩))) := by
                  rw [hpair_real_inl i' i' j' ⟨hi', hj'⟩]; simp; split_ifs <;> norm_num
                exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
              · have hj'i : j' ≠ i := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj')
                have hmem_s : j' ∈ (Finset.univ.erase i).erase j :=
                  Finset.mem_erase.mpr ⟨hj'j, Finset.mem_erase.mpr ⟨hj'i, Finset.mem_univ _⟩⟩
                have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ j')))
                    (toReal (step (Sum.inl ⟨⟨i', j'⟩, hi', hj'⟩))) := by
                  rw [hpair_real_inl j' i' j' ⟨hi', hj'⟩]; simp; split_ifs <;> norm_num
                exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
            · have hm'i : m' ≠ i := fun h => Finset.disjoint_left.mp hDH hi (h ▸ hm')
              have hm'j : m' ≠ j := fun h => Finset.disjoint_left.mp hAH hj (h ▸ hm')
              have hmem_s : m' ∈ (Finset.univ.erase i).erase j :=
                Finset.mem_erase.mpr ⟨hm'j, Finset.mem_erase.mpr ⟨hm'i, Finset.mem_univ _⟩⟩
              have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ m')))
                  (toReal (step (Sum.inr ⟨m', hm'⟩))) := by
                rw [hpair_real_inr m' m' hm']; simp
              exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
        · refine ⟨∑ l ∈ Finset.univ.erase m, -toReal (F.ray (F.coneRays σ l)), fun b => ?_⟩
          have heval : pairing (∑ l ∈ Finset.univ.erase m, -toReal (F.ray (F.coneRays σ l)))
              (toReal (step b))
              = ∑ l ∈ Finset.univ.erase m,
                  -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := by
            rw [pairing_sum_left]
            refine Finset.sum_congr rfl fun l _ => pairing_neg_left' _ _
          rw [heval]
          constructor
          · rintro rfl
            refine Finset.sum_eq_zero fun l hl => ?_
            rw [hpair_real_inr l m hm]; simp [(Finset.mem_erase.mp hl).1]
          · intro hne
            have hnonneg : ∀ l ∈ Finset.univ.erase m,
                0 ≤ -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (step b)) := fun l _ =>
              hpair_nonneg l b
            rcases b with ⟨⟨i', j'⟩, hi', hj'⟩ | ⟨m', hm'⟩
            · have hi'm : i' ≠ m := fun h => Finset.disjoint_left.mp hDH hi' (h ▸ hm)
              have hmem_s : i' ∈ Finset.univ.erase m :=
                Finset.mem_erase.mpr ⟨hi'm, Finset.mem_univ _⟩
              have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ i')))
                  (toReal (step (Sum.inl ⟨⟨i', j'⟩, hi', hj'⟩))) := by
                rw [hpair_real_inl i' i' j' ⟨hi', hj'⟩]; simp; split_ifs <;> norm_num
              exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s)
            · have hm'm : m' ≠ m := fun h => hne (congrArg Sum.inr (Subtype.ext h))
              have hmem_s : m' ∈ Finset.univ.erase m :=
                Finset.mem_erase.mpr ⟨hm'm, Finset.mem_univ _⟩
              have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ m')))
                  (toReal (step (Sum.inr ⟨m', hm'⟩))) := by
                rw [hpair_real_inr m' m' hm']; simp
              exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s))
    -- Reindex `step` along `bij.symm`.
    let e : { j : Fin (n + 1) // j ≠ k } → Fin (n + 1) → ℤ := fun j => step (bij.symm j)
    -- Extract integer lengths `m j` using a coordinate where `step a` has entry `1`.
    have hm_ex : ∀ j : { j : Fin (n + 1) // j ≠ k },
        ∃ mj : ℤ, 1 ≤ mj ∧ vInt j.1 - vInt k = mj • e j := by
      intro j
      set a := bij.symm j
      have ha_eq : toReal (vInt j.1 - vInt k) = lam a • toReal (step a) := by
        rw [toReal_sub, hvInt_eq j.1, hvInt_eq k]
        have := (hbij a).2
        simpa [a] using this
      have ha_pos : 0 < lam a := (hbij a).1
      -- Pick a ray coordinate `l0` where `-E F (coneRays σ l0) (step a) = 1`.
      have hl0_ex : ∃ l0 : Fin (n + 1), -E F (F.coneRays σ l0) (step a) = 1 := by
        rcases a with ⟨⟨i, j'⟩, hi, hj'⟩ | ⟨m', hm'⟩
        · refine ⟨i, ?_⟩
          have hij' : i ≠ j' := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj')
          rw [hpair_int_inl i i j' ⟨hi, hj'⟩]; simp [hij']
        · refine ⟨m', ?_⟩
          rw [hpair_int_inr m' m' hm']; simp
      obtain ⟨l0, hl0⟩ := hl0_ex
      let mj : ℤ := -E F (F.coneRays σ l0) (vInt j.1 - vInt k)
      have hlam_eq : lam a = (mj : ℝ) := by
        have hp := congrArg (fun x => -pairing (toReal (F.ray (F.coneRays σ l0))) x) ha_eq
        rw [pairing_toReal, pairing_smul_right, pairing_toReal] at hp
        have h1' : -(intPairing (F.ray (F.coneRays σ l0)) (step a) : ℝ) = 1 := by
          unfold E at hl0; exact_mod_cast hl0
        have hmj_r : (mj : ℝ) = -(intPairing (F.ray (F.coneRays σ l0)) (vInt j.1 - vInt k) : ℝ) := by
          dsimp [mj, E]; push_cast; ring
        nlinarith
      have hmj_pos : 1 ≤ mj := by
        have : (0 : ℝ) < (mj : ℝ) := by rw [← hlam_eq]; exact ha_pos
        have : 0 < mj := by exact_mod_cast this
        omega
      refine ⟨mj, hmj_pos, toReal_injective ?_⟩
      rw [ha_eq, hlam_eq, toReal_smul]
    choose m hm_spec using hm_ex
    refine ⟨e, m, ?_, hm_spec, ?_, ?_, ?_⟩
    · intro j
      dsimp only [e]
      rcases bij.symm j with ⟨⟨i, j'⟩, hi, hj'⟩ | ⟨m', hm'⟩
      · exact (hDA_step i hi j' hj').1
      · exact (hH_step m' hm').1
    · -- Lattice basis of `ker(F.ray S.r0)` using `Desc.card = 1 ∨ Asc.card = 1`.
      intro w hw0
      have hw_exp := F.expand_in_edgeBasis σ w
      let c_raw : Fin (n + 1) → ℤ := fun l => -intPairing (F.ray (F.coneRays σ l)) w
      have hw_eq : w = ∑ l : Fin (n + 1), c_raw l • F.edgeStep σ l := hw_exp
      have huniv : (Finset.univ : Finset (Fin (n + 1))) = Desc ∪ (Asc ∪ Horiz) := by
        ext l; simp only [Finset.mem_univ, Finset.mem_union, true_iff]; exact hpart l
      have hbal_w : ∑ i ∈ Desc, c_raw i = ∑ j ∈ Asc, c_raw j := by
        have hpair := congrArg (intPairing (F.ray S.r0)) hw_eq
        change E F S.r0 w = _ at hpair
        rw [hw0, intPairing_sum_right] at hpair
        have hterm : ∀ l : Fin (n + 1),
            intPairing (F.ray S.r0) (c_raw l • F.edgeStep σ l) = c_raw l * E F S.r0 (F.edgeStep σ l) :=
          fun l => intPairing_smul_right _ _ _
        simp_rw [hterm] at hpair
        rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hDA, hDH⟩),
          Finset.sum_union hAH] at hpair
        have hD : ∑ i ∈ Desc, c_raw i * E F S.r0 (F.edgeStep σ i) = ∑ i ∈ Desc, c_raw i :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_one]
        have hA : ∑ j ∈ Asc, c_raw j * E F S.r0 (F.edgeStep σ j) = -(∑ j ∈ Asc, c_raw j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]; ring
        have hH : ∑ m' ∈ Horiz, c_raw m' * E F S.r0 (F.edgeStep σ m') = 0 :=
          Finset.sum_eq_zero fun m' hm' => by rw [(Finset.mem_filter.mp hm').2, mul_zero]
        rw [hD, hA, hH] at hpair; omega
      rcases hmin1 with hD1 | hA1
      · obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hD1
        have hi0_mem : i0 ∈ Desc := by rw [hi0_eq]; simp
        have hci0 : c_raw i0 = ∑ j ∈ Asc, c_raw j := by simpa [hi0_eq] using hbal_w
        let c_idx : Idx → ℤ := fun
          | Sum.inl ⟨⟨_, j⟩, _⟩ => c_raw j
          | Sum.inr ⟨m', _⟩ => c_raw m'
        refine ⟨fun j => c_idx (bij.symm j), ?_⟩
        have hsum_eq : ∑ j : { j : Fin (n + 1) // j ≠ k }, c_idx (bij.symm j) • e j
            = ∑ a : Idx, c_idx a • step a :=
          Fintype.sum_equiv bij.symm _ _ (fun _ => rfl)
        rw [hsum_eq]
        change w = ∑ a : { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕
            { m : Fin (n + 1) // m ∈ Horiz }, c_idx a • step a
        rw [Fintype.sum_sum_type]
        have hleft : ∑ p : { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc },
              c_idx (Sum.inl p) • step (Sum.inl p)
            = ∑ j ∈ Asc, c_raw j • (F.edgeStep σ i0 + F.edgeStep σ j) := by
          refine Finset.sum_bij (fun p _ => p.1.2)
            (fun p _ => p.2.2)
            (fun p₁ _ p₂ _ h => by
              have h1' : p₁.1.1 = i0 := Finset.mem_singleton.mp (hi0_eq ▸ p₁.2.1)
              have h2' : p₂.1.1 = i0 := Finset.mem_singleton.mp (hi0_eq ▸ p₂.2.1)
              exact Subtype.ext (Prod.ext (h1'.trans h2'.symm) h))
            (fun j hj => ⟨⟨(i0, j), hi0_mem, hj⟩, Finset.mem_univ _, rfl⟩)
            (fun p _ => by
              have hp1 : p.1.1 = i0 := Finset.mem_singleton.mp (hi0_eq ▸ p.2.1)
              dsimp only [c_idx, step]; rw [hp1])
        have hright : ∑ p : { m : Fin (n + 1) // m ∈ Horiz },
              c_idx (Sum.inr p) • step (Sum.inr p)
            = ∑ m' ∈ Horiz, c_raw m' • F.edgeStep σ m' :=
          Finset.sum_bij (fun p _ => p.1) (fun p _ => p.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun m' hm' => ⟨⟨m', hm'⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hleft, hright, hw_eq, huniv,
          Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hDA, hDH⟩),
          Finset.sum_union hAH, hi0_eq, Finset.sum_singleton, hci0, Finset.sum_smul]
        simp_rw [smul_add, Finset.sum_add_distrib]
        abel
      · obtain ⟨j0, hj0_eq⟩ := Finset.card_eq_one.mp hA1
        have hj0_mem : j0 ∈ Asc := by rw [hj0_eq]; simp
        have hcj0 : c_raw j0 = ∑ i ∈ Desc, c_raw i := by simpa [hj0_eq] using hbal_w.symm
        let c_idx : Idx → ℤ := fun
          | Sum.inl ⟨⟨i, _⟩, _⟩ => c_raw i
          | Sum.inr ⟨m', _⟩ => c_raw m'
        refine ⟨fun j => c_idx (bij.symm j), ?_⟩
        have hsum_eq : ∑ j : { j : Fin (n + 1) // j ≠ k }, c_idx (bij.symm j) • e j
            = ∑ a : Idx, c_idx a • step a :=
          Fintype.sum_equiv bij.symm _ _ (fun _ => rfl)
        rw [hsum_eq]
        change w = ∑ a : { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc } ⊕
            { m : Fin (n + 1) // m ∈ Horiz }, c_idx a • step a
        rw [Fintype.sum_sum_type]
        have hleft : ∑ p : { p : Fin (n + 1) × Fin (n + 1) // p.1 ∈ Desc ∧ p.2 ∈ Asc },
              c_idx (Sum.inl p) • step (Sum.inl p)
            = ∑ i ∈ Desc, c_raw i • (F.edgeStep σ i + F.edgeStep σ j0) := by
          refine Finset.sum_bij (fun p _ => p.1.1)
            (fun p _ => p.2.1)
            (fun p₁ _ p₂ _ h => by
              have h1' : p₁.1.2 = j0 := Finset.mem_singleton.mp (hj0_eq ▸ p₁.2.2)
              have h2' : p₂.1.2 = j0 := Finset.mem_singleton.mp (hj0_eq ▸ p₂.2.2)
              exact Subtype.ext (Prod.ext h (h1'.trans h2'.symm)))
            (fun i hi => ⟨⟨(i, j0), hi, hj0_mem⟩, Finset.mem_univ _, rfl⟩)
            (fun p _ => by
              have hp2 : p.1.2 = j0 := Finset.mem_singleton.mp (hj0_eq ▸ p.2.2)
              dsimp only [c_idx, step]; rw [hp2])
        have hright : ∑ p : { m : Fin (n + 1) // m ∈ Horiz },
              c_idx (Sum.inr p) • step (Sum.inr p)
            = ∑ m' ∈ Horiz, c_raw m' • F.edgeStep σ m' :=
          Finset.sum_bij (fun p _ => p.1) (fun p _ => p.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun m' hm' => ⟨⟨m', hm'⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hleft, hright, hw_eq, huniv,
          Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hDA, hDH⟩),
          Finset.sum_union hAH, hj0_eq, Finset.sum_singleton, hcj0, Finset.sum_smul]
        simp_rw [smul_add, Finset.sum_add_distrib]
        abel
    · -- `-E F r (e j) ∈ {0, 1}` for every vanishing ambient facet `r`.
      intro r hr0 j
      rw [hvk_eq] at hr0
      obtain ⟨l, rfl⟩ := (htight_iff r).mp hr0
      dsimp only [e]
      rcases bij.symm j with ⟨⟨i, j'⟩, hi, hj'⟩ | ⟨m', hm'⟩
      · rw [hpair_int_inl l i j' ⟨hi, hj'⟩]
        have hij' : i ≠ j' := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj')
        by_cases hli : l = i
        · subst hli; simp [hij']
        · by_cases hlj : l = j'
          · subst hlj; simp [hli]
          · simp [hli, hlj]
      · rw [hpair_int_inr l m' hm']; split_ifs <;> simp
    · -- At most one vanishing ambient facet has `≥ 2` steps where `-E F r = 1`.
      intro r₁ r₂ hr₁ hr₂ hcard₁ hcard₂
      rw [hvk_eq] at hr₁ hr₂
      obtain ⟨l₁, rfl⟩ := (htight_iff r₁).mp hr₁
      obtain ⟨l₂, rfl⟩ := (htight_iff r₂).mp hr₂
      have hcard_idx : ∀ l : Fin (n + 1),
          (Finset.univ.filter fun j : { j : Fin (n + 1) // j ≠ k } => -E F (F.coneRays σ l) (e j) = 1).card
          = (Finset.univ.filter fun a : Idx => -E F (F.coneRays σ l) (step a) = 1).card := by
        intro l
        refine Finset.card_bij (fun j _ => bij.symm j)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => bij.symm.injective h)
          (fun a ha => ⟨bij a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [e] using (Finset.mem_filter.mp ha).2⟩, by simp⟩)
      rw [hcard_idx l₁] at hcard₁
      rw [hcard_idx l₂] at hcard₂
      -- Any `l` with `card ≥ 2` must be the unique element of the singleton side (`Desc` or `Asc`)!
      have huniq : ∀ l : Fin (n + 1),
          2 ≤ (Finset.univ.filter fun a : Idx => -E F (F.coneRays σ l) (step a) = 1).card →
          (l ∈ Desc ∧ Desc.card = 1 ∧ 2 ≤ Asc.card) ∨ (l ∈ Asc ∧ Asc.card = 1 ∧ 2 ≤ Desc.card) := by
        intro l hcl
        have hle1_H : l ∈ Horiz → False := by
          intro hlH
          have hsub : (Finset.univ.filter fun a : Idx => -E F (F.coneRays σ l) (step a) = 1)
              ⊆ {Sum.inr ⟨l, hlH⟩} := by
            intro a ha
            have h1' := (Finset.mem_filter.mp ha).2
            rcases a with ⟨⟨i, j'⟩, hi, hj'⟩ | ⟨m', hm'⟩
            · rw [hpair_int_inl l i j' ⟨hi, hj'⟩] at h1'
              have hli : l ≠ i := fun h => Finset.disjoint_left.mp hDH hi (h ▸ hlH)
              have hlj : l ≠ j' := fun h => Finset.disjoint_left.mp hAH hj' (h ▸ hlH)
              simp [hli, hlj] at h1'
            · rw [hpair_int_inr l m' hm'] at h1'
              have hlm : l = m' := by by_contra hne; simp [hne] at h1'
              subst hlm; simp
          have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
          omega
        have hle_D : ∀ i ∈ Desc,
            (Finset.univ.filter fun a : Idx => -E F (F.coneRays σ i) (step a) = 1).card ≤ Asc.card := by
          intro i hi
          have hbij_le : (Finset.univ.filter fun a : Idx => -E F (F.coneRays σ i) (step a) = 1).card
              ≤ Asc.card := by
            refine Finset.card_le_card_of_injOn
              (fun a => match a with | Sum.inl ⟨⟨_, j'⟩, _⟩ => j' | Sum.inr ⟨m', _⟩ => m') ?_ ?_
            · intro a ha
              have h1' := (Finset.mem_filter.mp ha).2
              rcases a with ⟨⟨i', j'⟩, hi', hj'⟩ | ⟨m', hm'⟩
              · exact hj'
              · rw [hpair_int_inr i m' hm'] at h1'
                have him : i ≠ m' := fun h => Finset.disjoint_left.mp hDH hi (h ▸ hm')
                simp [him] at h1'
            · intro a₁ ha₁ a₂ ha₂ heq
              have h1' := (Finset.mem_filter.mp ha₁).2
              have h2' := (Finset.mem_filter.mp ha₂).2
              rcases a₁ with ⟨⟨i₁, j₁⟩, hi₁, hj₁⟩ | ⟨m₁, hm₁⟩ <;>
              rcases a₂ with ⟨⟨i₂, j₂⟩, hi₂, hj₂⟩ | ⟨m₂, hm₂⟩
              · rw [hpair_int_inl i i₁ j₁ ⟨hi₁, hj₁⟩] at h1'
                rw [hpair_int_inl i i₂ j₂ ⟨hi₂, hj₂⟩] at h2'
                have hij₁ : i ≠ j₁ := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj₁)
                have hij₂ : i ≠ j₂ := fun h => Finset.disjoint_left.mp hDA hi (h ▸ hj₂)
                have hi1 : i = i₁ := by by_contra hne; simp [hne, hij₁] at h1'
                have hi2 : i = i₂ := by by_contra hne; simp [hne, hij₂] at h2'
                exact congrArg Sum.inl (Subtype.ext (Prod.ext (hi1.symm.trans hi2) heq))
              · rw [hpair_int_inr i m₂ hm₂] at h2'
                have him : i ≠ m₂ := fun h => Finset.disjoint_left.mp hDH hi (h ▸ hm₂)
                simp [him] at h2'
              · rw [hpair_int_inr i m₁ hm₁] at h1'
                have him : i ≠ m₁ := fun h => Finset.disjoint_left.mp hDH hi (h ▸ hm₁)
                simp [him] at h1'
              · rw [hpair_int_inr i m₁ hm₁] at h1'
                have him : i ≠ m₁ := fun h => Finset.disjoint_left.mp hDH hi (h ▸ hm₁)
                simp [him] at h1'
          exact hbij_le
        have hle_A : ∀ j' ∈ Asc,
            (Finset.univ.filter fun a : Idx => -E F (F.coneRays σ j') (step a) = 1).card ≤ Desc.card := by
          intro j' hj'
          refine Finset.card_le_card_of_injOn
            (fun a => match a with | Sum.inl ⟨⟨i', _⟩, _⟩ => i' | Sum.inr ⟨m', _⟩ => m') ?_ ?_
          · intro a ha
            have h1' := (Finset.mem_filter.mp ha).2
            rcases a with ⟨⟨i', j''⟩, hi', hj''⟩ | ⟨m', hm'⟩
            · exact hi'
            · rw [hpair_int_inr j' m' hm'] at h1'
              have hjm : j' ≠ m' := fun h => Finset.disjoint_left.mp hAH hj' (h ▸ hm')
              simp [hjm] at h1'
          · intro a₁ ha₁ a₂ ha₂ heq
            have h1' := (Finset.mem_filter.mp ha₁).2
            have h2' := (Finset.mem_filter.mp ha₂).2
            rcases a₁ with ⟨⟨i₁, j₁⟩, hi₁, hj₁⟩ | ⟨m₁, hm₁⟩ <;>
            rcases a₂ with ⟨⟨i₂, j₂⟩, hi₂, hj₂⟩ | ⟨m₂, hm₂⟩
            · rw [hpair_int_inl j' i₁ j₁ ⟨hi₁, hj₁⟩] at h1'
              rw [hpair_int_inl j' i₂ j₂ ⟨hi₂, hj₂⟩] at h2'
              have hji₁ : j' ≠ i₁ := fun h => Finset.disjoint_left.mp hDA hi₁ (h ▸ hj')
              have hji₂ : j' ≠ i₂ := fun h => Finset.disjoint_left.mp hDA hi₂ (h ▸ hj')
              have hj1 : j' = j₁ := by by_contra hne; simp [hji₁, hne] at h1'
              have hj2 : j' = j₂ := by by_contra hne; simp [hji₂, hne] at h2'
              exact congrArg Sum.inl (Subtype.ext (Prod.ext heq (hj1.symm.trans hj2)))
            · rw [hpair_int_inr j' m₂ hm₂] at h2'
              have hjm : j' ≠ m₂ := fun h => Finset.disjoint_left.mp hAH hj' (h ▸ hm₂)
              simp [hjm] at h2'
            · rw [hpair_int_inr j' m₁ hm₁] at h1'
              have hjm : j' ≠ m₁ := fun h => Finset.disjoint_left.mp hAH hj' (h ▸ hm₁)
              simp [hjm] at h1'
            · rw [hpair_int_inr j' m₁ hm₁] at h1'
              have hjm : j' ≠ m₁ := fun h => Finset.disjoint_left.mp hAH hj' (h ▸ hm₁)
              simp [hjm] at h1'
        rcases hpart l with hlD | hlA | hlH
        · have hA2 : 2 ≤ Asc.card := hcl.trans (hle_D l hlD)
          have hD1 : Desc.card = 1 := hmin1.resolve_right (by omega)
          exact Or.inl ⟨hlD, hD1, hA2⟩
        · have hD2 : 2 ≤ Desc.card := hcl.trans (hle_A l hlA)
          have hA1 : Asc.card = 1 := hmin1.resolve_left (by omega)
          exact Or.inr ⟨hlA, hA1, hD2⟩
        · exact (hle1_H hlH).elim
      rcases huniq l₁ hcard₁ with ⟨hl₁D, hD1, hA2⟩ | ⟨hl₁A, hA1, hD2⟩ <;>
      rcases huniq l₂ hcard₂ with ⟨hl₂D, _, _⟩ | ⟨hl₂A, _, _⟩
      · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hD1
        have e1 : l₁ = i0 := Finset.mem_singleton.mp (hi0 ▸ hl₁D)
        have e2 : l₂ = i0 := Finset.mem_singleton.mp (hi0 ▸ hl₂D)
        rw [e1, e2]
      · omega
      · omega
      · obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hA1
        have e1 : l₁ = j0 := Finset.mem_singleton.mp (hj0 ▸ hl₁A)
        have e2 : l₂ = j0 := Finset.mem_singleton.mp (hj0 ▸ hl₂A)
        rw [e1, e2]
  · -- Direct edge crossing `vInt k = P.vertex σ + F.edgeStep σ j0`.
    obtain ⟨hj0_r0, _, hlen2⟩ := S.edge_crossing_params σ j0 h0 h2
    obtain ⟨hsteps, hcone⟩ := S.middlecone_direct_crossing σ j0 h0 h2
    have htight_iff : ∀ r : F.RayIdx, D P r (vInt k) = 0 ↔ ∃ l : Fin (n + 1), l ≠ j0 ∧ F.coneRays σ l = r := by
      intro r; rw [hvk_eq]; constructor
      · intro hr0
        have hmid : 2 * D P r (P.vertex σ + F.edgeStep σ j0)
            = D P r (P.vertex σ) + D P r (P.vertex (F.adj σ j0)) := by
          rw [P.vertex_adj_eq σ j0, hlen2]; simp only [D_add, E_smul]; ring
        have hσ_ge : 0 ≤ D P r (P.vertex σ) := InP.vert P σ r
        have hτ_ge : 0 ≤ D P r (P.vertex (F.adj σ j0)) := InP.vert P (F.adj σ j0) r
        have hσ0 : D P r (P.vertex σ) = 0 := by omega
        have hτ0 : D P r (P.vertex (F.adj σ j0)) = 0 := by omega
        have hex : ∃ l : Fin (n + 1), F.coneRays σ l = r := by
          by_contra hno; push Not at hno
          exact (sub_pos.mpr (P.vertex_strict σ r hno)).ne' hσ0
        obtain ⟨l, rfl⟩ := hex
        have hne : l ≠ j0 := by
          rintro rfl
          exact (sub_pos.mpr (P.vertex_strict (F.adj σ l) (F.coneRays σ l) (F.adj_not_mem σ l))).ne' hτ0
        exact ⟨l, hne, rfl⟩
      · rintro ⟨l, hne, rfl⟩
        rw [D_add, D_tight]
        have hE : E F (F.coneRays σ l) (F.edgeStep σ j0) = 0 := by
          unfold E; rw [F.intPairing_coneRay_edgeStep σ l j0, ite_eq_right hne]
        omega
    let Idx := { l : Fin (n + 1) // l ≠ j0 }
    let step : Idx → Fin (n + 1) → ℤ := fun l => F.edgeStep σ l.1
    obtain ⟨bij, lam, hbij⟩ := simplex_cone_ray_bijection S hs k (vInt k) (hvInt_eq k) step
      (fun a => by rw [hvk_eq]; exact (hsteps a.1 a.2).2.1)
      (fun a h0' => by
        have hp := congrArg (pairing (toReal (F.ray (F.coneRays σ a.1)))) h0'
        rw [pairing_toReal, F.intPairing_coneRay_edgeStep] at hp
        have hz : pairing (toReal (F.ray (F.coneRays σ a.1))) 0 = 0 := by simp [pairing]
        rw [hz] at hp; simp at hp)
      (fun x hx => by
        refine ⟨fun a => DR P (F.coneRays σ a.1) x, fun a => mem_toSet_iff_DR.mp hx.1 _, ?_⟩
        rw [hvk_eq, hcone x hx]
        refine Finset.sum_bij (fun l hl => ⟨l, (Finset.mem_erase.mp hl).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun a _ => ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun _ _ => rfl))
      (fun a => by
        refine ⟨∑ l ∈ (Finset.univ.erase j0).erase a.1, -toReal (F.ray (F.coneRays σ l)), fun b => ?_⟩
        have heval : pairing (∑ l ∈ (Finset.univ.erase j0).erase a.1, -toReal (F.ray (F.coneRays σ l)))
            (toReal (step b))
            = ∑ l ∈ (Finset.univ.erase j0).erase a.1,
                -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (F.edgeStep σ b.1)) := by
          rw [pairing_sum_left]
          refine Finset.sum_congr rfl fun l _ => pairing_neg_left' _ _
        rw [heval]
        constructor
        · rintro rfl
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [pairing_toReal, F.intPairing_coneRay_edgeStep, ite_eq_right (Finset.mem_erase.mp hl).1]
          simp
        · intro hne
          have hba : b.1 ≠ a.1 := fun h => hne (Subtype.ext h)
          have hmem_s : b.1 ∈ (Finset.univ.erase j0).erase a.1 :=
            Finset.mem_erase.mpr ⟨hba, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩⟩
          have hnonneg : ∀ l ∈ (Finset.univ.erase j0).erase a.1,
              0 ≤ -pairing (toReal (F.ray (F.coneRays σ l))) (toReal (F.edgeStep σ b.1)) := fun l _ => by
            rw [pairing_toReal, F.intPairing_coneRay_edgeStep]; split_ifs <;> norm_num
          have hpos_t : 0 < -pairing (toReal (F.ray (F.coneRays σ b.1))) (toReal (F.edgeStep σ b.1)) := by
            rw [pairing_toReal, F.intPairing_coneRay_edgeStep]; simp
          exact lt_of_lt_of_le hpos_t (Finset.single_le_sum hnonneg hmem_s))
    let e : { j : Fin (n + 1) // j ≠ k } → Fin (n + 1) → ℤ := fun j => step (bij.symm j)
    have hm_ex : ∀ j : { j : Fin (n + 1) // j ≠ k },
        ∃ mj : ℤ, 1 ≤ mj ∧ vInt j.1 - vInt k = mj • e j := by
      intro j
      set a := bij.symm j
      have ha_eq : toReal (vInt j.1 - vInt k) = lam a • toReal (F.edgeStep σ a.1) := by
        rw [toReal_sub, hvInt_eq j.1, hvInt_eq k]
        simpa [a, step] using (hbij a).2
      let mj : ℤ := -E F (F.coneRays σ a.1) (vInt j.1 - vInt k)
      have hlam_eq : lam a = (mj : ℝ) := by
        have hp := congrArg (fun x => -pairing (toReal (F.ray (F.coneRays σ a.1))) x) ha_eq
        rw [pairing_toReal, pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep] at hp
        simp only [ite_true, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg] at hp
        dsimp [mj, E]; push_cast; linarith
      have hmj_pos : 1 ≤ mj := by
        have : (0 : ℝ) < (mj : ℝ) := by rw [← hlam_eq]; exact (hbij a).1
        have : 0 < mj := by exact_mod_cast this
        omega
      refine ⟨mj, hmj_pos, toReal_injective ?_⟩
      rw [ha_eq, hlam_eq, toReal_smul]
    choose m hm_spec using hm_ex
    refine ⟨e, m, ?_, hm_spec, ?_, ?_, ?_⟩
    · intro j; exact (hsteps (bij.symm j).1 (bij.symm j).2).1
    · intro w hw0
      have hw_exp := F.expand_in_edgeBasis σ w
      let c_raw : Fin (n + 1) → ℤ := fun l => -intPairing (F.ray (F.coneRays σ l)) w
      have hcj0 : c_raw j0 = 0 := by
        dsimp [c_raw]; rw [hj0_r0]; change -E F S.r0 w = 0; rw [hw0]; simp
      refine ⟨fun j => c_raw (bij.symm j).1, ?_⟩
      have hsum_eq : ∑ j : { j : Fin (n + 1) // j ≠ k }, c_raw (bij.symm j).1 • e j
          = ∑ a : Idx, c_raw a.1 • F.edgeStep σ a.1 :=
        Fintype.sum_equiv bij.symm _ _ (fun _ => rfl)
      rw [hsum_eq, hw_exp, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      change c_raw j0 • F.edgeStep σ j0 + ∑ l ∈ Finset.univ.erase j0, c_raw l • F.edgeStep σ l = _
      rw [hcj0, zero_smul, zero_add]
      refine Finset.sum_bij (fun l hl => ⟨l, (Finset.mem_erase.mp hl).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun a _ => ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    · intro r hr0 j
      obtain ⟨l, _, rfl⟩ := (htight_iff r).mp hr0
      dsimp only [e, step, E]
      rw [F.intPairing_coneRay_edgeStep]
      split_ifs <;> simp
    · -- At a direct crossing, EVERY vanishing facet has `card = 1`, so `card ≥ 2` is impossible!
      intro r₁ _ hr₁ _ hcard₁ _
      obtain ⟨l₁, hl₁_ne, rfl⟩ := (htight_iff r₁).mp hr₁
      have hsub : (Finset.univ.filter fun j : { j : Fin (n + 1) // j ≠ k } =>
            -E F (F.coneRays σ l₁) (e j) = 1) ⊆ {bij ⟨l₁, hl₁_ne⟩} := by
        intro j hj
        have h1' := (Finset.mem_filter.mp hj).2
        dsimp only [e, step, E] at h1'
        rw [F.intPairing_coneRay_edgeStep] at h1'
        have heq : l₁ = (bij.symm j).1 := by by_contra hne; simp [hne] at h1'
        have : bij.symm j = ⟨l₁, hl₁_ne⟩ := Subtype.ext heq.symm
        simp [← this]
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      omega

/-- **Proposition `narrow`(2) (Dimension-generic):**
    Let `P` have parallel opposite facets `r0, r1` of width `2` whose middle section
    `P₁ = slice P r0 1` is an `n`-simplex (`n = d - 1`). Then for any common-fan partner `Q`
    (of width `C = Q.h r0 + Q.h r1`) and any lattice target `z ∈ (P + Q) ∩ ℤ^{n+1}` with
    `1 ≤ D (P + Q) r0 z ≤ C + 1`, we have `Split P Q z`. -/
theorem narrow_simplex_middle_split (S : ParallelSlab2 P) (hs : IsMiddleSimplex S)
    (Q : SmoothPolytopeD F) (z : Fin (n + 1) → ℤ) (hz : InP (P.add Q) z)
    (hH1 : 1 ≤ D (P.add Q) S.r0 z) (hH2 : D (P.add Q) S.r0 z ≤ Q.h S.r0 + Q.h S.r1 + 1) :
    Split P Q z := by
  classical
  -- Step 1: Extract the lattice vertices `vInt : Fin (n + 1) → Fin (n + 1) → ℤ` of `P₁`.
  have hv_ex := isMiddleSimplex_verts_mem_middleVertSet S hs
  choose vInt hvInt_mem hvInt_eq using hv_ex
  -- Handle `n = 0` directly (1D slab of length 2: `P₁ = {vInt 0}`).
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hH1r : (1 : ℝ) ≤ (D (P.add Q) S.r0 z : ℝ) := by exact_mod_cast hH1
    have hH2r : (D (P.add Q) S.r0 z : ℝ) ≤ (Q.h S.r0 + Q.h S.r1 : ℝ) + 1 := by
      have : ((D (P.add Q) S.r0 z : ℤ) : ℝ) ≤ ((Q.h S.r0 + Q.h S.r1 + 1 : ℤ) : ℝ) := by
        exact_mod_cast hH2
      push_cast at this; linarith
    have hz_slice : toReal z ∈ slice (P.add Q) S.r0 (D (P.add Q) S.r0 z : ℝ) := by
      rw [mem_slice_iff_DR, DR_toReal]; exact ⟨inP_iff.mp hz, rfl⟩
    rw [S.slab2_slice_add Q (D (P.add Q) S.r0 z : ℝ) hH1r hH2r] at hz_slice
    obtain ⟨xP, hxP, xQ, hxQ, hsum⟩ := hz_slice
    rw [hs.hull_eq] at hxP
    obtain ⟨lam, _, hlam1, hlam_eq⟩ := mem_convexHull_range_iff_exists_weights _ hxP
    have hxP_eq : xP = toReal (vInt 0) := by
      rw [← hlam_eq, Fin.sum_univ_one]
      have h0 : lam 0 = 1 := by simpa using hlam1
      rw [h0, one_smul, hvInt_eq 0]
    have hxQ_eq : xQ = toReal (z - vInt 0) := by
      rw [toReal_sub, ← hxP_eq]; ext k
      have hk := congrFun hsum k; simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; linarith
    refine ⟨vInt 0, z - vInt 0, inP_iff.mpr (S.middleVertSet_mem_slice (hvInt_mem 0)).1,
      inP_iff.mpr (hxQ_eq ▸ hxQ.1), by abel⟩
  -- Step 2 (`n ≥ 1`): Extract per-vertex lattice bases and prove all edge lengths equal `A ≥ 1`.
  have hbasis := middleSimplex_vertex_basis S hs vInt hvInt_mem hvInt_eq
  choose eVert mVert heVert_ker hmVert heVert_span heVert_step heVert_uniq using hbasis
  -- Show `mVert k₁ j₁ = mVert k₂ j₂` for all edges! First prove `mVert 0 i = mVert 0 j`.
  let b0 : Fin n → Fin (n + 1) → ℤ := fun i => eVert 0 ⟨i.succ, Fin.succ_ne_zero i⟩
  let a0 : Fin n → ℤ := fun i => mVert 0 ⟨i.succ, Fin.succ_ne_zero i⟩
  have ha0_pos : ∀ i : Fin n, 1 ≤ a0 i := fun i => (hmVert 0 ⟨i.succ, Fin.succ_ne_zero i⟩).1
  have ha0_eq : ∀ i : Fin n, vInt i.succ - vInt 0 = a0 i • b0 i := fun i =>
    (hmVert 0 ⟨i.succ, Fin.succ_ne_zero i⟩).2
  have hb0_lin : LinearIndependent ℝ (fun i : Fin n => toReal (b0 i)) := by
    have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ hs.verts 0).mp hs.affInd
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ j : { j : Fin (n + 1) // j ≠ 0 },
        (g (j.1.pred j.2) * (a0 (j.1.pred j.2) : ℝ)⁻¹) • (hs.verts j.1 -ᵥ hs.verts 0) = 0 := by
      rw [← hg]
      refine Finset.sum_bij (fun j _ => j.1.pred j.2)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Subtype.ext (by
          have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this))
        (fun i' _ => ⟨⟨i'.succ, Fin.succ_ne_zero i'⟩, Finset.mem_univ _, by simp⟩)
        (fun j _ => ?_)
      have hpred : (j.1.pred j.2).succ = j.1 := Fin.succ_pred j.1 j.2
      have hsub : hs.verts j.1 -ᵥ hs.verts 0 = (a0 (j.1.pred j.2) : ℝ) • toReal (b0 (j.1.pred j.2)) := by
        rw [vsub_eq_sub, ← hvInt_eq j.1, ← hvInt_eq 0, ← toReal_sub]
        conv_lhs => rw [← hpred]
        rw [ha0_eq, toReal_smul]
      rw [hsub, smul_smul, mul_assoc, inv_mul_cancel₀ (by
        have : (1 : ℝ) ≤ (a0 (j.1.pred j.2) : ℝ) := by exact_mod_cast ha0_pos _
        linarith), mul_one]
    have hi := Fintype.linearIndependent_iff.mp hlin _ h0 ⟨i.succ, Fin.succ_ne_zero i⟩
    have ha_ne : (a0 i : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by
      have : (1 : ℝ) ≤ (a0 i : ℝ) := by exact_mod_cast ha0_pos i
      linarith)
    have : g i * (a0 i : ℝ)⁻¹ = 0 := by simpa using hi
    exact (mul_eq_zero.mp this).resolve_right ha_ne
  -- Divisibility `a0 j ∣ a0 i` for all `i ≠ j` by expanding `b0 j` in the lattice basis at `i.succ`.
  have ha0_dvd : ∀ i j : Fin n, a0 j ∣ a0 i := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact dvd_refl _
    · -- Express `b0 j` in the lattice basis `eVert i.succ`.
      have hker : E F S.r0 (b0 j) = 0 := heVert_ker 0 ⟨j.succ, Fin.succ_ne_zero j⟩
      obtain ⟨c, hc_eq⟩ := heVert_span i.succ (b0 j) hker
      -- Express each `eVert i.succ l` in `toReal (b0 ·)` using `vInt l - vInt i.succ = m • eVert`.
      have he_in_b0 : ∀ l : { l : Fin (n + 1) // l ≠ i.succ },
          toReal (eVert i.succ l) =
            (mVert i.succ l : ℝ)⁻¹ •
              ((if h0 : l.1 = 0 then (0 : Fin (n + 1) → ℝ)
                else (a0 (l.1.pred h0) : ℝ) • toReal (b0 (l.1.pred h0)))
               - (a0 i : ℝ) • toReal (b0 i)) := by
        intro l
        have hm := (hmVert i.succ l).2
        have hm_pos : (1 : ℝ) ≤ (mVert i.succ l : ℝ) := by exact_mod_cast (hmVert i.succ l).1
        have hm_ne : (mVert i.succ l : ℝ) ≠ 0 := by linarith
        have h1 : toReal (vInt l.1 - vInt i.succ) = (mVert i.succ l : ℝ) • toReal (eVert i.succ l) := by
          rw [hm, toReal_smul]
        have h2 : toReal (vInt l.1 - vInt i.succ)
            = toReal (vInt l.1 - vInt 0) - toReal (vInt i.succ - vInt 0) := by
          rw [toReal_sub, toReal_sub, toReal_sub]; abel
        rw [h2, ha0_eq i, toReal_smul] at h1
        have hl_val : toReal (vInt l.1 - vInt 0) =
            if h0 : l.1 = 0 then 0 else (a0 (l.1.pred h0) : ℝ) • toReal (b0 (l.1.pred h0)) := by
          by_cases h0 : l.1 = 0
          · rw [dite_eq_left h0, h0, sub_self, toReal_zero]
          · rw [dite_eq_right h0]
            have hp : (l.1.pred h0).succ = l.1 := Fin.succ_pred l.1 h0
            conv_lhs => rw [← hp]
            rw [ha0_eq, toReal_smul]
        rw [hl_val] at h1
        rw [h1, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
      -- Equate the `b0 j` coefficient of `toReal (b0 j) = ∑ l, c l • toReal (eVert i.succ l)`.
      let coeff_b0 : Fin n → ℝ := fun r =>
        if h : r = i then
          ∑ l : { l : Fin (n + 1) // l ≠ i.succ }, -(c l : ℝ) * (mVert i.succ l : ℝ)⁻¹ * (a0 i : ℝ)
        else
          (c ⟨r.succ, fun heq => h (Fin.succ_injective _ heq)⟩ : ℝ) *
            (mVert i.succ ⟨r.succ, fun heq => h (Fin.succ_injective _ heq)⟩ : ℝ)⁻¹ * (a0 r : ℝ)
      have hlin_comb : toReal (b0 j) = ∑ r : Fin n, coeff_b0 r • toReal (b0 r) := by
        have hreal : toReal (b0 j) = ∑ l : { l : Fin (n + 1) // l ≠ i.succ },
            (c l : ℝ) • toReal (eVert i.succ l) := by
          conv_lhs => rw [hc_eq]
          rw [toReal_sum]
          exact Finset.sum_congr rfl fun l _ => toReal_smul _ _
        rw [hreal]
        simp_rw [he_in_b0, smul_smul, smul_sub, Finset.sum_sub_distrib]
        -- Split `∑ l, ...` into `l = 0` and `l = r.succ` (`r ≠ i`).
        have hpos_part : ∑ l : { l : Fin (n + 1) // l ≠ i.succ },
              ((c l : ℝ) * (mVert i.succ l : ℝ)⁻¹) •
                (if h0 : l.1 = 0 then (0 : Fin (n + 1) → ℝ)
                 else (a0 (l.1.pred h0) : ℝ) • toReal (b0 (l.1.pred h0)))
            = ∑ r ∈ Finset.univ.erase i, coeff_b0 r • toReal (b0 r) := by
          let z0 : { l : Fin (n + 1) // l ≠ i.succ } := ⟨0, (Fin.succ_ne_zero i).symm⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
          have hz0_term : ((c z0 : ℝ) * (mVert i.succ z0 : ℝ)⁻¹) •
              (if h0 : z0.1 = 0 then (0 : Fin (n + 1) → ℝ)
               else (a0 (z0.1.pred h0) : ℝ) • toReal (b0 (z0.1.pred h0))) = 0 := by
            simp [z0]
          rw [hz0_term, zero_add]
          refine Finset.sum_bij (fun (l : { l : Fin (n + 1) // l ≠ i.succ }) hl =>
              l.1.pred (fun h0 => (Finset.mem_erase.mp hl).1 (Subtype.ext h0)))
            (fun l hl => Finset.mem_erase.mpr ⟨fun h => l.2 (by
              have := congrArg Fin.succ h
              simpa [Fin.succ_pred] using this), Finset.mem_univ _⟩)
            (fun l₁ hl₁ l₂ hl₂ h => Subtype.ext (by
              have h1' : l₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hl₁).1 (Subtype.ext h0)
              have h2' : l₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hl₂).1 (Subtype.ext h0)
              have := congrArg Fin.succ h
              simpa [Fin.succ_pred l₁.1 h1', Fin.succ_pred l₂.1 h2'] using this))
            (fun r hr => ⟨⟨r.succ, fun h => (Finset.mem_erase.mp hr).1 (Fin.succ_injective _ h)⟩,
              Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero r (congrArg Subtype.val h), Finset.mem_univ _⟩,
              Fin.pred_succ r⟩)
            (fun l hl => ?_)
          have hl0 : l.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hl).1 (Subtype.ext h0)
          have hri : l.1.pred hl0 ≠ i := fun h => l.2 (by
            have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this)
          rw [dite_eq_right hl0, smul_smul]
          dsimp only [coeff_b0]
          rw [dite_eq_right hri]
          have heq_sub : (⟨(l.1.pred hl0).succ, fun h => hri (Fin.succ_injective _ h)⟩ :
              { l : Fin (n + 1) // l ≠ i.succ }) = l := Subtype.ext (Fin.succ_pred l.1 hl0)
          rw [heq_sub]
        have hneg_part : ∑ l : { l : Fin (n + 1) // l ≠ i.succ },
              ((c l : ℝ) * (mVert i.succ l : ℝ)⁻¹) • ((a0 i : ℝ) • toReal (b0 i))
            = -(coeff_b0 i • toReal (b0 i)) := by
          dsimp only [coeff_b0]
          rw [dite_eq_left rfl, ← neg_smul, ← Finset.sum_neg_distrib, Finset.sum_smul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_smul]; congr 1; ring
        rw [hpos_part, hneg_part, sub_neg_eq_add, add_comm (∑ r ∈ Finset.univ.erase i, _)]
        exact Finset.add_sum_erase Finset.univ (fun r => coeff_b0 r • toReal (b0 r)) (Finset.mem_univ i)
      have hj_coeff : coeff_b0 j = 1 := by
        have h0 : ∑ r : Fin n, (coeff_b0 r - if r = j then 1 else 0) • toReal (b0 r) = 0 := by
          simp_rw [sub_smul, Finset.sum_sub_distrib, ← hlin_comb]
          have : ∑ r : Fin n, (if r = j then (1 : ℝ) else 0) • toReal (b0 r) = toReal (b0 j) := by simp
          rw [this, sub_self]
        have h := Fintype.linearIndependent_iff.mp hb0_lin _ h0 j
        simp at h; linarith
      set lj : { l : Fin (n + 1) // l ≠ i.succ } :=
        ⟨j.succ, fun h => hij (Fin.succ_injective _ h).symm⟩
      dsimp only [coeff_b0] at hj_coeff
      rw [dite_eq_right (Ne.symm hij)] at hj_coeff
      have hm_ne : (mVert i.succ lj : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ (mVert i.succ lj : ℝ) := by exact_mod_cast (hmVert i.succ lj).1
        linarith
      have hmul_r : (c lj : ℝ) * (a0 j : ℝ) = (mVert i.succ lj : ℝ) := by
        have h1 : (c lj : ℝ) * (mVert i.succ lj : ℝ)⁻¹ * (a0 j : ℝ) = 1 := hj_coeff
        field_simp [hm_ne] at h1
        linarith
      have hmul_int : c lj * a0 j = mVert i.succ lj := by exact_mod_cast hmul_r
      -- Also `mVert i.succ lj` divides `a0 i` because `vInt j.succ - vInt i.succ = mVert • eVert`
      -- and expanding `eVert i.succ lj` in `b0` (via `eVert 0`) gives integer `b0 i`-coordinate!
      have he_ker : E F S.r0 (eVert i.succ lj) = 0 := heVert_ker i.succ lj
      obtain ⟨d_coeff, hd_eq⟩ := heVert_span 0 (eVert i.succ lj) he_ker
      have hd_b0 : toReal (eVert i.succ lj)
          = ∑ r : Fin n, (d_coeff ⟨r.succ, Fin.succ_ne_zero r⟩ : ℝ) • toReal (b0 r) := by
        rw [hd_eq, toReal_sum]
        refine Finset.sum_bij (fun l _ => l.1.pred l.2)
          (fun _ _ => Finset.mem_univ _)
          (fun l₁ _ l₂ _ h => Subtype.ext (by
            have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this))
          (fun r _ => ⟨⟨r.succ, Fin.succ_ne_zero r⟩, Finset.mem_univ _, by simp⟩)
          (fun l _ => ?_)
        rw [toReal_smul]
        have hpred : (l.1.pred l.2).succ = l.1 := Fin.succ_pred l.1 l.2
        have hsub : (⟨(l.1.pred l.2).succ, Fin.succ_ne_zero _⟩ : { l : Fin (n + 1) // l ≠ 0 }) = l :=
          Subtype.ext hpred
        dsimp only [b0]; rw [hsub]
      -- Match the `b0 i` coefficient of `(mVert i.succ lj) • eVert i.succ lj = a0 j • b0 j - a0 i • b0 i`.
      have hdiff_eq : (mVert i.succ lj : ℝ) • toReal (eVert i.succ lj)
          = (a0 j : ℝ) • toReal (b0 j) - (a0 i : ℝ) • toReal (b0 i) := by
        rw [← toReal_smul, ← (hmVert i.succ lj).2]
        have hsub : vInt j.succ - vInt i.succ = (vInt j.succ - vInt 0) - (vInt i.succ - vInt 0) := by abel
        rw [hsub, ha0_eq j, ha0_eq i, toReal_sub, toReal_smul, toReal_smul]
      rw [hd_b0, Finset.smul_sum] at hdiff_eq
      have hzero : ∑ r : Fin n,
          ((mVert i.succ lj : ℝ) * (d_coeff ⟨r.succ, Fin.succ_ne_zero r⟩ : ℝ)
            - (if r = j then (a0 j : ℝ) else 0)
            + (if r = i then (a0 i : ℝ) else 0)) • toReal (b0 r) = 0 := by
        have h1 : ∑ r : Fin n, (mVert i.succ lj : ℝ) • ((d_coeff ⟨r.succ, Fin.succ_ne_zero r⟩ : ℝ) • toReal (b0 r))
            = (a0 j : ℝ) • toReal (b0 j) - (a0 i : ℝ) • toReal (b0 i) := hdiff_eq
        have h2 : ∑ r : Fin n, ((if r = j then (a0 j : ℝ) else 0) • toReal (b0 r))
            = (a0 j : ℝ) • toReal (b0 j) := by simp
        have h3 : ∑ r : Fin n, ((if r = i then (a0 i : ℝ) else 0) • toReal (b0 r))
            = (a0 i : ℝ) • toReal (b0 i) := by simp
        simp_rw [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, h3]
        simp_rw [smul_smul] at h1
        rw [h1]; abel
      have hi_eq := Fintype.linearIndependent_iff.mp hb0_lin _ hzero i
      simp only [ite_eq_right hij, sub_zero, ite_true] at hi_eq
      have hm_dvd_ai : mVert i.succ lj ∣ a0 i := by
        refine ⟨-d_coeff ⟨i.succ, Fin.succ_ne_zero i⟩, ?_⟩
        have hi_int : mVert i.succ lj * d_coeff ⟨i.succ, Fin.succ_ne_zero i⟩ + a0 i = 0 := by
          exact_mod_cast hi_eq
        linarith
      exact (dvd_mul_left (a0 j) (c lj)).trans (hmul_int ▸ hm_dvd_ai)
  -- Therefore all `a0 i` equal the same positive integer `A`!
  let A : ℤ := a0 ⟨0, hn_pos⟩
  have hA_pos : 1 ≤ A := ha0_pos ⟨0, hn_pos⟩
  have ha0_const : ∀ i : Fin n, a0 i = A := fun i => by
    have h1 : a0 i ∣ A := ha0_dvd ⟨0, hn_pos⟩ i
    have h2 : A ∣ a0 i := ha0_dvd i ⟨0, hn_pos⟩
    have hp1 : 0 ≤ a0 i := by linarith [ha0_pos i]
    have hp2 : 0 ≤ A := by linarith [hA_pos]
    exact Int.dvd_antisymm hp1 hp2 h1 h2
  -- Also EVERY `mVert k j` equals `A` (since `vInt j - vInt k` has the same `b0`-gcd `A`)!
  have hmVert_eq_A : ∀ (k : Fin (n + 1)) (j : { j : Fin (n + 1) // j ≠ k }), mVert k j = A := by
    intro k j
    -- Expand `eVert k j` in `b0` (`eVert 0`) and compare `vInt j.1 - vInt k` in `b0`.
    obtain ⟨d_c, hd_eq⟩ := heVert_span 0 (eVert k j) (heVert_ker k j)
    have hd_b0 : toReal (eVert k j)
        = ∑ r : Fin n, (d_c ⟨r.succ, Fin.succ_ne_zero r⟩ : ℝ) • toReal (b0 r) := by
      rw [hd_eq, toReal_sum]
      refine Finset.sum_bij (fun l _ => l.1.pred l.2) (fun _ _ => Finset.mem_univ _)
        (fun l₁ _ l₂ _ h => Subtype.ext (by
          have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this))
        (fun r _ => ⟨⟨r.succ, Fin.succ_ne_zero r⟩, Finset.mem_univ _, by simp⟩)
        (fun l _ => by
          rw [toReal_smul]
          have hsub : (⟨(l.1.pred l.2).succ, Fin.succ_ne_zero _⟩ : { l : Fin (n + 1) // l ≠ 0 }) = l :=
            Subtype.ext (Fin.succ_pred l.1 l.2)
          dsimp only [b0]; rw [hsub])
    -- Also expand `b0 r` for each `r` or directly: `vInt j.1 - vInt k` is `A` times a primitive `b0`-vector!
    have hdiff_A : ∃ u : Fin n → ℤ, (∃ r : Fin n, u r = 1 ∨ u r = -1) ∧
        toReal (vInt j.1 - vInt k) = ∑ r : Fin n, ((A * u r : ℤ) : ℝ) • toReal (b0 r) := by
      by_cases hk0 : k = 0
      · subst hk0
        set r0 : Fin n := j.1.pred j.2
        refine ⟨fun r => if r = r0 then 1 else 0, ⟨r0, Or.inl (by simp)⟩, ?_⟩
        have hpred : r0.succ = j.1 := Fin.succ_pred j.1 j.2
        rw [← hpred, ha0_eq r0, ha0_const r0, toReal_smul]
        have hsum : ∑ r : Fin n, ((A * if r = r0 then (1 : ℤ) else 0 : ℤ) : ℝ) • toReal (b0 r)
            = (A : ℝ) • toReal (b0 r0) := by
          have : ∀ r : Fin n, ((A * if r = r0 then (1 : ℤ) else 0 : ℤ) : ℝ) • toReal (b0 r)
              = if r = r0 then (A : ℝ) • toReal (b0 r0) else 0 := fun r => by
            split_ifs with hr
            · subst hr; simp
            · simp
          simp_rw [this]; simp
        exact hsum.symm
      · by_cases hj0 : j.1 = 0
        · set r0 : Fin n := k.pred hk0
          refine ⟨fun r => if r = r0 then -1 else 0, ⟨r0, Or.inr (by simp)⟩, ?_⟩
          have hpred : r0.succ = k := Fin.succ_pred k hk0
          have hneg : vInt j.1 - vInt k = -(vInt r0.succ - vInt 0) := by rw [hj0, hpred]; abel
          rw [hneg, ha0_eq r0, ha0_const r0, toReal_neg, toReal_smul]
          have hsum : ∑ r : Fin n, ((A * if r = r0 then (-1 : ℤ) else 0 : ℤ) : ℝ) • toReal (b0 r)
              = -((A : ℝ) • toReal (b0 r0)) := by
            have : ∀ r : Fin n, ((A * if r = r0 then (-1 : ℤ) else 0 : ℤ) : ℝ) • toReal (b0 r)
                = if r = r0 then -((A : ℝ) • toReal (b0 r0)) else 0 := fun r => by
              split_ifs with hr
              · subst hr; simp
              · simp
            simp_rw [this]; simp
          exact hsum.symm
        · set rj : Fin n := j.1.pred hj0
          set rk : Fin n := k.pred hk0
          have hrjk : rj ≠ rk := fun h => j.2 (by
            have := congrArg Fin.succ h
            simpa [rj, rk, Fin.succ_pred j.1 hj0, Fin.succ_pred k hk0] using this)
          refine ⟨fun r => (if r = rj then 1 else 0) - (if r = rk then 1 else 0),
            ⟨rj, Or.inl (by simp [hrjk])⟩, ?_⟩
          have hsub : vInt j.1 - vInt k = (vInt rj.succ - vInt 0) - (vInt rk.succ - vInt 0) := by
            rw [Fin.succ_pred j.1 hj0, Fin.succ_pred k hk0]; abel
          rw [hsub, ha0_eq rj, ha0_eq rk, ha0_const rj, ha0_const rk, toReal_sub, toReal_smul, toReal_smul]
          have hsum : ∑ r : Fin n, ((A * ((if r = rj then (1 : ℤ) else 0) -
                if r = rk then 1 else 0) : ℤ) : ℝ) • toReal (b0 r)
              = (A : ℝ) • toReal (b0 rj) - (A : ℝ) • toReal (b0 rk) := by
            have h1 : ∀ r : Fin n,
                ((A * ((if r = rj then (1 : ℤ) else 0) - if r = rk then 1 else 0) : ℤ) : ℝ) • toReal (b0 r)
                = (if r = rj then (A : ℝ) • toReal (b0 rj) else 0) -
                  (if r = rk then (A : ℝ) • toReal (b0 rk) else 0) := fun r => by
              by_cases h1' : r = rj <;> by_cases h2' : r = rk
              · subst h1'; exact (hrjk h2').elim
              · subst h1'; simp [h2']
              · subst h2'; simp [h1']
              · simp [h1', h2']
            simp_rw [h1, Finset.sum_sub_distrib]; simp
          exact hsum.symm
    obtain ⟨u, ⟨r_u, hru⟩, hu_eq⟩ := hdiff_A
    have hm_eq : (mVert k j : ℝ) • toReal (eVert k j) = toReal (vInt j.1 - vInt k) := by
      rw [← toReal_smul, (hmVert k j).2]
    rw [hd_b0, Finset.smul_sum, hu_eq] at hm_eq
    have hzero : ∑ r : Fin n,
        ((mVert k j : ℝ) * (d_c ⟨r.succ, Fin.succ_ne_zero r⟩ : ℝ) - ((A * u r : ℤ) : ℝ)) • toReal (b0 r) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      simp_rw [smul_smul] at hm_eq
      rw [hm_eq, sub_self]
    have hcoeff_all : ∀ r : Fin n, mVert k j * d_c ⟨r.succ, Fin.succ_ne_zero r⟩ = A * u r := fun r => by
      have h := Fintype.linearIndependent_iff.mp hb0_lin _ hzero r
      have : (mVert k j : ℝ) * (d_c ⟨r.succ, Fin.succ_ne_zero r⟩ : ℝ) = ((A * u r : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    -- From `r_u` (`u r_u = ±1`), `mVert k j ∣ A`!
    have hm_dvd_A : mVert k j ∣ A := by
      have h := hcoeff_all r_u
      rcases hru with h1' | h1'
      · rw [h1', mul_one] at h; exact ⟨d_c ⟨r_u.succ, Fin.succ_ne_zero r_u⟩, h.symm⟩
      · rw [h1', mul_neg_one] at h; exact ⟨-d_c ⟨r_u.succ, Fin.succ_ne_zero r_u⟩, by linarith⟩
    -- Conversely, `A ∣ mVert k j`: express `eVert k j` via `vInt j.1 - vInt k = A • (∑ u r • b0 r)`
    -- and expand `∑ u r • b0 r` in `eVert k`!
    let w_u : Fin (n + 1) → ℤ := ∑ r : Fin n, u r • b0 r
    have hwu_ker : E F S.r0 w_u = 0 := by
      dsimp only [w_u, E]
      rw [intPairing_sum_right]
      refine Finset.sum_eq_zero fun r _ => by
        rw [intPairing_smul_right]; change u r * E F S.r0 (b0 r) = 0
        rw [heVert_ker 0 ⟨r.succ, Fin.succ_ne_zero r⟩, mul_zero]
    have hwu_A : A • w_u = vInt j.1 - vInt k := by
      apply toReal_injective
      rw [toReal_smul, hu_eq]
      dsimp only [w_u]
      rw [toReal_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => by
        rw [toReal_smul, smul_smul]; push_cast; rfl
    obtain ⟨c_u, hcu_eq⟩ := heVert_span k w_u hwu_ker
    have hlin_k : LinearIndependent ℝ (fun l : { l : Fin (n + 1) // l ≠ k } => toReal (eVert k l)) := by
      have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ hs.verts k).mp hs.affInd
      rw [Fintype.linearIndependent_iff]
      intro g hg l
      have h0 : ∑ l' : { l : Fin (n + 1) // l ≠ k },
          (g l' * (mVert k l' : ℝ)⁻¹) • (hs.verts l'.1 -ᵥ hs.verts k) = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun l' _ => ?_
        have hsub : hs.verts l'.1 -ᵥ hs.verts k = (mVert k l' : ℝ) • toReal (eVert k l') := by
          rw [vsub_eq_sub, ← hvInt_eq l'.1, ← hvInt_eq k, ← toReal_sub, (hmVert k l').2, toReal_smul]
        rw [hsub, smul_smul, mul_assoc, inv_mul_cancel₀ (by
          have : (1 : ℝ) ≤ (mVert k l' : ℝ) := by exact_mod_cast (hmVert k l').1
          linarith), mul_one]
      have hl' := Fintype.linearIndependent_iff.mp hlin _ h0 l
      have hm_ne : (mVert k l : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by
        have : (1 : ℝ) ≤ (mVert k l : ℝ) := by exact_mod_cast (hmVert k l).1
        linarith)
      exact (mul_eq_zero.mp hl').resolve_right hm_ne
    have hA_eq_m : A * c_u j = mVert k j := by
      have h1 : A • (∑ l : { l : Fin (n + 1) // l ≠ k }, c_u l • eVert k l) = mVert k j • eVert k j := by
        rw [← hcu_eq, hwu_A, (hmVert k j).2]
      have h2 : ∑ l : { l : Fin (n + 1) // l ≠ k },
          (((A * c_u l : ℤ) : ℝ) - if l = j then (mVert k j : ℝ) else 0) • toReal (eVert k l) = 0 := by
        have h1r := congrArg toReal h1
        rw [toReal_smul, toReal_sum, Finset.smul_sum, toReal_smul] at h1r
        simp_rw [toReal_smul, smul_smul] at h1r
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        have hsing : ∑ l : { l : Fin (n + 1) // l ≠ k },
            (if l = j then (mVert k j : ℝ) else 0) • toReal (eVert k l) = (mVert k j : ℝ) • toReal (eVert k j) := by
          simp
        rw [hsing, ← h1r]
        have hcast : ∑ l : { l : Fin (n + 1) // l ≠ k }, ((A * c_u l : ℤ) : ℝ) • toReal (eVert k l)
            = ∑ l : { l : Fin (n + 1) // l ≠ k }, ((A : ℝ) * (c_u l : ℝ)) • toReal (eVert k l) := by
          refine Finset.sum_congr rfl fun l _ => by push_cast; rfl
        rw [hcast, sub_self]
      have hj' := Fintype.linearIndependent_iff.mp hlin_k _ h2 j
      simp only [ite_true] at hj'
      have : ((A * c_u j : ℤ) : ℝ) = (mVert k j : ℝ) := by linarith
      exact_mod_cast this
    have hA_dvd_m : A ∣ mVert k j := ⟨c_u j, hA_eq_m.symm⟩
    exact Int.dvd_antisymm (by linarith [(hmVert k j).1]) (by linarith [hA_pos]) hm_dvd_A hA_dvd_m
  -- Step 3: Every non-end facet `r` vanishes at some vertex `vInt k`, takes values in `{0, A}` on
  -- all vertices `vInt m`, and distinct extra facets (`|I_r| ≥ 2`) have pairwise disjoint `J_r`.
  have hnonend_zero : ∀ r : F.RayIdx, r ≠ S.r0 → r ≠ S.r1 → ∃ k : Fin (n + 1), D P r (vInt k) = 0 := by
    intro r hr0 hr1
    obtain ⟨σ, l, hl⟩ := F.ray_in_cone r
    have hex_p : ∃ p : Fin (n + 1) → ℤ, toReal p ∈ slice P S.r0 1 ∧ D P r p = 0 := by
      rcases S.vertex_height_cases σ with h0 | h1 | h2
      · obtain ⟨j0, hj0⟩ := (S.vertex_height_zero_iff σ).mp h0
        have hlj0 : l ≠ j0 := fun h => hr0 (hl.symm.trans (h ▸ hj0))
        refine ⟨P.vertex σ + F.edgeStep σ j0, ?_, ?_⟩
        · rw [mem_slice_iff_DR, DR_toReal, D_add, h0]
          have hE : E F S.r0 (F.edgeStep σ j0) = -1 := by
            unfold E; rw [← hj0]; simpa using F.intPairing_coneRay_edgeStep σ j0 j0
          exact ⟨P.first_step_mem σ j0, by rw [hE]; norm_num⟩
        · rw [← hl, D_add, D_tight]
          have hE : E F (F.coneRays σ l) (F.edgeStep σ j0) = 0 := by
            unfold E; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hlj0]
          omega
      · exact ⟨P.vertex σ, S.middleVertSet_mem_slice (Or.inl ⟨σ, h1, rfl⟩), hl ▸ D_tight P σ l⟩
      · obtain ⟨j1, hj1⟩ := (S.vertex_height_two_iff σ).mp h2
        have hlj1 : l ≠ j1 := fun h => hr1 (hl.symm.trans (h ▸ hj1))
        refine ⟨P.vertex σ + F.edgeStep σ j1, ?_, ?_⟩
        · rw [mem_slice_iff_DR, DR_toReal, D_add, h2]
          have hE1 : E F S.r1 (F.edgeStep σ j1) = -1 := by
            unfold E; rw [← hj1]; simpa using F.intPairing_coneRay_edgeStep σ j1 j1
          have hE0 : E F S.r0 (F.edgeStep σ j1) = 1 := by
            unfold E at hE1 ⊢; rw [S.hopp, intPairing_neg_left'] at hE1; omega
          exact ⟨P.first_step_mem σ j1, by rw [hE0]; norm_num⟩
        · rw [← hl, D_add, D_tight]
          have hE : E F (F.coneRays σ l) (F.edgeStep σ j1) = 0 := by
            unfold E; rw [F.intPairing_coneRay_edgeStep, ite_eq_right hlj1]
          omega
    obtain ⟨p, hp_slice, hpr0⟩ := hex_p
    rw [hs.hull_eq] at hp_slice
    obtain ⟨lam, hlam0, hlam1, hp_eq⟩ := mem_convexHull_range_iff_exists_weights _ hp_slice
    have hex_k : ∃ k : Fin (n + 1), 0 < lam k := by
      by_contra hno; push Not at hno
      have : ∑ k, lam k = 0 := Finset.sum_eq_zero fun k _ => le_antisymm (hno k) (hlam0 k)
      linarith
    obtain ⟨k, hk_pos⟩ := hex_k
    have hsum0 : ∑ m : Fin (n + 1), lam m * (D P r (vInt m) : ℝ) = 0 := by
      calc ∑ m : Fin (n + 1), lam m * (D P r (vInt m) : ℝ)
          = ∑ m : Fin (n + 1), lam m * DR P r (hs.verts m) :=
            Finset.sum_congr rfl fun m _ => by rw [← hvInt_eq m, DR_toReal]
        _ = DR P r (toReal p) := by rw [← DR_convex_comb P r Finset.univ lam hs.verts hlam1, hp_eq]
        _ = 0 := by rw [DR_toReal, hpr0]; norm_num
    have hterm0 : lam k * (D P r (vInt k) : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
        mul_nonneg (hlam0 m) (by exact_mod_cast inP_iff.mpr (S.middleVertSet_mem_slice (hvInt_mem m)).1 r)).mp
        hsum0 k (Finset.mem_univ k)
    have hDk_r : (D P r (vInt k) : ℝ) = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hk_pos)
    exact ⟨k, by exact_mod_cast hDk_r⟩
  let I_of : F.RayIdx → Finset (Fin (n + 1)) := fun r =>
    Finset.univ.filter fun m => D P r (vInt m) = A
  let J_of : F.RayIdx → Finset (Fin (n + 1)) := fun r => Finset.univ \ I_of r
  have hD_val : ∀ r : F.RayIdx, r ≠ S.r0 → r ≠ S.r1 → ∀ m : Fin (n + 1),
      D P r (vInt m) = if m ∈ I_of r then A else 0 := by
    intro r hr0 hr1 m
    obtain ⟨k, hk0⟩ := hnonend_zero r hr0 hr1
    have hcases : D P r (vInt m) = 0 ∨ D P r (vInt m) = A := by
      by_cases hmk : m = k
      · subst hmk; exact Or.inl hk0
      · have hdiff := (hmVert k ⟨m, hmk⟩).2
        rw [hmVert_eq_A k ⟨m, hmk⟩] at hdiff
        have hv_eq : vInt m = vInt k + A • eVert k ⟨m, hmk⟩ := eq_add_of_sub_eq' hdiff
        rw [hv_eq, D_add, hk0, E_smul]
        rcases heVert_step k r hk0 ⟨m, hmk⟩ with h0' | h1'
        · left; have hE0 : E F r (eVert k ⟨m, hmk⟩) = 0 := by omega
          rw [hE0, mul_zero, sub_zero]
        · right; nlinarith
    rcases hcases with h0' | hA'
    · have hnot : m ∉ I_of r := by simp [I_of, h0']; omega
      rw [h0', ite_eq_right hnot]
    · have hmem : m ∈ I_of r := by simp [I_of, hA']
      rw [hA', ite_eq_left hmem]
  have hdisj_J : ∀ r₁ r₂ : F.RayIdx,
      r₁ ≠ S.r0 → r₁ ≠ S.r1 → r₂ ≠ S.r0 → r₂ ≠ S.r1 →
      2 ≤ (I_of r₁).card → 2 ≤ (I_of r₂).card → r₁ ≠ r₂ →
      Disjoint (J_of r₁) (J_of r₂) := by
    intro r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 hc₁ hc₂ hne
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    have hk_not₁ : k ∉ I_of r₁ := (Finset.mem_sdiff.mp hk₁).2
    have hk_not₂ : k ∉ I_of r₂ := (Finset.mem_sdiff.mp hk₂).2
    have hD₁ : D P r₁ (vInt k) = 0 := by rw [hD_val r₁ hr₁0 hr₁1 k, ite_eq_right hk_not₁]
    have hD₂ : D P r₂ (vInt k) = 0 := by rw [hD_val r₂ hr₂0 hr₂1 k, ite_eq_right hk_not₂]
    have hcard_eq : ∀ (r : F.RayIdx), r ≠ S.r0 → r ≠ S.r1 → D P r (vInt k) = 0 →
        (I_of r).card =
          (Finset.univ.filter fun j : { j : Fin (n + 1) // j ≠ k } => -E F r (eVert k j) = 1).card := by
      intro r hr0 hr1 hDr0
      refine Finset.card_bij (fun m hm => ⟨m, fun hmk => by
          subst hmk; have := (Finset.mem_filter.mp hm).2; omega⟩)
        (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j hj => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩)
      · have hmA : D P r (vInt m) = A := (Finset.mem_filter.mp hm).2
        have hmk : m ≠ k := fun h => by subst h; omega
        have hv_eq : vInt m = vInt k + A • eVert k ⟨m, hmk⟩ := by
          have := (hmVert k ⟨m, hmk⟩).2; rw [hmVert_eq_A] at this; exact eq_add_of_sub_eq' this
        rw [hv_eq, D_add, hDr0, E_smul] at hmA
        nlinarith
      · have h1' : -E F r (eVert k j) = 1 := (Finset.mem_filter.mp hj).2
        have hv_eq : vInt j.1 = vInt k + A • eVert k j := by
          have := (hmVert k j).2; rw [hmVert_eq_A] at this; exact eq_add_of_sub_eq' this
        rw [hv_eq, D_add, hDr0, E_smul]; nlinarith
    rw [hcard_eq r₁ hr₁0 hr₁1 hD₁] at hc₁
    rw [hcard_eq r₂ hr₂0 hr₂1 hD₂] at hc₂
    exact hne (heVert_uniq k r₁ r₂ hD₁ hD₂ hc₁ hc₂)
  -- Step 4: Obtain a real feasible splitting `z = xP + xQ` via `slab2_slice_add`.
  have hH1r : (1 : ℝ) ≤ (D (P.add Q) S.r0 z : ℝ) := by exact_mod_cast hH1
  have hH2r : (D (P.add Q) S.r0 z : ℝ) ≤ (Q.h S.r0 + Q.h S.r1 : ℝ) + 1 := by
    have : ((D (P.add Q) S.r0 z : ℤ) : ℝ) ≤ ((Q.h S.r0 + Q.h S.r1 + 1 : ℤ) : ℝ) := by
      exact_mod_cast hH2
    push_cast at this; linarith
  have hz_slice : toReal z ∈ slice (P.add Q) S.r0 (D (P.add Q) S.r0 z : ℝ) := by
    rw [mem_slice_iff_DR, DR_toReal]; exact ⟨inP_iff.mp hz, rfl⟩
  rw [S.slab2_slice_add Q (D (P.add Q) S.r0 z : ℝ) hH1r hH2r] at hz_slice
  obtain ⟨xP, hxP, xQ, hxQ, hx_sum⟩ := hz_slice
  have hxP_hull : xP ∈ convexHull ℝ (Set.range hs.verts) := hs.hull_eq ▸ hxP
  obtain ⟨lam, hlam0, hlam1, hxP_eq⟩ := mem_convexHull_range_iff_exists_weights _ hxP_hull
  -- Real barycentric masses `y i = A * lam i` of `xP`.
  let y : Fin (n + 1) → ℝ := fun i => (A : ℝ) * lam i
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg (by exact_mod_cast (by linarith : 0 ≤ A)) (hlam0 i)
  have hy_sum : ∑ i : Fin (n + 1), y i = (A : ℝ) := by
    dsimp only [y]; rw [← Finset.mul_sum, hlam1, mul_one]
  have hy_le_A : ∀ i, y i ≤ (A : ℝ) := fun i => by
    rw [← hy_sum]; exact Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)
  have hDR_P_xP : ∀ r : F.RayIdx, r ≠ S.r0 → r ≠ S.r1 →
      DR P r xP = ∑ i ∈ I_of r, y i := by
    intro r hr0 hr1
    rw [← hxP_eq, DR_convex_comb P r Finset.univ lam hs.verts hlam1]
    calc ∑ i : Fin (n + 1), lam i * DR P r (hs.verts i)
        = ∑ i : Fin (n + 1), if i ∈ I_of r then y i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hvInt_eq i, DR_toReal, hD_val r hr0 hr1 i]
          split_ifs <;> simp [y, mul_comm]
      _ = ∑ i ∈ I_of r, y i := by simp
  have hI_le_D : ∀ r : F.RayIdx, r ≠ S.r0 → r ≠ S.r1 →
      ∑ i ∈ I_of r, y i ≤ (D (P.add Q) r z : ℝ) := by
    intro r hr0 hr1
    have hQ_ge0 : 0 ≤ DR Q r xQ := mem_toSet_iff_DR.mp hxQ.1 r
    have hadd_DR : DR P r xP + DR Q r xQ = (D (P.add Q) r z : ℝ) := by
      rw [← DR_toReal, ← hx_sum]
      unfold DR; rw [pairing_add_right]; simp only [SmoothPolytopeD.add, Int.cast_add]; ring
    rw [← hDR_P_xP r hr0 hr1]; linarith
  -- Step 5: Set up `greedy_block_alloc` on `w i = M i - y i`!
  let SingleRays : Fin (n + 1) → Finset F.RayIdx := fun i =>
    Finset.univ.filter fun r => r ≠ S.r0 ∧ r ≠ S.r1 ∧ I_of r = {i}
  let M : Fin (n + 1) → ℤ := fun i =>
    if h : (SingleRays i).Nonempty then
      min A ((SingleRays i).inf' h (fun r => D (P.add Q) r z))
    else A
  have hM_le_single : ∀ (r : F.RayIdx) (i : Fin (n + 1)),
      r ≠ S.r0 → r ≠ S.r1 → I_of r = {i} → M i ≤ D (P.add Q) r z := by
    intro r i hr0 hr1 hIr
    have hr_mem : r ∈ SingleRays i := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0, hr1, hIr⟩
    have hne : (SingleRays i).Nonempty := ⟨r, hr_mem⟩
    dsimp only [M]; rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.inf'_le (f := fun r' => D (P.add Q) r' z) hr_mem)
  have hy_le_M : ∀ i : Fin (n + 1), y i ≤ (M i : ℝ) := by
    intro i
    dsimp only [M]
    split_ifs with hne
    · rw [Int.cast_min]
      refine le_min (hy_le_A i) ?_
      have hle_all : ∀ r ∈ SingleRays i, y i ≤ (D (P.add Q) r z : ℝ) := fun r hr => by
        obtain ⟨hr0, hr1, hIr⟩ := (Finset.mem_filter.mp hr).2
        have := hI_le_D r hr0 hr1
        rwa [hIr, Finset.sum_singleton] at this
      obtain ⟨r, hr, hr_eq⟩ := Finset.exists_mem_eq_inf' hne (fun r => D (P.add Q) r z)
      rw [hr_eq]; exact hle_all r hr
    · exact hy_le_A i
  let ExtraRay := { r : F.RayIdx // r ≠ S.r0 ∧ r ≠ S.r1 ∧ 2 ≤ (I_of r).card }
  let Uncov := { i : Fin (n + 1) // ∀ r : ExtraRay, i ∉ J_of r.1 }
  let κ := ExtraRay ⊕ Uncov
  let block : κ → Finset (Fin (n + 1)) := fun
    | Sum.inl r => J_of r.1
    | Sum.inr i => {i.1}
  have hblock_disj : Pairwise fun k₁ k₂ : κ => Disjoint (block k₁) (block k₂) := by
    intro k₁ k₂ hne
    rcases k₁ with r₁ | i₁ <;> rcases k₂ with r₂ | i₂
    · have hrne : r₁.1 ≠ r₂.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
      exact hdisj_J r₁.1 r₂.1 r₁.2.1 r₁.2.2.1 r₂.2.1 r₂.2.2.1 r₁.2.2.2 r₂.2.2.2 hrne
    · exact Finset.disjoint_singleton_right.mpr (i₂.2 r₁)
    · exact Finset.disjoint_singleton_left.mpr (i₁.2 r₂)
    · have hine : i₁.1 ≠ i₂.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
      exact Finset.disjoint_singleton.mpr hine
  have hblock_cover : ∀ i : Fin (n + 1), ∃ k : κ, i ∈ block k := by
    intro i
    by_cases h : ∃ r : ExtraRay, i ∈ J_of r.1
    · obtain ⟨r, hr⟩ := h; exact ⟨Sum.inl r, hr⟩
    · push Not at h; exact ⟨Sum.inr ⟨i, h⟩, Finset.mem_singleton_self i⟩
  let U : κ → ℤ := fun
    | Sum.inl r => (∑ j ∈ J_of r.1, M j) - A + D (P.add Q) r.1 z
    | Sum.inr i => M i.1
  let T : ℤ := (∑ i : Fin (n + 1), M i) - A
  let w : Fin (n + 1) → ℝ := fun i => (M i : ℝ) - y i
  have hw0 : ∀ i, 0 ≤ w i := fun i => sub_nonneg.mpr (hy_le_M i)
  have hwZ : ∀ i, w i ≤ (M i : ℝ) := fun i => by dsimp [w]; linarith [hy0 i]
  have hwU : ∀ k : κ, ∑ i ∈ block k, w i ≤ (U k : ℝ) := by
    intro k
    rcases k with r | i
    · dsimp only [block, U, w]
      rw [Finset.sum_sub_distrib]
      have hIJ : ∑ i ∈ I_of r.1, y i + ∑ j ∈ J_of r.1, y j = (A : ℝ) := by
        rw [← hy_sum, add_comm]
        exact Finset.sum_sdiff (Finset.subset_univ (I_of r.1))
      have hle := hI_le_D r.1 r.2.1 r.2.2.1
      push_cast; linarith
    · dsimp only [block, U, w]; simp [hy0 i.1]
  have hwT : ∑ i : Fin (n + 1), w i = (T : ℝ) := by
    dsimp only [w, T]
    rw [Finset.sum_sub_distrib, hy_sum]
    push_cast; ring
  obtain ⟨wInt, hwInt_bd, hwInt_U, hwInt_T⟩ :=
    greedy_block_alloc block hblock_disj hblock_cover M U T w hw0 hwZ hwU hwT
  -- Step 6: Convert `wInt` back to `yInt i = M i - wInt i` and build `p, q`!
  let yInt : Fin (n + 1) → ℤ := fun i => M i - wInt i
  have hyInt0 : ∀ i, 0 ≤ yInt i := fun i => by dsimp [yInt]; linarith [(hwInt_bd i).2]
  have hyInt_le_M : ∀ i, yInt i ≤ M i := fun i => by dsimp [yInt]; linarith [(hwInt_bd i).1]
  have hyInt_sum : ∑ i : Fin (n + 1), yInt i = A := by
    dsimp only [yInt]; rw [Finset.sum_sub_distrib, hwInt_T]; dsimp [T]; ring
  let p : Fin (n + 1) → ℤ := vInt 0 + ∑ i : Fin n, yInt i.succ • b0 i
  have hp_real : toReal p = ∑ i : Fin (n + 1), ((yInt i : ℝ) / (A : ℝ)) • hs.verts i := by
    have hA_ne : (A : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
      linarith
    have hsum_succ : ∑ i : Fin n, ((yInt i.succ : ℝ) / (A : ℝ)) = 1 - (yInt 0 : ℝ) / (A : ℝ) := by
      have htot : (yInt 0 : ℝ) + ∑ i : Fin n, (yInt i.succ : ℝ) = (A : ℝ) := by
        have := hyInt_sum
        rw [Fin.sum_univ_succ] at this
        exact_mod_cast this
      rw [← Finset.sum_div]
      field_simp [hA_ne]; linarith
    dsimp only [p]
    rw [toReal_add, toReal_sum, hvInt_eq 0, Fin.sum_univ_succ]
    have hterm : ∀ i : Fin n, toReal (yInt i.succ • b0 i)
        = ((yInt i.succ : ℝ) / (A : ℝ)) • (hs.verts i.succ - hs.verts 0) := fun i => by
      rw [toReal_smul]
      have hb : toReal (b0 i) = (A : ℝ)⁻¹ • (hs.verts i.succ - hs.verts 0) := by
        rw [← hvInt_eq i.succ, ← hvInt_eq 0, ← toReal_sub, ha0_eq i, ha0_const i, toReal_smul,
          smul_smul, inv_mul_cancel₀ hA_ne, one_smul]
      rw [hb, smul_smul, div_eq_mul_inv]
    simp_rw [hterm, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_succ]
    ext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    ring
  have hp_slice : toReal p ∈ slice P S.r0 1 := by
    rw [hs.hull_eq, hp_real]
    have hA_pos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by linarith : 0 < A)
    have hsum1 : ∑ i : Fin (n + 1), (yInt i : ℝ) / (A : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Int.cast_sum, hyInt_sum, div_self (ne_of_gt hA_pos_r)]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ => div_nonneg (by exact_mod_cast hyInt0 i) (le_of_lt hA_pos_r))
      hsum1 (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hD_P_p : ∀ r : F.RayIdx, r ≠ S.r0 → r ≠ S.r1 → D P r p = ∑ i ∈ I_of r, yInt i := by
    intro r hr0 hr1
    have hA_pos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by linarith : 0 < A)
    have hsum1 : ∑ i : Fin (n + 1), (yInt i : ℝ) / (A : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Int.cast_sum, hyInt_sum, div_self (ne_of_gt hA_pos_r)]
    have hreal : (D P r p : ℝ) = ((∑ i ∈ I_of r, yInt i : ℤ) : ℝ) := by
      rw [← DR_toReal, hp_real, DR_convex_comb P r Finset.univ _ hs.verts hsum1, Int.cast_sum]
      calc ∑ i : Fin (n + 1), ((yInt i : ℝ) / (A : ℝ)) * DR P r (hs.verts i)
          = ∑ i : Fin (n + 1), if i ∈ I_of r then (yInt i : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hvInt_eq i, DR_toReal, hD_val r hr0 hr1 i]
            split_ifs
            · exact div_mul_cancel₀ _ (ne_of_gt hA_pos_r)
            · simp
        _ = ∑ i ∈ I_of r, (yInt i : ℝ) := by simp
    exact_mod_cast hreal
  refine ⟨p, z - p, inP_iff.mpr hp_slice.1, ?_, by abel⟩
  intro r
  have hDq : D Q r (z - p) = D (P.add Q) r z - D P r p := by
    simp only [D, SmoothPolytopeD.add, intPairing_sub_right]; ring
  rw [hDq]
  by_cases hr0 : r = S.r0
  · subst hr0
    have hp1 : D P S.r0 p = 1 := by
      have := (mem_slice_iff_DR.mp hp_slice).2
      rw [DR_toReal] at this; exact_mod_cast this
    omega
  · by_cases hr1 : r = S.r1
    · subst hr1
      have hp1 : D P S.r0 p = 1 := by
        have := (mem_slice_iff_DR.mp hp_slice).2
        rw [DR_toReal] at this; exact_mod_cast this
      have hp1' : D P S.r1 p = 1 := by linarith [S.D_P_add_opp p]
      have hPQ_opp : D (P.add Q) S.r0 z + D (P.add Q) S.r1 z = 2 + (Q.h S.r0 + Q.h S.r1) := by
        rw [S.D_add_opp (P.add Q) z]
        change (P.h S.r0 + Q.h S.r0) + (P.h S.r1 + Q.h S.r1) = 2 + (Q.h S.r0 + Q.h S.r1)
        linarith [S.hwidth]
      omega
    · rw [hD_P_p r hr0 hr1]
      rcases Nat.lt_or_ge (I_of r).card 2 with hlt2 | hge2
      · interval_cases hcard : (I_of r).card
        · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, sub_zero]; exact hz r
        · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hcard
          rw [hi_eq, Finset.sum_singleton]
          exact sub_nonneg.mpr ((hyInt_le_M i).trans (hM_le_single r i hr0 hr1 hi_eq))
      · have hU_r := hwInt_U (Sum.inl ⟨r, hr0, hr1, hge2⟩)
        dsimp only [block, U] at hU_r
        have hsum_yJ : ∑ j ∈ J_of r, yInt j = (∑ j ∈ J_of r, M j) - ∑ j ∈ J_of r, wInt j := by
          dsimp only [yInt]; rw [Finset.sum_sub_distrib]
        have hIJ : ∑ i ∈ I_of r, yInt i + ∑ j ∈ J_of r, yInt j = A := by
          rw [← hyInt_sum, add_comm]
          exact Finset.sum_sdiff (Finset.subset_univ (I_of r))
        omega

/-- **Proposition `narrow`(2) in dimension 4:**
    No height restriction on `z` is needed: boundary heights `H = 0` and `H = C + 2` split by
    `depth_zero_split_4d`, and all heights `1 ≤ H ≤ C + 1` split by `narrow_simplex_middle_split`. -/
theorem narrow_simplex_middle_split_4d {F : SmoothFanD 4} {P : SmoothPolytopeD F}
    (S : ParallelSlab2 P) (hs : IsMiddleSimplex S) (Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hz : InP (P.add Q) z) : Split P Q z := by
  have hH0 : 0 ≤ D (P.add Q) S.r0 z := hz S.r0
  have hH1 : 0 ≤ D (P.add Q) S.r1 z := hz S.r1
  have hsum : D (P.add Q) S.r0 z + D (P.add Q) S.r1 z = 2 + (Q.h S.r0 + Q.h S.r1) := by
    rw [S.D_add_opp (P.add Q) z]
    change (P.h S.r0 + Q.h S.r0) + (P.h S.r1 + Q.h S.r1) = 2 + (Q.h S.r0 + Q.h S.r1)
    linarith [S.hwidth]
  by_cases hz0 : D (P.add Q) S.r0 z = 0
  · exact depth_zero_split_4d P Q S.r0 z hz hz0
  · by_cases hz1 : D (P.add Q) S.r1 z = 0
    · exact depth_zero_split_4d P Q S.r1 z hz hz1
    · exact narrow_simplex_middle_split S hs Q z hz (by omega) (by omega)

end NarrowSimplex

/-! ### 5. Appendix B.2: Missing Corner in the Middle (`missing_middle_corner_splits`) -/

section AppendixB2

variable {F : SmoothFanD 4} {P : SmoothPolytopeD F}

private lemma DR_liftReal4D_incident (P : SmoothPolytopeD F) (σ : F.ConeIdx) (j0 : Fin 4)
    (k : ℤ) (y : Fin 3 → ℝ) :
    DR P (F.coneRays σ j0) (liftReal4D P σ j0 k y) = (k : ℝ) ∧
    ∀ m : Fin 3, DR P (F.coneRays σ (otherThree j0 m)) (liftReal4D P σ j0 k y) = y m := by
  constructor
  · unfold DR liftReal4D
    rw [pairing_add_right, pairing_add_right, pairing_smul_right, pairing_sum_right,
      pairing_toReal, pairing_toReal, P.vertex_tight σ j0, F.intPairing_coneRay_edgeStep]
    have hsum0 : ∑ m : Fin 3, pairing (toReal (F.ray (F.coneRays σ j0)))
        (y m • toReal (F.edgeStep σ (otherThree j0 m))) = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep,
          ite_eq_right (otherThree_ne j0 m).symm]
        simp
    rw [hsum0]; simp
  · intro m
    unfold DR liftReal4D
    rw [pairing_add_right, pairing_add_right, pairing_smul_right, pairing_sum_right,
      pairing_toReal, pairing_toReal, P.vertex_tight σ (otherThree j0 m),
      F.intPairing_coneRay_edgeStep, ite_eq_right (otherThree_ne j0 m)]
    have hsum : ∑ m' : Fin 3, pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m))))
        (y m' • toReal (F.edgeStep σ (otherThree j0 m'))) = -y m := by
      have hterm : ∀ m' : Fin 3,
          pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m))))
            (y m' • toReal (F.edgeStep σ (otherThree j0 m'))) = if m' = m then -y m else 0 := by
        intro m'
        rw [pairing_smul_right, pairing_toReal, F.intPairing_coneRay_edgeStep]
        by_cases h : m' = m
        · subst h; simp
        · have hne : otherThree j0 m ≠ otherThree j0 m' :=
            fun heq => h (otherThree_injective j0 heq.symm)
          simp [h, hne]
      rw [Finset.sum_congr rfl fun m' _ => hterm m']; simp
    rw [hsum]; simp

private lemma liftReal4D_projReal (P : SmoothPolytopeD F) (σ : F.ConeIdx) (j0 : Fin 4)
    (x : Fin 4 → ℝ) (hx : DR P (F.coneRays σ j0) x = 1) :
    liftReal4D P σ j0 1 (fun m => DR P (F.coneRays σ (otherThree j0 m)) x) = x := by
  have h := F.expand_real_in_edgeBasis σ (x - toReal (P.vertex σ))
  rw [sum_univ_otherThree j0] at h
  have hcoeff : ∀ l : Fin 4,
      -pairing (toReal (F.ray (F.coneRays σ l))) (x - toReal (P.vertex σ))
        = DR P (F.coneRays σ l) x := fun l => by
    rw [pairing_sub_right, pairing_toReal, P.vertex_tight σ l]; unfold DR; ring
  simp_rw [hcoeff] at h
  rw [hx] at h
  unfold liftReal4D
  rw [Int.cast_one, add_assoc, ← h]
  abel

private lemma projInt4D_eq_D (P : SmoothPolytopeD F) (σ : F.ConeIdx) (j0 : Fin 4)
    (v : Fin 4 → ℤ) (m : Fin 3) :
    projInt4D P σ j0 v m = D P (F.coneRays σ (otherThree j0 m)) v := by
  unfold projInt4D D
  rw [intPairing_sub_right, P.vertex_tight σ (otherThree j0 m)]
  ring

/-- **Appendix B.2 (Structural theorem):**
    In dimension `4`, if at a cone `σ` all proper corners of `[0, 1]^4` belong to `P` while
    `1 ∉ P`, an incident height `r0 = F.coneRays σ j0` has width `2` with parallel opposite
    facet `r1`, and each of the other three incident slacks reaches `2` on `P`, then the middle
    section `P₁ = slice P r0 1` is unimodularly `2 Δ_3` (in particular, `IsMiddleSimplex S`). -/
theorem missing_middle_corner_is_two_simplex (σ : F.ConeIdx) (j0 : Fin 4)
    (S : ParallelSlab2 P) (hr0 : S.r0 = F.coneRays σ j0)
    (hproper : ∀ T : Finset (Fin 4), T ≠ Finset.univ →
      InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0)))
    (hmiss : ¬ InP P (chartPt P σ (fun _ => 1)))
    (hreach : ∀ k : Fin 3, Reaches4D P (F.coneRays σ (otherThree j0 k))) :
    Nonempty (IsMiddleSimplex S) := by
  classical
  let projR : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun x m => DR P (F.coneRays σ (otherThree j0 m)) x
  let R : Set (Fin 3 → ℝ) := { y | liftReal4D P σ j0 1 y ∈ P.toSet }
  have hy_mem_iff : ∀ y : Fin 3 → ℝ, y ∈ R ↔ liftReal4D P σ j0 1 y ∈ slice P S.r0 1 := fun y => by
    rw [mem_slice_iff_DR, hr0, (DR_liftReal4D_incident P σ j0 1 y).1, Int.cast_one]
    simp [R]
  have hR_eq_img : R = projR '' slice P S.r0 1 := by
    ext y; constructor
    · intro hy
      refine ⟨liftReal4D P σ j0 1 y, (hy_mem_iff y).mp hy, ?_⟩
      ext m; exact (DR_liftReal4D_incident P σ j0 1 y).2 m
    · rintro ⟨x, hx, rfl⟩
      rw [hy_mem_iff]
      have hx1 : DR P (F.coneRays σ j0) x = 1 := by rw [← hr0]; exact (mem_slice_iff_DR.mp hx).2
      rwa [liftReal4D_projReal P σ j0 x hx1]
  have hR_conv : Convex ℝ R := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hcomb : liftReal4D P σ j0 1 (a • y₁ + b • y₂)
        = a • liftReal4D P σ j0 1 y₁ + b • liftReal4D P σ j0 1 y₂ := by
      ext idx
      simp only [liftReal4D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Int.cast_one, one_mul]
      have h1 : ∑ m : Fin 3, (a * y₁ m + b * y₂ m) * toReal (F.edgeStep σ (otherThree j0 m)) idx
          = a * ∑ m : Fin 3, y₁ m * toReal (F.edgeStep σ (otherThree j0 m)) idx
            + b * ∑ m : Fin 3, y₂ m * toReal (F.edgeStep σ (otherThree j0 m)) idx := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring_nf
      rw [h1]
      have hab' : (a + b) * (toReal (P.vertex σ) idx + toReal (F.edgeStep σ j0) idx)
          = toReal (P.vertex σ) idx + toReal (F.edgeStep σ j0) idx := by rw [hab, one_mul]
      linarith
    show liftReal4D P σ j0 1 (a • y₁ + b • y₂) ∈ P.toSet
    rw [hcomb]
    exact P.convex_toSet hy₁ hy₂ ha hb hab
  have hR_closed : IsClosed R := by
    rw [hR_eq_img]
    have hcont : Continuous projR := by
      refine continuous_pi fun m => ?_
      dsimp only [projR, DR, pairing]
      fun_prop
    exact (S.middle_section_isCompact.image hcont).isClosed
  have hR_nonneg : ∀ y ∈ R, ∀ m : Fin 3, 0 ≤ y m := fun y hy m => by
    have h := mem_toSet_iff_DR.mp hy (F.coneRays σ (otherThree j0 m))
    rwa [(DR_liftReal4D_incident P σ j0 1 y).2 m] at h
  -- Express `liftInt4D P σ j0 1 v` as `chartPt P σ c` whenever `c j0 = 1` and `c (otherThree j0 m) = v m`.
  have hlift_eq_chart : ∀ (v : Fin 3 → ℤ) (c : Fin 4 → ℤ),
      c j0 = 1 → (∀ m : Fin 3, c (otherThree j0 m) = v m) →
      liftInt4D P σ j0 1 v = chartPt P σ c := by
    intro v c hc0 hcm
    rw [← chartPt_coords P σ (liftInt4D P σ j0 1 v)]
    congr 1; ext a
    have h1 : (D P (F.coneRays σ a) (liftInt4D P σ j0 1 v) : ℝ)
        = DR P (F.coneRays σ a) (liftReal4D P σ j0 1 (toReal v)) := by
      rw [← toReal_liftInt4D, DR_toReal]
    rcases otherThree_exhaust j0 a with ha | ⟨m, ha⟩
    · rw [ha] at h1 ⊢
      rw [(DR_liftReal4D_incident P σ j0 1 (toReal v)).1] at h1
      rw [hc0]; exact_mod_cast h1
    · rw [← ha] at h1 ⊢
      rw [(DR_liftReal4D_incident P σ j0 1 (toReal v)).2 m] at h1
      rw [hcm m]; dsimp only [toReal] at h1; exact_mod_cast h1
  -- Proper corners of `[0, 1]^3` belong to `R`, `0 ∈ R`, and `1 ∉ R`.
  have hR_facets : ∀ i : Fin 3, (fun j => if j = i then (0 : ℝ) else 1) ∈ R := by
    intro i
    have hv_eq : (fun j : Fin 3 => if j = i then (0 : ℝ) else 1)
        = toReal (fun j : Fin 3 => if j = i then (0 : ℤ) else 1) := by
      ext j; dsimp [toReal]; split_ifs <;> simp
    rw [hv_eq]
    show liftReal4D P σ j0 1 (toReal (fun j : Fin 3 => if j = i then (0 : ℤ) else 1)) ∈ P.toSet
    rw [← toReal_liftInt4D, ← inP_iff]
    let T : Finset (Fin 4) := Finset.univ.erase (otherThree j0 i)
    have hT_ne : T ≠ Finset.univ := fun h => by
      have : otherThree j0 i ∈ T := h ▸ Finset.mem_univ _
      exact (Finset.mem_erase.mp this).1 rfl
    rw [hlift_eq_chart _ (fun a => if a ∈ T then 1 else 0)
      (by simp [T, (otherThree_ne j0 i).symm])
      (fun m => by
        by_cases hmi : m = i
        · subst hmi; simp [T]
        · have hne : otherThree j0 m ≠ otherThree j0 i := fun h => hmi (otherThree_injective j0 h)
          simp [T, hmi, hne])]
    exact hproper T hT_ne
  have hR_zero : (0 : Fin 3 → ℝ) ∈ R := by
    have hv_eq : (0 : Fin 3 → ℝ) = toReal (0 : Fin 3 → ℤ) := by ext j; simp [toReal]
    rw [hv_eq]
    show liftReal4D P σ j0 1 (toReal (0 : Fin 3 → ℤ)) ∈ P.toSet
    rw [← toReal_liftInt4D, ← inP_iff]
    let T : Finset (Fin 4) := {j0}
    have hT_ne : T ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; simp [T] at this
    rw [hlift_eq_chart _ (fun a => if a ∈ T then 1 else 0) (by simp [T])
      (fun m => by simp [T, otherThree_ne j0 m])]
    exact hproper T hT_ne
  have hR_miss : (fun _ : Fin 3 => (1 : ℝ)) ∉ R := by
    intro hmem
    have hv_eq : (fun _ : Fin 3 => (1 : ℝ)) = toReal (fun _ : Fin 3 => (1 : ℤ)) := by
      ext j; simp [toReal]
    rw [hv_eq] at hmem
    change liftReal4D P σ j0 1 (toReal (fun _ : Fin 3 => (1 : ℤ))) ∈ P.toSet at hmem
    rw [← toReal_liftInt4D, ← inP_iff,
      hlift_eq_chart _ (fun _ => 1) rfl (fun _ => rfl)] at hmem
    exact hmiss hmem
  -- Each of the 3 coordinates reaches `2` on `R ∩ ℤ^3` by averaging with the opposite end!
  have hR_reach : ∀ k : Fin 3, ∃ v : Fin 3 → ℤ, toReal v ∈ R ∧ 2 ≤ v k := by
    intro k
    set r : F.RayIdx := F.coneRays σ (otherThree j0 k)
    have hr_ne_r0 : r ≠ S.r0 := fun h =>
      otherThree_ne j0 k (F.coneRays_injective σ (h.trans hr0))
    have hr_ne_r1 : r ≠ S.r1 := fun h =>
      S.no_cone_both σ j0 (otherThree j0 k) hr0.symm h
    obtain ⟨τ, hτ⟩ := hreach k
    have hex_mid : ∃ u : Fin 4 → ℤ, toReal u ∈ slice P S.r0 1 ∧ 2 ≤ D P r u := by
      rcases S.vertex_height_cases τ with h0 | h1 | h2
      · -- Find a vertex `ρ'` on `S.r1` with `1 ≤ D P r (P.vertex ρ')`.
        obtain ⟨ρ, l1, hl1⟩ := F.ray_in_cone S.r1
        have hex_ρ' : ∃ ρ' : F.ConeIdx, D P S.r0 (P.vertex ρ') = 2 ∧ 1 ≤ D P r (P.vertex ρ') := by
          by_cases hhas : ∃ l : Fin 4, F.coneRays ρ l = r
          · obtain ⟨l, hl⟩ := hhas
            have hll1 : l1 ≠ l := fun h => hr_ne_r1 (hl.symm.trans (h ▸ hl1))
            obtain ⟨m1, hm1⟩ := F.adj_shares ρ l l1 hll1
            refine ⟨F.adj ρ l, (S.vertex_height_two_iff _).mpr ⟨m1, hm1.trans hl1⟩, ?_⟩
            have hstrict := P.vertex_strict (F.adj ρ l) r (fun m hm => F.adj_not_mem ρ l m (hm.trans hl.symm))
            unfold D; omega
          · push Not at hhas
            refine ⟨ρ, (S.vertex_height_two_iff ρ).mpr ⟨l1, hl1⟩, ?_⟩
            have hstrict := P.vertex_strict ρ r hhas
            unfold D; omega
        obtain ⟨ρ', hρ'2, hρ'r⟩ := hex_ρ'
        let mid : Fin 4 → ℝ := (1 / 2 : ℝ) • toReal (P.vertex τ) + (1 / 2 : ℝ) • toReal (P.vertex ρ')
        have hmid_slice : mid ∈ slice P S.r0 1 := by
          rw [mem_slice_iff_DR]
          refine ⟨P.convex_toSet (P.vertex_mem τ) (P.vertex_mem ρ') (by norm_num) (by norm_num) (by norm_num), ?_⟩
          unfold DR mid
          rw [pairing_add_right, pairing_smul_right, pairing_smul_right, pairing_toReal, pairing_toReal]
          unfold D at h0 hρ'2
          have h0r : (P.h S.r0 : ℝ) - (intPairing (F.ray S.r0) (P.vertex τ) : ℝ) = 0 := by exact_mod_cast h0
          have h2r : (P.h S.r0 : ℝ) - (intPairing (F.ray S.r0) (P.vertex ρ') : ℝ) = 2 := by exact_mod_cast hρ'2
          linarith
        have hmid_ge : (3 / 2 : ℝ) ≤ DR P r mid := by
          unfold DR mid
          rw [pairing_add_right, pairing_smul_right, pairing_smul_right, pairing_toReal, pairing_toReal]
          have hτr : (2 : ℝ) ≤ (D P r (P.vertex τ) : ℝ) := by exact_mod_cast hτ
          have hρr : (1 : ℝ) ≤ (D P r (P.vertex ρ') : ℝ) := by exact_mod_cast hρ'r
          unfold D at hτr hρr; push_cast at hτr hρr; linarith
        rw [S.middle_section_integral] at hmid_slice
        obtain ⟨s, w, hs_sub, hw0, hw1, hmid_eq⟩ :=
          (mem_convexHull_finite_iff ((S.middleVertSet_finite).image toReal)).mp hmid_slice
        by_contra hno; push Not at hno
        have hle1 : DR P r mid ≤ 1 := by
          rw [← hmid_eq, DR_convex_comb P r s w (fun y => y) hw1]
          calc ∑ y ∈ s, w y * DR P r y
              ≤ ∑ y ∈ s, w y * 1 := by
                refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hw0 y hy)
                obtain ⟨u, huM, rfl⟩ := hs_sub hy
                rw [DR_toReal]
                have hlt := hno u (S.middleVertSet_mem_slice huM)
                have hle : D P r u ≤ 1 := by omega
                exact_mod_cast hle
            _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
        linarith
      · exact ⟨P.vertex τ, S.middleVertSet_mem_slice (Or.inl ⟨τ, h1, rfl⟩), hτ⟩
      · -- Average `P.vertex τ` (at `u = 2`) with `P.vertex (F.adj σ (otherThree j0 k))` (at `u = 0`).
        let ρ' := F.adj σ (otherThree j0 k)
        obtain ⟨m0, hm0⟩ := F.adj_shares σ (otherThree j0 k) j0 (otherThree_ne j0 k).symm
        have hρ'0 : D P S.r0 (P.vertex ρ') = 0 := (S.vertex_height_zero_iff ρ').mpr ⟨m0, hm0.trans hr0.symm⟩
        have hρ'r : 1 ≤ D P r (P.vertex ρ') := by
          have hstrict := P.vertex_strict ρ' r (F.adj_not_mem σ (otherThree j0 k))
          unfold D; omega
        let mid : Fin 4 → ℝ := (1 / 2 : ℝ) • toReal (P.vertex τ) + (1 / 2 : ℝ) • toReal (P.vertex ρ')
        have hmid_slice : mid ∈ slice P S.r0 1 := by
          rw [mem_slice_iff_DR]
          refine ⟨P.convex_toSet (P.vertex_mem τ) (P.vertex_mem ρ') (by norm_num) (by norm_num) (by norm_num), ?_⟩
          unfold DR mid
          rw [pairing_add_right, pairing_smul_right, pairing_smul_right, pairing_toReal, pairing_toReal]
          unfold D at h2 hρ'0
          have h2r : (P.h S.r0 : ℝ) - (intPairing (F.ray S.r0) (P.vertex τ) : ℝ) = 2 := by exact_mod_cast h2
          have h0r : (P.h S.r0 : ℝ) - (intPairing (F.ray S.r0) (P.vertex ρ') : ℝ) = 0 := by exact_mod_cast hρ'0
          linarith
        have hmid_ge : (3 / 2 : ℝ) ≤ DR P r mid := by
          unfold DR mid
          rw [pairing_add_right, pairing_smul_right, pairing_smul_right, pairing_toReal, pairing_toReal]
          have hτr : (2 : ℝ) ≤ (D P r (P.vertex τ) : ℝ) := by exact_mod_cast hτ
          have hρr : (1 : ℝ) ≤ (D P r (P.vertex ρ') : ℝ) := by exact_mod_cast hρ'r
          unfold D at hτr hρr; push_cast at hτr hρr; linarith
        rw [S.middle_section_integral] at hmid_slice
        obtain ⟨s, w, hs_sub, hw0, hw1, hmid_eq⟩ :=
          (mem_convexHull_finite_iff ((S.middleVertSet_finite).image toReal)).mp hmid_slice
        by_contra hno; push Not at hno
        have hle1 : DR P r mid ≤ 1 := by
          rw [← hmid_eq, DR_convex_comb P r s w (fun y => y) hw1]
          calc ∑ y ∈ s, w y * DR P r y
              ≤ ∑ y ∈ s, w y * 1 := by
                refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hw0 y hy)
                obtain ⟨u, huM, rfl⟩ := hs_sub hy
                rw [DR_toReal]
                have hlt := hno u (S.middleVertSet_mem_slice huM)
                have hle : D P r u ≤ 1 := by omega
                exact_mod_cast hle
            _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
        linarith
    obtain ⟨u, hu_slice, hu_ge⟩ := hex_mid
    have hu_ht : P.h S.r0 - intPairing (F.ray S.r0) u = 1 := by
      have := (mem_slice_iff_DR.mp hu_slice).2
      rw [DR_toReal] at this; exact_mod_cast this
    refine ⟨projInt4D P σ j0 u, ?_, ?_⟩
    · show liftReal4D P σ j0 1 (toReal (projInt4D P σ j0 u)) ∈ P.toSet
      rw [← toReal_liftInt4D, liftInt4D_projInt4D P S.r0 σ j0 hr0.symm 1 u hu_ht]
      exact hu_slice.1
    · rw [projInt4D_eq_D]; exact hu_ge
  -- Apply `smallcorner_int_bound` (`k = 3`) to `R`!
  obtain ⟨i0, hbd⟩ := smallcorner_int_bound (k := 3) (by decide) hR_conv hR_closed hR_facets hR_miss
  -- Show `2 • e_{i0} ∈ R`, and its lift `p0` lies in `MiddleVertSet S`!
  let e2 : Fin 3 → ℤ := fun j => if j = i0 then 2 else 0
  have he2_mem : toReal e2 ∈ R := by
    obtain ⟨v, hvR, hv_ge⟩ := hR_reach i0
    have hv_nonneg : ∀ j, 0 ≤ v j := fun j => by
      have : (0 : ℝ) ≤ (v j : ℝ) := by simpa [toReal] using hR_nonneg _ hvR j
      exact_mod_cast this
    have hv_bd := hbd v hv_nonneg hvR
    have hcard0 : (Finset.univ.filter fun j : Fin 3 => j ≠ i0 ∧ 0 < v j).card = 0 := by omega
    have hvi0 : v i0 = 2 := by omega
    have hv_eq : v = e2 := by
      ext j; dsimp only [e2]
      by_cases hj : j = i0
      · subst hj; simp [hvi0]
      · rw [ite_eq_right hj]
        have hnot : j ∉ Finset.univ.filter fun l : Fin 3 => l ≠ i0 ∧ 0 < v l := by
          rw [Finset.card_eq_zero.mp hcard0]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
        exact le_antisymm (hnot hj) (hv_nonneg j)
    rwa [← hv_eq]
  let p0 : Fin 4 → ℤ := liftInt4D P σ j0 1 e2
  have hp0_slice : toReal p0 ∈ slice P S.r0 1 := by
    rw [toReal_liftInt4D]; exact (hy_mem_iff _).mp he2_mem
  have hp0_vert : p0 ∈ S.MiddleVertSet := by
    have hmem := hp0_slice
    rw [S.middle_section_integral] at hmem
    obtain ⟨s, w, hs_sub, hw0, hw1, hp0_eq⟩ :=
      (mem_convexHull_finite_iff ((S.middleVertSet_finite).image toReal)).mp hmem
    -- Every `u ∈ MiddleVertSet S` satisfies `D P (coneRays σ (otherThree j0 i0)) u ≤ 2`,
    -- with equality ONLY IF `u = p0`!
    set ri0 := F.coneRays σ (otherThree j0 i0)
    have hu_le2 : ∀ u ∈ S.MiddleVertSet, D P ri0 u ≤ 2 ∧ (D P ri0 u = 2 → u = p0) := by
      intro u huM
      have hu_sl := S.middleVertSet_mem_slice huM
      have hu_ht : P.h S.r0 - intPairing (F.ray S.r0) u = 1 := by
        have := (mem_slice_iff_DR.mp hu_sl).2; rw [DR_toReal] at this; exact_mod_cast this
      let vu : Fin 3 → ℤ := projInt4D P σ j0 u
      have hvu_R : toReal vu ∈ R := by
        show liftReal4D P σ j0 1 (toReal vu) ∈ P.toSet
        rw [← toReal_liftInt4D, liftInt4D_projInt4D P S.r0 σ j0 hr0.symm 1 u hu_ht]
        exact hu_sl.1
      have hvu_nonneg : ∀ j, 0 ≤ vu j := fun j => by
        have : (0 : ℝ) ≤ (vu j : ℝ) := by simpa [toReal] using hR_nonneg _ hvu_R j
        exact_mod_cast this
      have hvu_bd := hbd vu hvu_nonneg hvu_R
      have hvui0 : vu i0 = D P ri0 u := projInt4D_eq_D P σ j0 u i0
      refine ⟨by omega, fun heq2 => ?_⟩
      have hcard0 : (Finset.univ.filter fun j : Fin 3 => j ≠ i0 ∧ 0 < vu j).card = 0 := by omega
      have hvu_eq : vu = e2 := by
        ext j; dsimp only [e2]
        by_cases hj : j = i0
        · subst hj; simp [hvui0, heq2]
        · rw [ite_eq_right hj]
          have hnot : j ∉ Finset.univ.filter fun l : Fin 3 => l ≠ i0 ∧ 0 < vu l := by
            rw [Finset.card_eq_zero.mp hcard0]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
          exact le_antisymm (hnot hj) (hvu_nonneg j)
      calc u = liftInt4D P σ j0 1 vu := (liftInt4D_projInt4D P S.r0 σ j0 hr0.symm 1 u hu_ht).symm
        _ = p0 := by rw [hvu_eq]
    have hp0_ri0 : DR P ri0 (toReal p0) = 2 := by
      rw [toReal_liftInt4D, (DR_liftReal4D_incident P σ j0 1 (toReal e2)).2 i0]
      simp [e2, toReal]
    have hsum0 : ∑ y ∈ s, w y * (2 - DR P ri0 y) = 0 := by
      have h1 : ∑ y ∈ s, w y * DR P ri0 y = 2 := by
        rw [← DR_convex_comb P ri0 s w (fun y => y) hw1, hp0_eq, hp0_ri0]
      calc ∑ y ∈ s, w y * (2 - DR P ri0 y)
          = (∑ y ∈ s, w y) * 2 - ∑ y ∈ s, w y * DR P ri0 y := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 1 * 2 - 2 := by rw [hw1, h1]
        _ = 0 := by ring
    have hex_y : ∃ y ∈ s, 0 < w y := by
      by_contra hno; push Not at hno
      have : ∑ y ∈ s, w y = 0 := Finset.sum_eq_zero fun y hy => le_antisymm (hno y hy) (hw0 y hy)
      linarith
    obtain ⟨y, hys, hwy_pos⟩ := hex_y
    obtain ⟨u, huM, rfl⟩ := hs_sub hys
    have hterm0 : w (toReal u) * (2 - DR P ri0 (toReal u)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y' hy' => by
        obtain ⟨u', hu'M, rfl⟩ := hs_sub hy'
        rw [DR_toReal]
        exact mul_nonneg (hw0 _ hy') (sub_nonneg.mpr (by exact_mod_cast (hu_le2 u' hu'M).1))).mp
        hsum0 (toReal u) hys
    have hu2r : DR P ri0 (toReal u) = 2 := by
      rcases mul_eq_zero.mp hterm0 with h0 | h0
      · linarith
      · linarith
    rw [DR_toReal] at hu2r
    have hu2 : D P ri0 u = 2 := by exact_mod_cast hu2r
    rwa [← (hu_le2 u huM).2 hu2]
  -- Now apply Lemma `middlecone` at `p0 ∈ MiddleVertSet S` to prove `∑ y ≤ 2` for all `y ∈ R`!
  have hR_sum_le2 : ∀ y ∈ R, ∑ m : Fin 3, y m ≤ 2 := by
    intro y hy
    obtain ⟨m_n, w_amb, a, hw_sl, hw_step, ha0, hxeq⟩ :=
      (S.middle_section_integral_and_step).2 p0 hp0_vert (liftReal4D P σ j0 1 y) ((hy_mem_iff y).mp hy)
    -- For each `idx`, `w3 idx = projInt4D P σ j0 (w_amb idx)` has `∑ j, w3 idx j ≤ 2`.
    have hw_sum : ∀ idx : Fin m_n, ∑ m : Fin 3, DR P (F.coneRays σ (otherThree j0 m)) (toReal (w_amb idx)) ≤ 2 := by
      intro idx
      have hht : P.h S.r0 - intPairing (F.ray S.r0) (w_amb idx) = 1 := by
        have := (mem_slice_iff_DR.mp (hw_sl idx)).2; rw [DR_toReal] at this; exact_mod_cast this
      let v : Fin 3 → ℤ := projInt4D P σ j0 (w_amb idx)
      have hv_R : toReal v ∈ R := by
        show liftReal4D P σ j0 1 (toReal v) ∈ P.toSet
        rw [← toReal_liftInt4D, liftInt4D_projInt4D P S.r0 σ j0 hr0.symm 1 (w_amb idx) hht]
        exact (hw_sl idx).1
      have hv_nonneg : ∀ j, 0 ≤ v j := fun j => by
        have : (0 : ℝ) ≤ (v j : ℝ) := by simpa [toReal] using hR_nonneg _ hv_R j
        exact_mod_cast this
      have hv_le1 : ∀ j : Fin 3, j ≠ i0 → v j ≤ 1 := by
        intro j hji
        dsimp only [v]; rw [projInt4D_eq_D]
        refine hw_step idx (F.coneRays σ (otherThree j0 j)) ?_
        have hp0_j : DR P (F.coneRays σ (otherThree j0 j)) (toReal p0) = 0 := by
          rw [toReal_liftInt4D, (DR_liftReal4D_incident P σ j0 1 (toReal e2)).2 j]
          simp [e2, hji, toReal]
        rw [DR_toReal] at hp0_j; exact_mod_cast hp0_j
      have hv_bd := hbd v hv_nonneg hv_R
      have hsum_int : ∑ j : Fin 3, v j
          = v i0 + ((Finset.univ.filter fun j : Fin 3 => j ≠ i0 ∧ 0 < v j).card : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        congr 1
        have hterm : ∀ j ∈ Finset.univ.erase i0, v j = if j ≠ i0 ∧ 0 < v j then (1 : ℤ) else 0 := by
          intro j hj
          have hne := (Finset.mem_erase.mp hj).1
          have h0' := hv_nonneg j; have h1' := hv_le1 j hne
          split_ifs <;> omega
        rw [Finset.sum_congr rfl hterm]
        have hfilt : (Finset.univ.erase i0).filter (fun j : Fin 3 => j ≠ i0 ∧ 0 < v j)
            = Finset.univ.filter (fun j : Fin 3 => j ≠ i0 ∧ 0 < v j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          tauto
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one, hfilt]
      have hle_int : ∑ j : Fin 3, v j ≤ 2 := by omega
      have hle_r : ((∑ j : Fin 3, v j : ℤ) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hle_int
      rw [Int.cast_sum] at hle_r
      refine le_trans (le_of_eq ?_) hle_r
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [DR_toReal, ← projInt4D_eq_D]
    -- Evaluate `∑ m, DR P (coneRays σ (otherThree j0 m))` on `hxeq`.
    have hp0_sum : ∑ m : Fin 3, DR P (F.coneRays σ (otherThree j0 m)) (toReal p0) = 2 := by
      have hterm : ∀ m : Fin 3,
          DR P (F.coneRays σ (otherThree j0 m)) (toReal p0) = if m = i0 then (2 : ℝ) else 0 := by
        intro m
        rw [toReal_liftInt4D, (DR_liftReal4D_incident P σ j0 1 (toReal e2)).2 m]
        dsimp [e2, toReal]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun m _ => hterm m]; simp
    have hy_eq_sum : ∑ m : Fin 3, y m
        = (∑ m : Fin 3, DR P (F.coneRays σ (otherThree j0 m)) (toReal p0)) +
          ∑ idx : Fin m_n, a idx *
            ((∑ m : Fin 3, DR P (F.coneRays σ (otherThree j0 m)) (toReal (w_amb idx))) -
             (∑ m : Fin 3, DR P (F.coneRays σ (otherThree j0 m)) (toReal p0))) := by
      have h1 : ∀ m : Fin 3,
          y m = DR P (F.coneRays σ (otherThree j0 m)) (toReal p0) +
            ∑ idx : Fin m_n, a idx *
              (DR P (F.coneRays σ (otherThree j0 m)) (toReal (w_amb idx)) -
               DR P (F.coneRays σ (otherThree j0 m)) (toReal p0)) := by
        intro m
        rw [← (DR_liftReal4D_incident P σ j0 1 y).2 m, hxeq]
        unfold DR
        rw [pairing_add_right, pairing_sum_right]
        have hterm : ∀ idx : Fin m_n,
            pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m))))
              (a idx • (toReal (w_amb idx) - toReal p0))
            = -a idx * (((P.h (F.coneRays σ (otherThree j0 m)) : ℝ) -
                pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m)))) (toReal (w_amb idx))) -
                ((P.h (F.coneRays σ (otherThree j0 m)) : ℝ) -
                pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m)))) (toReal p0))) := by
          intro idx; rw [pairing_smul_right, pairing_sub_right]; ring
        simp_rw [hterm, neg_mul, Finset.sum_neg_distrib]
        ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hy_eq_sum, hp0_sum]
    have hnonpos : ∑ idx : Fin m_n, a idx *
        ((∑ m : Fin 3, DR P (F.coneRays σ (otherThree j0 m)) (toReal (w_amb idx))) - 2) ≤ 0 :=
      Finset.sum_nonpos fun idx _ =>
        mul_nonpos_of_nonneg_of_nonpos (ha0 idx) (sub_nonpos.mpr (hw_sum idx))
    linarith
  -- Deduce `2 • e_k ∈ R` for ALL `k : Fin 3`!
  have hR_2e : ∀ k : Fin 3, (fun j : Fin 3 => if j = k then (2 : ℝ) else 0) ∈ R := by
    intro k
    obtain ⟨v, hvR, hv_ge⟩ := hR_reach k
    have hv_nonneg : ∀ j, 0 ≤ v j := fun j => by
      have : (0 : ℝ) ≤ (v j : ℝ) := by simpa [toReal] using hR_nonneg _ hvR j
      exact_mod_cast this
    have hv_sum : ∑ j : Fin 3, v j ≤ 2 := by
      have h := hR_sum_le2 (toReal v) hvR
      have : ((∑ j : Fin 3, v j : ℤ) : ℝ) ≤ (2 : ℝ) := by simpa [Int.cast_sum, toReal] using h
      exact_mod_cast this
    have hvk : v k = 2 := by
      have hle := Finset.single_le_sum (fun j _ => hv_nonneg j) (Finset.mem_univ k)
      omega
    have hv_eq : toReal v = fun j : Fin 3 => if j = k then (2 : ℝ) else 0 := by
      ext j; dsimp [toReal]
      by_cases hj : j = k
      · subst hj; simp [hvk]
      · rw [ite_eq_right hj]
        have hpair : v k + v j ≤ ∑ l : Fin 3, v l := by
          have hsub : ({k, j} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hv_nonneg l
          rwa [Finset.sum_pair (Ne.symm hj)] at this
        have := hv_nonneg j
        have hvj0 : v j = 0 := by omega
        simp [hvj0]
    rwa [← hv_eq]
  -- Construct the `IsMiddleSimplex S` witness for `2 Δ_3`!
  let verts : Fin 4 → Fin 4 → ℝ := Fin.cases
    (liftReal4D P σ j0 1 0)
    (fun k => liftReal4D P σ j0 1 (fun j => if j = k then 2 else 0))
  refine ⟨⟨verts, ?_, ?_⟩⟩
  · -- Affine independence of `verts`.
    rw [affineIndependent_iff_linearIndependent_vsub ℝ verts 0, Fintype.linearIndependent_iff]
    intro g hg i
    set m : Fin 3 := i.1.pred i.2
    have hm_succ : m.succ = i.1 := Fin.succ_pred i.1 i.2
    have hdiff_eq : ∀ l : { l : Fin 4 // l ≠ 0 },
        verts l.1 -ᵥ verts 0 = (2 : ℝ) • toReal (F.edgeStep σ (otherThree j0 (l.1.pred l.2))) := by
      intro l
      have hp : (l.1.pred l.2).succ = l.1 := Fin.succ_pred l.1 l.2
      rw [vsub_eq_sub]
      conv_lhs => rw [← hp]
      dsimp only [verts, Fin.cases_zero, Fin.cases_succ, liftReal4D]
      ext idx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Finset.sum_apply, zero_mul, Finset.sum_const_zero, add_zero]
      have hsing : ∑ k : Fin 3, (if k = l.1.pred l.2 then (2 : ℝ) else 0) *
            toReal (F.edgeStep σ (otherThree j0 k)) idx
          = 2 * toReal (F.edgeStep σ (otherThree j0 (l.1.pred l.2))) idx := by
        have : ∀ k : Fin 3, (if k = l.1.pred l.2 then (2 : ℝ) else 0) *
              toReal (F.edgeStep σ (otherThree j0 k)) idx
            = if k = l.1.pred l.2 then 2 * toReal (F.edgeStep σ (otherThree j0 k)) idx else 0 := by
          intro k; split_ifs <;> simp
        simp_rw [this]; simp
      linarith
    have hpair := congrArg (pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m))))) hg
    rw [pairing_sum_right] at hpair
    have hzero : pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m)))) 0 = 0 := by simp [pairing]
    rw [hzero] at hpair
    have hterm : ∀ l : { l : Fin 4 // l ≠ 0 },
        pairing (toReal (F.ray (F.coneRays σ (otherThree j0 m)))) (g l • (verts l.1 -ᵥ verts 0))
        = if l = i then -2 * g i else 0 := by
      intro l
      rw [hdiff_eq l, pairing_smul_right, pairing_smul_right, pairing_toReal,
        F.intPairing_coneRay_edgeStep]
      by_cases hli : l = i
      · subst hli; simp [m]; ring
      · have hne : otherThree j0 m ≠ otherThree j0 (l.1.pred l.2) := by
          intro heq
          have hp := otherThree_injective j0 heq
          apply hli; apply Subtype.ext
          rw [← hm_succ, hp, Fin.succ_pred]
        simp [hli, hne]
    rw [Finset.sum_congr rfl fun l _ => hterm l] at hpair
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hpair
    linarith
  · -- `slice P S.r0 1 = convexHull ℝ (Set.range verts)`.
    apply Set.Subset.antisymm
    · intro x hx
      have hx1 : DR P (F.coneRays σ j0) x = 1 := by rw [← hr0]; exact (mem_slice_iff_DR.mp hx).2
      let y : Fin 3 → ℝ := projR x
      have hy_R : y ∈ R := by
        rw [hy_mem_iff, liftReal4D_projReal P σ j0 x hx1]; exact hx
      let lam : Fin 4 → ℝ := Fin.cases (1 - (∑ m : Fin 3, y m) / 2) (fun m => y m / 2)
      have hlam0 : ∀ i : Fin 4, 0 ≤ lam i := by
        intro i; cases i using Fin.cases with
        | zero => simp only [lam, Fin.cases_zero]; linarith [hR_sum_le2 y hy_R]
        | succ m => simp only [lam, Fin.cases_succ]; linarith [hR_nonneg y hy_R m]
      have hlam1 : ∑ i : Fin 4, lam i = 1 := by
        rw [Fin.sum_univ_succ]; simp only [lam, Fin.cases_zero, Fin.cases_succ]
        rw [← Finset.sum_div]; ring
      have hcomb : ∑ i : Fin 4, lam i • verts i = x := by
        rw [← liftReal4D_projReal P σ j0 x hx1, Fin.sum_univ_succ]
        simp only [lam, verts, Fin.cases_zero, Fin.cases_succ]
        ext idx
        simp only [liftReal4D, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Finset.sum_apply, Int.cast_one, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        have htail : ∑ m : Fin 3, (y m / 2) *
              (toReal (P.vertex σ) idx + toReal (F.edgeStep σ j0) idx +
                ∑ k : Fin 3, (if k = m then (2 : ℝ) else 0) *
                  toReal (F.edgeStep σ (otherThree j0 k)) idx)
            = ((∑ m : Fin 3, y m) / 2) * (toReal (P.vertex σ) idx + toReal (F.edgeStep σ j0) idx) +
              ∑ m : Fin 3, y m * toReal (F.edgeStep σ (otherThree j0 m)) idx := by
          have hinner : ∀ m : Fin 3,
              ∑ k : Fin 3, (if k = m then (2 : ℝ) else 0) * toReal (F.edgeStep σ (otherThree j0 k)) idx
              = 2 * toReal (F.edgeStep σ (otherThree j0 m)) idx := fun m => by
            have : ∀ k : Fin 3, (if k = m then (2 : ℝ) else 0) *
                  toReal (F.edgeStep σ (otherThree j0 k)) idx
                = if k = m then 2 * toReal (F.edgeStep σ (otherThree j0 k)) idx else 0 := fun k => by
              split_ifs <;> simp
            simp_rw [this]; simp
          simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [htail]
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hlam0 i) hlam1
        (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    · refine convexHull_min ?_ (slice_convex P S.r0 1)
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact (hy_mem_iff 0).mp hR_zero
      | succ k => exact (hy_mem_iff _).mp (hR_2e k)

/-- **Appendix B.2 (Full splitting theorem):**
    In dimension `4`, if at a cone `σ` all proper corners of `[0, 1]^4` lie in `P` while
    `1 ∉ P`, and one incident height `r0 = F.coneRays σ j0` has width `2` with parallel opposite
    facet `r1`, then for every common-fan partner `Q` and every `z ∈ (P + Q) ∩ ℤ^4`,
    we have `Split P Q z`. -/
theorem missing_middle_corner_splits (σ : F.ConeIdx) (j0 : Fin 4)
    (S : ParallelSlab2 P) (hr0 : S.r0 = F.coneRays σ j0)
    (hproper : ∀ T : Finset (Fin 4), T ≠ Finset.univ →
      InP P (chartPt P σ (fun j => if j ∈ T then 1 else 0)))
    (hmiss : ¬ InP P (chartPt P σ (fun _ => 1)))
    (Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) (hz : InP (P.add Q) z) :
    Split P Q z := by
  by_cases hreach : ∀ k : Fin 3, Reaches4D P (F.coneRays σ (otherThree j0 k))
  · obtain ⟨hs⟩ := missing_middle_corner_is_two_simplex σ j0 S hr0 hproper hmiss hreach
    exact narrow_simplex_middle_split_4d S hs Q z hz
  · push Not at hreach
    obtain ⟨k, hk⟩ := hreach
    exact two_planes_split_4d P Q P (F.coneRays σ (otherThree j0 k))
      (twoPlanes4D_of_thin _ hk) z hz

end AppendixB2

end Oda4D
