/-
  Oda4D/Complementary.lean
  Formalization of Marked Triangles Outside Marked Tetrahedra and Complementary Marks
  (Sections 4.1–4.2 and Section 8 of `Oda_4D_Simplified.tex`):
  1. `CompBoxAt`, `permuteFan` / `permutePolytope`, and smooth 2-face unit-triangle
     characterization (`twoface_missing_one_one_is_unit_triangle`).
  2. `TriFace4D` and `MarkedTri4D` (marked triangular 2-face outside marked tetrahedra),
     and slope nonnegativity (`marked_tri_slopes_nonneg`, `marked_tri_slopes_pos_or_split`).
  3. Lemma `incline` (`marked_tri_incline_far_facet`, `marked_tri_incline_split_of_Ht_le_2`).
  4. Lemma `depth` (Triangle part, `marked_tri_depth_ge_five`):
     `Split P Q z ∨ 5 ≤ D (P.add Q) T.xRay z + D (P.add Q) T.tRay z`.
  5. Section 8, Proposition `common` (`ComplementaryMarks4D`, `complementary_marks_box_or_split`):
     `Split P Q z ∨ CompBoxAt P Q z σ`, covering 0, 1, and 2 zero slopes (`compNoZero`,
     `compOneZero`, `compTwoZeroC2`, `compTwoZero11`).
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
  intPairing_add_right intPairing_sub_right intPairing_smul_right)

/-! ### 1. Local Box Predicate, Fan Coordinate Permutation, and 2-Face Unit Triangle Lemma -/

section Helpers

/-- Local unimodular 4D box placement at maximal cone `σ` matching `BoxTemplates.lean`. -/
def CompBoxAt {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ) (σ : F.ConeIdx) : Prop :=
  ∃ (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4),
    (∀ S : Finset (Fin 4), InP P (chartPt P σ (fun j => T.pCorner S (π.symm j)))) ∧
    (∀ S : Finset (Fin 4), InP Q (chartPt Q σ (fun j => T.qCorner S (π.symm j)))) ∧
    (∀ k : Fin 4, T.cost k ≤ D (P.add Q) (F.coneRays σ (π k)) z)

lemma D_add_comm_comp {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (z : Fin d → ℤ) : D (Q.add P) r z = D (P.add Q) r z := by
  simp only [D, SmoothPolytopeD.add]; ring

lemma inP_add_comm_comp {d : ℕ} {F : SmoothFanD d} {P Q : SmoothPolytopeD F} {z : Fin d → ℤ}
    (hz : InP (P.add Q) z) : InP (Q.add P) z := fun r => by
  rw [D_add_comm_comp]; exact hz r

lemma CompBoxAt.symm {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (h : CompBoxAt Q P z σ) : CompBoxAt P Q z σ := by
  obtain ⟨T, π, hQ, hP, hcost⟩ := h
  refine ⟨T.swap, π, hP, hQ, fun k => ?_⟩
  simpa [D_add_comm_comp] using hcost k

lemma D_add_pt_comp {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (p q : Fin d → ℤ) : D (P.add Q) r (p + q) = D P r p + D Q r q := by
  simp only [D, SmoothPolytopeD.add, intPairing_add_right]; ring

lemma D_add_sum_comp {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (r : F.RayIdx)
    (z : Fin d → ℤ) : D (P.add Q) r z = D P r z + Q.h r := by
  simp only [D, SmoothPolytopeD.add]; ring

lemma chartPt_add_comp {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F) (σ : F.ConeIdx)
    (a b : Fin d → ℤ) :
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

lemma chartPtR_convex_comp {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F} {σ : F.ConeIdx}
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
    rw [hsum]; linarith
  rw [hcomb]
  exact L.convex_toSet h₁ h₂ ha hb hab

/-- Permuting the ray slots of every cone in a smooth `d`-dimensional fan `F`. -/
private lemma unimodInv_submatrix_perm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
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
    have hrc := congrFun (congrFun hmul r) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using hrc
  have hM'inv : M' * unimodInv M' = 1 := mul_unimodInv hdet'
  have hEq : B = unimodInv M' := by
    calc B = B * 1 := (Matrix.mul_one B).symm
      _ = B * (M' * unimodInv M') := by rw [hM'inv]
      _ = (B * M') * unimodInv M' := (Matrix.mul_assoc B M' (unimodInv M')).symm
      _ = 1 * unimodInv M' := by rw [hBM]
      _ = unimodInv M' := Matrix.one_mul _
  have hkj := congrFun (congrFun hEq k) j
  simpa [B] using hkj.symm

/-- Reorder the `d` cone-ray slots of each maximal cone `σ` of `F` via `perm σ`. -/
def permuteFan {d : ℕ} (F : SmoothFanD d) (perm : F.ConeIdx → Equiv.Perm (Fin d)) :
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
    exact (unimodInv_submatrix_perm (F.coneMatrix σ) (F.cone_unimod σ) (perm σ)).1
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
      have hinv := (unimodInv_submatrix_perm (F.coneMatrix σ) (F.cone_unimod σ) (perm σ)).2
      simp only [Equiv.apply_symm_apply]
      have hfun : (fun k => -unimodInv ((F.coneMatrix σ).submatrix (perm σ) id) k j)
          = (fun k => -unimodInv (F.coneMatrix σ) k (perm σ j)) := by
        ext k; rw [hinv k j]
      rw [hfun]
      exact hopp_pair

/-- Pull a smooth polytope `L` on `F` back to `permuteFan F perm` (unchanged `h` and `vertex`). -/
def permutePolytope {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) : SmoothPolytopeD (permuteFan F perm) where
  h := L.h
  vertex := L.vertex
  vertex_le := L.vertex_le
  vertex_tight σ j := L.vertex_tight σ (perm σ j)
  vertex_strict σ i hi := L.vertex_strict σ i fun j => by
    have := hi ((perm σ).symm j)
    simpa [permuteFan] using this

lemma edgeStep_permuteFan {d : ℕ} (F : SmoothFanD d) (perm : F.ConeIdx → Equiv.Perm (Fin d))
    (σ : F.ConeIdx) (j : Fin d) :
    (permuteFan F perm).edgeStep σ j = F.edgeStep σ (perm σ j) := by
  ext k
  have hsub : (permuteFan F perm).coneMatrix σ = (F.coneMatrix σ).submatrix (perm σ) id := rfl
  simp only [SmoothFanD.edgeStep, hsub]
  rw [(unimodInv_submatrix_perm (F.coneMatrix σ) (F.cone_unimod σ) (perm σ)).2 k j]

lemma D_permutePolytope {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (r : F.RayIdx) (p : Fin d → ℤ) :
    D (permutePolytope L perm) r p = D L r p := rfl

lemma DR_permutePolytope {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (r : F.RayIdx) (x : Fin d → ℝ) :
    DR (permutePolytope L perm) r x = DR L r x := rfl

lemma inP_permutePolytope {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) {p : Fin d → ℤ} :
    InP (permutePolytope L perm) p ↔ InP L p := Iff.rfl

lemma mem_toSet_permutePolytope {d : ℕ} {F : SmoothFanD d} {L : SmoothPolytopeD F}
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) {x : Fin d → ℝ} :
    x ∈ (permutePolytope L perm).toSet ↔ x ∈ L.toSet := Iff.rfl

lemma permutePolytope_add {d : ℕ} {F : SmoothFanD d} (P Q : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) :
    (permutePolytope P perm).add (permutePolytope Q perm) = permutePolytope (P.add Q) perm := rfl

lemma split_permutePolytope {d : ℕ} {F : SmoothFanD d} {P Q : SmoothPolytopeD F}
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) {z : Fin d → ℤ} :
    Split (permutePolytope P perm) (permutePolytope Q perm) z ↔ Split P Q z := Iff.rfl

lemma chartPt_permutePolytope {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (σ : F.ConeIdx) (coords : Fin d → ℤ) :
    chartPt (permutePolytope L perm) σ coords = chartPt L σ (fun j => coords ((perm σ).symm j)) := by
  unfold chartPt
  change L.vertex σ + ∑ j : Fin d, coords j • (permuteFan F perm).edgeStep σ j = _
  simp_rw [edgeStep_permuteFan]
  congr 1
  rw [← Equiv.sum_comp (perm σ) (fun j => coords ((perm σ).symm j) • F.edgeStep σ j)]
  refine Finset.sum_congr rfl fun k _ => by simp

lemma chartPtR_permutePolytope {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (σ : F.ConeIdx) (coords : Fin d → ℝ) :
    chartPtR (permutePolytope L perm) σ coords = chartPtR L σ (fun j => coords ((perm σ).symm j)) := by
  unfold chartPtR
  change toReal (L.vertex σ) + ∑ j : Fin d, coords j • toReal ((permuteFan F perm).edgeStep σ j) = _
  simp_rw [edgeStep_permuteFan]
  congr 1
  rw [← Equiv.sum_comp (perm σ) (fun j => coords ((perm σ).symm j) • toReal (F.edgeStep σ j))]
  refine Finset.sum_congr rfl fun k _ => by simp

lemma edgeLength_permutePolytope {d : ℕ} {F : SmoothFanD d} (L : SmoothPolytopeD F)
    (perm : F.ConeIdx → Equiv.Perm (Fin d)) (σ : F.ConeIdx) (j : Fin d) :
    (permutePolytope L perm).edgeLength σ j = L.edgeLength σ (perm σ j) := rfl

lemma oppRay_permuteFan {d : ℕ} (F : SmoothFanD d) (perm : F.ConeIdx → Equiv.Perm (Fin d))
    (σ : F.ConeIdx) (j : Fin d) (L : SmoothPolytopeD F) :
    oppRay (permuteFan F perm) σ j = oppRay F σ (perm σ j) := by
  have h1 : D L (oppRay (permuteFan F perm) σ j) (L.vertex σ) = L.edgeLength σ (perm σ j) :=
    D_oppRay_eq_edgeLength (permutePolytope L perm) σ j
  have h2 : D L (oppRay (permuteFan F perm) σ j) (L.vertex (F.adj σ (perm σ j))) = 0 := by
    have h0 := D_tight (permutePolytope L perm) ((permuteFan F perm).adj σ j)
      (oppIdx (permuteFan F perm) σ j)
    exact h0
  exact eq_oppRay_of_tight_adj (by linarith [L.edgeLength_pos σ (perm σ j)]) h2

lemma fin2_cases_eq (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

lemma fin4_cases_eq (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma continuous_sum_comp {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Unit-triangle characterization of any smooth 2-face missing `(1, 1)`** (Lemma `smallcorner`,
    `k = 2`): if the 2-face at cone `σ` spanned by distinct slots `j_x, j_t` misses `(1, 1)`,
    then both incident edges have length `1`, they share the same opposite facet `W`, and
    `E F W (F.edgeStep σ j_t) = 1`, so `W = 1 - x - t + ∑_{l ∉ {j_x, j_t}} (-E(W, e_l)) s_l`. -/
theorem twoface_missing_one_one_is_unit_triangle {d : ℕ} {F : SmoothFanD d}
    (L : SmoothPolytopeD F) (σ : F.ConeIdx) {j_x j_t : Fin d} (hne : j_x ≠ j_t)
    (hmiss : ¬ InP L (twoFacePt L σ j_x j_t 1 1)) :
    L.edgeLength σ j_x = 1 ∧ L.edgeLength σ j_t = 1 ∧
    oppRay F σ j_x = oppRay F σ j_t ∧
    E F (oppRay F σ j_x) (F.edgeStep σ j_t) = 1 := by
  let R : Set (Fin 2 → ℝ) := {u | twoFacePtR L σ j_x j_t (u 0) (u 1) ∈ L.toSet}
  have hR_conv : Convex ℝ R := by
    rintro u hu v hv a b ha hb hab
    have hconv := chartPtR_convex_comp hu hv ha hb hab
    change twoFacePtR L σ j_x j_t (a * u 0 + b * v 0) (a * u 1 + b * v 1) ∈ L.toSet
    convert hconv using 1
    unfold twoFacePtR; congr 1; ext l; split_ifs <;> ring
  have hR_closed : IsClosed R := by
    have hcont : Continuous (fun u : Fin 2 → ℝ => twoFacePtR L σ j_x j_t (u 0) (u 1)) := by
      unfold twoFacePtR chartPtR
      refine continuous_const.add ?_
      refine continuous_sum_comp (β := Fin d → ℝ) Finset.univ (fun l (u : Fin 2 → ℝ) =>
        (if l = j_x then u 0 else if l = j_t then u 1 else 0) • toReal (F.edgeStep σ l)) fun l _ => ?_
      refine continuous_pi fun k => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases h1 : l = j_x
      · subst h1; simp only [ite_true]
        exact (continuous_apply (0 : Fin 2)).mul continuous_const
      · by_cases h2 : l = j_t
        · subst h2; simp only [h1, ite_false, ite_true]
          exact (continuous_apply (1 : Fin 2)).mul continuous_const
        · simp only [h1, h2, ite_false]
          exact continuous_const.mul continuous_const
    exact L.isCompact_toSet.isClosed.preimage hcont
  have hstep_mem : ∀ (j : Fin d), toReal (L.vertex σ + F.edgeStep σ j) ∈ L.toSet :=
    fun j => L.first_step_mem σ j
  have h10 : twoFacePtR L σ j_x j_t 1 0 ∈ L.toSet := by
    convert hstep_mem j_x using 1
    unfold twoFacePtR chartPtR
    rw [toReal_add]
    congr 1
    have hterm : ∀ l : Fin d,
        (if l = j_x then (1 : ℝ) else if l = j_t then 0 else 0) • toReal (F.edgeStep σ l)
          = if l = j_x then toReal (F.edgeStep σ j_x) else 0 := by
      intro l; by_cases h : l = j_x
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl fun l _ => hterm l]; simp
  have h01 : twoFacePtR L σ j_x j_t 0 1 ∈ L.toSet := by
    convert hstep_mem j_t using 1
    unfold twoFacePtR chartPtR
    rw [toReal_add]
    congr 1
    have hterm : ∀ l : Fin d,
        (if l = j_x then (0 : ℝ) else if l = j_t then 1 else 0) • toReal (F.edgeStep σ l)
          = if l = j_t then toReal (F.edgeStep σ j_t) else 0 := by
      intro l; by_cases h1 : l = j_x
      · subst h1; simp [hne]
      · by_cases h2 : l = j_t
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl fun l _ => hterm l]; simp
  have hfacets : ∀ i : Fin 2, (fun j => if j = i then (0 : ℝ) else 1) ∈ R := fun i => by
    fin_cases i
    · simpa [R] using h01
    · simpa [R] using h10
  have hmissR : (fun _ : Fin 2 => (1 : ℝ)) ∉ R := by
    intro hmem
    apply hmiss
    rw [inP_iff, toReal_twoFacePt]
    simpa [R] using hmem
  obtain ⟨i₀, hi₀⟩ := smallcorner_int_bound (k := 2) (by decide) hR_conv hR_closed hfacets hmissR
  -- Core asymmetric step: if coordinate `j1` satisfies the `smallcorner` bound, conclude all 4 facts.
  have hdir : ∀ {j1 j2 : Fin d}, j1 ≠ j2 →
      (∀ a b : ℤ, 0 ≤ a → 0 ≤ b → twoFacePtR L σ j1 j2 (a : ℝ) (b : ℝ) ∈ L.toSet →
        a + (if 0 < b then 1 else 0) ≤ 1) →
      L.edgeLength σ j1 = 1 ∧ L.edgeLength σ j2 = 1 ∧
      oppRay F σ j1 = oppRay F σ j2 ∧ E F (oppRay F σ j1) (F.edgeStep σ j2) = 1 := by
    intro j1 j2 h12 hbd
    have hlen1 : L.edgeLength σ j1 = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ L.edgeLength σ j1 := by have := L.edgeLength_pos σ j1; omega
      have hmem2 : toReal (L.vertex σ) + (2 : ℝ) • toReal (F.edgeStep σ j1) ∈ L.toSet :=
        edge_point_mem L σ j1 (by norm_num) (by exact_mod_cast hge2)
      have h20 : twoFacePtR L σ j1 j2 ((2 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ∈ L.toSet := by
        convert hmem2 using 1
        unfold twoFacePtR chartPtR
        congr 1
        have hterm : ∀ l : Fin d,
            (if l = j1 then ((2 : ℤ) : ℝ) else if l = j2 then ((0 : ℤ) : ℝ) else 0) • toReal (F.edgeStep σ l)
              = if l = j1 then (2 : ℝ) • toReal (F.edgeStep σ j1) else 0 := by
          intro l; by_cases h : l = j1
          · subst h; simp
          · simp [h]
        rw [Finset.sum_congr rfl fun l _ => hterm l]; simp
      have hle := hbd 2 0 (by omega) (by omega) h20
      omega
    set τ := F.adj σ j1
    obtain ⟨m2, hm2⟩ := F.adj_shares σ j1 j2 h12.symm
    let p_next := L.vertex τ + F.edgeStep τ m2
    have hp_inP : InP L p_next := InP.step L τ m2
    have hτ_slacks : ∀ l : Fin d, D L (F.coneRays σ l) (L.vertex τ) = if l = j1 then 1 else 0 := by
      intro l
      by_cases hl : l = j1
      · subst hl
        rw [ite_eq_left rfl, L.vertex_adj_eq σ l, hlen1, one_smul, D_add, D_tight]
        have he := F.intPairing_coneRay_edgeStep σ l l
        simp only [ite_true] at he
        change 0 - intPairing (F.ray (F.coneRays σ l)) (F.edgeStep σ l) = 1
        rw [he]; ring
      · rw [ite_eq_right hl]
        obtain ⟨ml, hml⟩ := F.adj_shares σ j1 l hl
        rw [← hml, D_tight]
    have hp_j2 : D L (F.coneRays σ j2) p_next = 1 := by
      dsimp only [p_next]; rw [← hm2, D_add, D_tight]
      have he := F.intPairing_coneRay_edgeStep τ m2 m2
      simp only [ite_true] at he
      change 0 - intPairing (F.ray (F.coneRays τ m2)) (F.edgeStep τ m2) = 1
      rw [he]; ring
    have hp_other : ∀ l : Fin d, l ≠ j1 → l ≠ j2 → D L (F.coneRays σ l) p_next = 0 := by
      intro l hl1 hl2
      obtain ⟨ml, hml⟩ := F.adj_shares σ j1 l hl1
      have hne_m : ml ≠ m2 := by
        intro heq; rw [heq, hm2] at hml
        exact hl2 (F.coneRays_injective σ hml.symm)
      dsimp only [p_next]; rw [← hml, D_add, D_tight]
      have he := F.intPairing_coneRay_edgeStep τ ml m2
      simp only [ite_eq_right hne_m] at he
      change 0 - intPairing (F.ray (F.coneRays τ ml)) (F.edgeStep τ m2) = 0
      rw [he]; ring
    set a := D L (F.coneRays σ j1) p_next
    have ha0 : 0 ≤ a := hp_inP (F.coneRays σ j1)
    have hp_eq : p_next = twoFacePt L σ j1 j2 a 1 := by
      rw [← chartPt_coords L σ p_next]
      unfold twoFacePt
      congr 1; ext l
      by_cases h1 : l = j1
      · subst h1; simp [a]
      · by_cases h2 : l = j2
        · subst h2; simp [h1, hp_j2]
        · simp [h1, h2, hp_other l h1 h2]
    have hp_memR : twoFacePtR L σ j1 j2 (a : ℝ) ((1 : ℤ) : ℝ) ∈ L.toSet := by
      rw [← toReal_twoFacePt, ← hp_eq]
      exact inP_iff.mp hp_inP
    have ha_le := hbd a 1 ha0 (by omega) hp_memR
    have ha_zero : a = 0 := by omega
    have hp_eq01 : p_next = L.vertex σ + F.edgeStep σ j2 := by
      rw [hp_eq, ha_zero]
      unfold twoFacePt chartPt
      congr 1
      have hterm : ∀ l : Fin d,
          (if l = j1 then (0 : ℤ) else if l = j2 then 1 else 0) • F.edgeStep σ l
            = if l = j2 then F.edgeStep σ j2 else 0 := by
        intro l; by_cases h1 : l = j1
        · subst h1; simp [h12]
        · by_cases h2 : l = j2
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl fun l _ => hterm l]; simp
    have hne_opp : oppIdx F σ j1 ≠ m2 := by
      intro heq
      have h1 : oppRay F σ j1 = F.coneRays σ j2 := by unfold oppRay; rw [heq, hm2]
      exact oppRay_ne_coneRays F σ j1 j2 h1.symm
    have hp_opp0 : D L (oppRay F σ j1) p_next = 0 := by
      dsimp only [p_next, oppRay]
      rw [D_add, D_tight]
      have he := F.intPairing_coneRay_edgeStep τ (oppIdx F σ j1) m2
      simp only [ite_eq_right hne_opp] at he
      change 0 - intPairing (F.ray (F.coneRays τ (oppIdx F σ j1))) (F.edgeStep τ m2) = 0
      rw [he]; ring
    rw [hp_eq01, D_add, D_oppRay_eq_edgeLength, hlen1] at hp_opp0
    have hE1 : E F (oppRay F σ j1) (F.edgeStep σ j2) = 1 := by omega
    have hadj2_opp : D L (oppRay F σ j1) (L.vertex (F.adj σ j2)) = 1 - L.edgeLength σ j2 := by
      rw [L.vertex_adj_eq σ j2, D_add, E_smul, D_oppRay_eq_edgeLength, hlen1, hE1, mul_one]
    have hadj2_nn : 0 ≤ D L (oppRay F σ j1) (L.vertex (F.adj σ j2)) :=
      InP.vert L (F.adj σ j2) (oppRay F σ j1)
    have hlen2_pos := L.edgeLength_pos σ j2
    have hlen2 : L.edgeLength σ j2 = 1 := by omega
    have hadj2_zero : D L (oppRay F σ j1) (L.vertex (F.adj σ j2)) = 0 := by omega
    have hopp_eq : oppRay F σ j1 = oppRay F σ j2 :=
      eq_oppRay_of_tight_adj (by rw [D_oppRay_eq_edgeLength, hlen1]; omega) hadj2_zero
    exact ⟨hlen1, hlen2, hopp_eq, hE1⟩
  fin_cases i₀
  · refine hdir hne fun a b ha hb hmem => ?_
    have h := hi₀ ![a, b] (fun k => by fin_cases k <;> assumption)
      (by simpa [R, toReal] using hmem)
    change (![a, b] : Fin 2 → ℤ) 0 +
      ((Finset.univ.filter fun j : Fin 2 => j ≠ 0 ∧ 0 < (![a, b] : Fin 2 → ℤ) j).card : ℤ) ≤ 2 - 1 at h
    have hcard : ((Finset.univ.filter fun j : Fin 2 => j ≠ 0 ∧ 0 < (![a, b] : Fin 2 → ℤ) j).card : ℤ)
        = if 0 < b then 1 else 0 := by
      split_ifs with hbpos
      · have hfilt : (Finset.univ.filter fun j : Fin 2 => j ≠ 0 ∧ 0 < (![a, b] : Fin 2 → ℤ) j) = {1} := by
          ext j; fin_cases j <;> simp [hbpos]
        rw [hfilt]; simp
      · have hfilt : (Finset.univ.filter fun j : Fin 2 => j ≠ 0 ∧ 0 < (![a, b] : Fin 2 → ℤ) j) = ∅ := by
          ext j; fin_cases j <;> simp [hbpos]
        rw [hfilt]; simp
    simp only [Matrix.cons_val_zero] at h
    rw [hcard] at h
    omega
  · have hres := hdir hne.symm fun a b ha hb hmem => ?_
    · refine ⟨hres.2.1, hres.1, hres.2.2.1.symm, ?_⟩
      rw [← hres.2.2.1]
      exact E_oppRay_edgeStep F σ j_t
    · have hswap : twoFacePtR L σ j_x j_t (b : ℝ) (a : ℝ) ∈ L.toSet := by
        convert hmem using 1
        unfold twoFacePtR; congr 1; ext l
        by_cases h1 : l = j_x
        · subst h1; simp [hne]
        · by_cases h2 : l = j_t
          · subst h2; simp [h1]
          · simp [h1, h2]
      have h := hi₀ ![b, a] (fun k => by fin_cases k <;> assumption)
        (by simpa [R, toReal] using hswap)
      change (![b, a] : Fin 2 → ℤ) 1 +
        ((Finset.univ.filter fun j : Fin 2 => j ≠ 1 ∧ 0 < (![b, a] : Fin 2 → ℤ) j).card : ℤ) ≤ 2 - 1 at h
      have hcard : ((Finset.univ.filter fun j : Fin 2 => j ≠ 1 ∧ 0 < (![b, a] : Fin 2 → ℤ) j).card : ℤ)
          = if 0 < b then 1 else 0 := by
        split_ifs with hbpos
        · have hfilt : (Finset.univ.filter fun j : Fin 2 => j ≠ 1 ∧ 0 < (![b, a] : Fin 2 → ℤ) j) = {0} := by
            ext j; fin_cases j <;> simp [hbpos]
          rw [hfilt]; simp
        · have hfilt : (Finset.univ.filter fun j : Fin 2 => j ≠ 1 ∧ 0 < (![b, a] : Fin 2 → ℤ) j) = ∅ := by
            ext j; fin_cases j <;> simp [hbpos]
          rw [hfilt]; simp
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
      rw [hcard] at h
      omega

/-- Build a cone-ray permutation `π : Fin 4 ≃ Fin 4` sending `(0, 1, 2, 3)` to the unique slots of
    four pairwise distinct rays `r0, r1, r2, r3` incident to `σ`. -/
def conePermOfFour {F : SmoothFanD 4} (σ : F.ConeIdx) (r0 r1 r2 r3 : F.RayIdx)
    (h0 : ∃ j, F.coneRays σ j = r0) (h1 : ∃ j, F.coneRays σ j = r1)
    (h2 : ∃ j, F.coneRays σ j = r2) (h3 : ∃ j, F.coneRays σ j = r3)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) : Fin 4 ≃ Fin 4 :=
  let j0 := Classical.choose h0
  let j1 := Classical.choose h1
  let j2 := Classical.choose h2
  let j3 := Classical.choose h3
  have hj0 : F.coneRays σ j0 = r0 := Classical.choose_spec h0
  have hj1 : F.coneRays σ j1 = r1 := Classical.choose_spec h1
  have hj2 : F.coneRays σ j2 = r2 := Classical.choose_spec h2
  have hj3 : F.coneRays σ j3 = r3 := Classical.choose_spec h3
  equivOfFour j0 j1 j2 j3
    (fun e => h01 (hj0.symm.trans (e ▸ hj1)))
    (fun e => h02 (hj0.symm.trans (e ▸ hj2)))
    (fun e => h03 (hj0.symm.trans (e ▸ hj3)))
    (fun e => h12 (hj1.symm.trans (e ▸ hj2)))
    (fun e => h13 (hj1.symm.trans (e ▸ hj3)))
    (fun e => h23 (hj2.symm.trans (e ▸ hj3)))

lemma conePermOfFour_apply {F : SmoothFanD 4} (σ : F.ConeIdx) (r0 r1 r2 r3 : F.RayIdx)
    (h0 : ∃ j, F.coneRays σ j = r0) (h1 : ∃ j, F.coneRays σ j = r1)
    (h2 : ∃ j, F.coneRays σ j = r2) (h3 : ∃ j, F.coneRays σ j = r3)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) :
    let π := conePermOfFour σ r0 r1 r2 r3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23
    F.coneRays σ (π 0) = r0 ∧ F.coneRays σ (π 1) = r1 ∧
    F.coneRays σ (π 2) = r2 ∧ F.coneRays σ (π 3) = r3 :=
  ⟨Classical.choose_spec h0, Classical.choose_spec h1,
   Classical.choose_spec h2, Classical.choose_spec h3⟩

lemma comp_fin3_other_two (j : Fin 3) :
    j.succAbove 0 ≠ j ∧ j.succAbove 1 ≠ j ∧ j.succAbove 0 ≠ j.succAbove 1 :=
  ⟨Fin.succAbove_ne j 0, Fin.succAbove_ne j 1, fun h => by
    have := Fin.succAbove_right_injective h; contradiction⟩

lemma fin3_exhaust (j i : Fin 3) : i = j ∨ i = j.succAbove 0 ∨ i = j.succAbove 1 := by
  fin_cases j <;> fin_cases i <;> decide

lemma fin3_sum_split {M : Type*} [AddCommMonoid M] (j : Fin 3) (f : Fin 3 → M) :
    ∑ i : Fin 3, f i = f j + f (j.succAbove 0) + f (j.succAbove 1) := by
  rw [Fin.sum_univ_succAbove f j, Fin.sum_univ_two, add_assoc]

/-- Identify opposite ray, edge length, and next slope on a smooth 2-face from an affine formula. -/
lemma identify_twoface_opp_comp {F : SmoothFanD 4} (L : SmoothPolytopeD F) (τ : F.ConeIdx)
    {k k_other : Fin 4} (hne : k ≠ k_other) (r_far : F.RayIdx) (len slope : ℤ)
    (hlen_pos : 1 ≤ len)
    (hformula : ∀ p : Fin 4 → ℤ,
      (∀ l : Fin 4, l ≠ k → l ≠ k_other → D L (F.coneRays τ l) p = 0) →
      D L r_far p = len + slope * D L (F.coneRays τ k_other) p - D L (F.coneRays τ k) p)
    (hend : InP L (chartPt L τ (fun l => if l = k then len else 0))) :
    L.edgeLength τ k = len ∧ oppRay F τ k = r_far ∧
      -E F (oppRay F τ k) (F.edgeStep τ k_other) = slope := by
  have hlen_ge : len ≤ L.edgeLength τ k := by
    have hnn : 0 ≤ D L (oppRay F τ k) (chartPt L τ (fun l => if l = k then len else 0)) :=
      hend (oppRay F τ k)
    have heq : chartPt L τ (fun l => if l = k then len else 0) = L.vertex τ + len • F.edgeStep τ k := by
      simp [chartPt]
    rw [heq, D_add, E_smul, D_oppRay_eq_edgeLength, E_oppRay_edgeStep, mul_one] at hnn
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
  have hopp_eq : oppRay F τ k = r_far :=
    (eq_oppRay_of_tight_adj (by omega : 0 < D L r_far (L.vertex τ)) hfar_zero).symm
  have hslope_eq : -E F (oppRay F τ k) (F.edgeStep τ k_other) = slope := by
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

end Helpers

/-! ### 2. `TriFace4D`, `MarkedTri4D`, and Nonnegative Slopes (Section 4.1) -/

/-- A triangular 2-face of a smooth complete 4D fan `F` with containing facet rays `xRay, tRay`,
    three mass rays `yRay : Fin 3 → F.RayIdx`, integer slopes `b, c`
    (`∑ j, F.ray (yRay j) = b • F.ray xRay + c • F.ray tRay`), and three base vertex cones. -/
structure TriFace4D (F : SmoothFanD 4) where
  xRay : F.RayIdx
  tRay : F.RayIdx
  yRay : Fin 3 → F.RayIdx
  b : ℤ
  c : ℤ
  ray_sum : ∑ j : Fin 3, F.ray (yRay j) = b • F.ray xRay + c • F.ray tRay
  baseCone : Fin 3 → F.ConeIdx
  basePerm : Fin 3 → Equiv.Perm (Fin 4)
  baseCone_ray : ∀ j : Fin 3,
    F.coneRays (baseCone j) (basePerm j 0) = xRay ∧
    F.coneRays (baseCone j) (basePerm j 1) = tRay ∧
    F.coneRays (baseCone j) (basePerm j 2) = yRay (j.succAbove 0) ∧
    F.coneRays (baseCone j) (basePerm j 3) = yRay (j.succAbove 1)
  yRay_not_mem : ∀ j : Fin 3, ∀ l : Fin 4, F.coneRays (baseCone j) l ≠ yRay j

namespace TriFace4D

variable {F : SmoothFanD 4}

def xIdx (T : TriFace4D F) (j : Fin 3) : Fin 4 := T.basePerm j 0

def tIdx (T : TriFace4D F) (j : Fin 3) : Fin 4 := T.basePerm j 1

def yIdx (T : TriFace4D F) (j i : Fin 3) : Fin 4 :=
  if i = j.succAbove 0 then T.basePerm j 2 else T.basePerm j 3

@[simp] lemma coneRays_xIdx (T : TriFace4D F) (j : Fin 3) :
    F.coneRays (T.baseCone j) (T.xIdx j) = T.xRay := (T.baseCone_ray j).1

@[simp] lemma coneRays_tIdx (T : TriFace4D F) (j : Fin 3) :
    F.coneRays (T.baseCone j) (T.tIdx j) = T.tRay := (T.baseCone_ray j).2.1

lemma coneRays_yIdx (T : TriFace4D F) (j i : Fin 3) (hij : i ≠ j) :
    F.coneRays (T.baseCone j) (T.yIdx j i) = T.yRay i := by
  unfold yIdx
  rcases fin3_exhaust j i with rfl | rfl | rfl
  · exact (hij rfl).elim
  · simp [(T.baseCone_ray j).2.2.1]
  · have hne : j.succAbove 1 ≠ j.succAbove 0 := (comp_fin3_other_two j).2.2.symm
    simp [hne, (T.baseCone_ray j).2.2.2]

lemma xIdx_ne_tIdx (T : TriFace4D F) (j : Fin 3) : T.xIdx j ≠ T.tIdx j := by
  intro h; have := (T.basePerm j).injective h; contradiction

lemma yIdx_ne_xIdx (T : TriFace4D F) (j i : Fin 3) : T.yIdx j i ≠ T.xIdx j := by
  unfold yIdx xIdx; split_ifs <;> intro h <;> have := (T.basePerm j).injective h <;> contradiction

lemma yIdx_ne_tIdx (T : TriFace4D F) (j i : Fin 3) : T.yIdx j i ≠ T.tIdx j := by
  unfold yIdx tIdx; split_ifs <;> intro h <;> have := (T.basePerm j).injective h <;> contradiction

lemma yIdx_ne_yIdx (T : TriFace4D F) {j i₁ i₂ : Fin 3} (h1 : i₁ ≠ j) (h2 : i₂ ≠ j) (h12 : i₁ ≠ i₂) :
    T.yIdx j i₁ ≠ T.yIdx j i₂ := by
  unfold yIdx
  rcases fin3_exhaust j i₁ with rfl | rfl | rfl
  · exact (h1 rfl).elim
  · rcases fin3_exhaust j i₂ with rfl | h | rfl
    · exact (h2 rfl).elim
    · exact (h12 h.symm).elim
    · have hne : j.succAbove 1 ≠ j.succAbove 0 := (comp_fin3_other_two j).2.2.symm
      simp only [↓reduceIte, hne]
      intro h; have := (T.basePerm j).injective h; contradiction
  · rcases fin3_exhaust j i₂ with rfl | rfl | h
    · exact (h2 rfl).elim
    · have hne : j.succAbove 1 ≠ j.succAbove 0 := (comp_fin3_other_two j).2.2.symm
      simp only [↓reduceIte, hne]
      intro h; have := (T.basePerm j).injective h; contradiction
    · exact (h12 h.symm).elim

lemma xRay_ne_tRay (T : TriFace4D F) : T.xRay ≠ T.tRay := by
  intro h
  have := F.coneRays_injective (T.baseCone 0) ((T.coneRays_xIdx 0).trans (h.trans (T.coneRays_tIdx 0).symm))
  exact T.xIdx_ne_tIdx 0 this

lemma yRay_ne_xRay (T : TriFace4D F) (j : Fin 3) : T.yRay j ≠ T.xRay := by
  intro h
  exact T.yRay_not_mem j (T.xIdx j) (by rw [T.coneRays_xIdx j, h])

lemma yRay_ne_tRay (T : TriFace4D F) (j : Fin 3) : T.yRay j ≠ T.tRay := by
  intro h
  exact T.yRay_not_mem j (T.tIdx j) (by rw [T.coneRays_tIdx j, h])

lemma yRay_injective (T : TriFace4D F) : Function.Injective T.yRay := by
  intro i j hij
  by_contra hne
  exact T.yRay_not_mem j (T.yIdx j i) (by rw [T.coneRays_yIdx j i hne, hij])

/-- Triangle side length `a_L` on a polytope `L : SmoothPolytopeD F`. -/
def a (T : TriFace4D F) (L : SmoothPolytopeD F) : ℤ :=
  (∑ j : Fin 3, L.h (T.yRay j)) - T.b * L.h T.xRay - T.c * L.h T.tRay

lemma a_add (T : TriFace4D F) (P Q : SmoothPolytopeD F) :
    T.a (P.add Q) = T.a P + T.a Q := by
  simp only [a, SmoothPolytopeD.add, Finset.sum_add_distrib]; ring

/-- Mass identity in integer coordinates: `∑ j, y_j(p) = a_L + b * x(p) + c * t(p)`. -/
lemma mass_sum (T : TriFace4D F) (L : SmoothPolytopeD F) (p : Fin 4 → ℤ) :
    ∑ j : Fin 3, D L (T.yRay j) p = T.a L + T.b * D L T.xRay p + T.c * D L T.tRay p := by
  unfold D a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ j : Fin 3, intPairing (F.ray (T.yRay j)) p
      = T.b * intPairing (F.ray T.xRay) p + T.c * intPairing (F.ray T.tRay) p := by
    unfold intPairing
    rw [Finset.sum_comm]
    have hsum : ∀ k : Fin 4, ∑ j : Fin 3, F.ray (T.yRay j) k * p k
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

/-- Mass identity in real coordinates: `∑ j, y_j(x) = a_L + b * x + c * t`. -/
lemma mass_sum_real (T : TriFace4D F) (L : SmoothPolytopeD F) (x : Fin 4 → ℝ) :
    ∑ j : Fin 3, DR L (T.yRay j) x
      = (T.a L : ℝ) + (T.b : ℝ) * DR L T.xRay x + (T.c : ℝ) * DR L T.tRay x := by
  unfold DR a
  rw [Finset.sum_sub_distrib]
  have hpair : ∑ j : Fin 3, pairing (toReal (F.ray (T.yRay j))) x
      = (T.b : ℝ) * pairing (toReal (F.ray T.xRay)) x
        + (T.c : ℝ) * pairing (toReal (F.ray T.tRay)) x := by
    rw [← pairing_sum_left, ← toReal_sum, T.ray_sum, toReal_add, toReal_smul, toReal_smul,
      pairing_add_left, pairing_smul_left, pairing_smul_left]
  rw [hpair]
  push_cast
  ring

@[simp] lemma D_xRay_baseCone (T : TriFace4D F) (L : SmoothPolytopeD F) (j : Fin 3) :
    D L T.xRay (L.vertex (T.baseCone j)) = 0 := by
  rw [← T.coneRays_xIdx j, D_tight]

@[simp] lemma D_tRay_baseCone (T : TriFace4D F) (L : SmoothPolytopeD F) (j : Fin 3) :
    D L T.tRay (L.vertex (T.baseCone j)) = 0 := by
  rw [← T.coneRays_tIdx j, D_tight]

lemma D_yRay_baseCone_ne (T : TriFace4D F) (L : SmoothPolytopeD F) (j i : Fin 3) (hij : i ≠ j) :
    D L (T.yRay i) (L.vertex (T.baseCone j)) = 0 := by
  rw [← T.coneRays_yIdx j i hij, D_tight]

@[simp] lemma D_yRay_baseCone_self (T : TriFace4D F) (L : SmoothPolytopeD F) (j : Fin 3) :
    D L (T.yRay j) (L.vertex (T.baseCone j)) = T.a L := by
  have hsum := T.mass_sum L (L.vertex (T.baseCone j))
  rw [T.D_xRay_baseCone, T.D_tRay_baseCone, mul_zero, mul_zero, add_zero, add_zero,
    fin3_sum_split j, T.D_yRay_baseCone_ne L j _ (comp_fin3_other_two j).1,
    T.D_yRay_baseCone_ne L j _ (comp_fin3_other_two j).2.1] at hsum
  omega

lemma a_pos (T : TriFace4D F) (L : SmoothPolytopeD F) : 1 ≤ T.a L := by
  have hlt := L.vertex_strict (T.baseCone 0) (T.yRay 0) (T.yRay_not_mem 0)
  have h0 := T.D_yRay_baseCone_self L 0
  unfold D at h0; omega

/-- Swap the two containing facets `xRay ↔ tRay` and slopes `b ↔ c`. -/
def swapXT (T : TriFace4D F) : TriFace4D F where
  xRay := T.tRay
  tRay := T.xRay
  yRay := T.yRay
  b := T.c
  c := T.b
  ray_sum := by rw [T.ray_sum, add_comm]
  baseCone := T.baseCone
  basePerm j := (Equiv.swap (0 : Fin 4) 1).trans (T.basePerm j)
  baseCone_ray j := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Equiv.trans_apply] using (T.baseCone_ray j).2.1
    · simpa [Equiv.trans_apply] using (T.baseCone_ray j).1
    · have h2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
      simpa [Equiv.trans_apply, h2] using (T.baseCone_ray j).2.2.1
    · have h3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
      simpa [Equiv.trans_apply, h3] using (T.baseCone_ray j).2.2.2
  yRay_not_mem := T.yRay_not_mem

@[simp] lemma swapXT_a (T : TriFace4D F) (L : SmoothPolytopeD F) : T.swapXT.a L = T.a L := by
  unfold a swapXT; ring

/-- Integer lattice-point lifting for a triangular 2-face: any real point of `L` with integer
    `x`, `t`, and integer masses `Y : Fin 3 → ℤ` is a lattice point `InP L p`. -/
lemma exists_int_of_real_slice (T : TriFace4D F) (L : SmoothPolytopeD F)
    {x t : ℤ} {Y : Fin 3 → ℤ}
    (hreal : ∃ pt ∈ L.toSet, DR L T.xRay pt = (x : ℝ) ∧ DR L T.tRay pt = (t : ℝ) ∧
      ∀ j : Fin 3, DR L (T.yRay j) pt = (Y j : ℝ)) :
    ∃ p : Fin 4 → ℤ, InP L p ∧ D L T.xRay p = x ∧ D L T.tRay p = t ∧
      ∀ j : Fin 3, D L (T.yRay j) p = Y j := by
  obtain ⟨pt, hptL, hptx, hptt, hpty⟩ := hreal
  let coords : Fin 4 → ℤ := fun l =>
    match (T.basePerm 0).symm l with
    | 0 => x
    | 1 => t
    | 2 => Y ((0 : Fin 3).succAbove 0)
    | 3 => Y ((0 : Fin 3).succAbove 1)
  have hcoords : ∀ l : Fin 4, DR L (F.coneRays (T.baseCone 0) l) pt = (coords l : ℝ) := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm 0 k = l := ⟨(T.basePerm 0).symm l, Equiv.apply_symm_apply _ _⟩
    rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
    · rw [(T.baseCone_ray 0).1, hptx]; simp [coords]
    · rw [(T.baseCone_ray 0).2.1, hptt]; simp [coords]
    · rw [(T.baseCone_ray 0).2.2.1, hpty]; simp [coords]
    · rw [(T.baseCone_ray 0).2.2.2, hpty]; simp [coords]
  obtain ⟨heq, hinP⟩ := inP_of_mem_toSet_int_slacks hptL coords hcoords
  refine ⟨chartPt L (T.baseCone 0) coords, hinP, ?_, ?_, ?_⟩
  · have h : (D L T.xRay (chartPt L (T.baseCone 0) coords) : ℝ) = (x : ℝ) := by
      rw [← DR_toReal, heq, hptx]
    exact_mod_cast h
  · have h : (D L T.tRay (chartPt L (T.baseCone 0) coords) : ℝ) = (t : ℝ) := by
      rw [← DR_toReal, heq, hptt]
    exact_mod_cast h
  · intro j
    have h : (D L (T.yRay j) (chartPt L (T.baseCone 0) coords) : ℝ) = (Y j : ℝ) := by
      rw [← DR_toReal, heq, hpty j]
    exact_mod_cast h

/-- Uniqueness of a lattice point from its `(x, t, y_0, y_1, y_2)` slacks on `T`. -/
lemma eq_of_slacks_eq (T : TriFace4D F) (L : SmoothPolytopeD F) {p q : Fin 4 → ℤ}
    (hx : D L T.xRay p = D L T.xRay q) (ht : D L T.tRay p = D L T.tRay q)
    (hy : ∀ j : Fin 3, D L (T.yRay j) p = D L (T.yRay j) q) : p = q := by
  rw [← chartPt_coords L (T.baseCone 0) p, ← chartPt_coords L (T.baseCone 0) q]
  congr 1; ext l
  obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm 0 k = l := ⟨(T.basePerm 0).symm l, Equiv.apply_symm_apply _ _⟩
  fin_cases k
  · simpa [(T.baseCone_ray 0).1] using hx
  · simpa [(T.baseCone_ray 0).2.1] using ht
  · simpa [(T.baseCone_ray 0).2.2.1] using hy ((0 : Fin 3).succAbove 0)
  · simpa [(T.baseCone_ray 0).2.2.2] using hy ((0 : Fin 3).succAbove 1)

/-- Full-simplex interpolation at any `(x, t)` where all three pure points exist in `L.toSet`. -/
lemma full_layer_of_pure_pts (T : TriFace4D F) (L : SmoothPolytopeD F)
    {x t : ℝ} (htot : 0 < (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t)
    (hpure : ∀ j : Fin 3, ∃ pt ∈ L.toSet,
      DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
      ∀ i : Fin 3, i ≠ j → DR L (T.yRay i) pt = 0)
    (Y : Fin 3 → ℝ) (hY0 : ∀ j : Fin 3, 0 ≤ Y j)
    (hYsum : ∑ j : Fin 3, Y j = (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = x ∧ DR L T.tRay pt = t ∧
      ∀ j : Fin 3, DR L (T.yRay j) pt = Y j := by
  choose p hpL hpx hpt hpy using hpure
  set A : ℝ := (T.a L : ℝ) + (T.b : ℝ) * x + (T.c : ℝ) * t
  have hA_ne : A ≠ 0 := ne_of_gt htot
  have hpy_self : ∀ j : Fin 3, DR L (T.yRay j) (p j) = A := fun j => by
    have hm := T.mass_sum_real L (p j)
    rw [hpx j, hpt j, fin3_sum_split j, hpy j _ (comp_fin3_other_two j).1,
      hpy j _ (comp_fin3_other_two j).2.1] at hm
    dsimp only [A]; linarith
  let w : Fin 3 → ℝ := fun j => Y j / A
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w j :=
    fun j _ => div_nonneg (hY0 j) (le_of_lt htot)
  have hw1 : ∑ j : Fin 3, w j = 1 := by
    dsimp only [w]; rw [← Finset.sum_div, hYsum, div_self hA_ne]
  let pt := ∑ j : Fin 3, w j • p j
  refine ⟨pt, L.convex_toSet.sum_mem hw0 hw1 (fun j _ => hpL j), ?_, ?_, ?_⟩
  · dsimp only [pt]; rw [DR_sum_convex Finset.univ L T.xRay w hw1]
    simp only [hpx]; rw [← Finset.sum_mul, hw1, one_mul]
  · dsimp only [pt]; rw [DR_sum_convex Finset.univ L T.tRay w hw1]
    simp only [hpt]; rw [← Finset.sum_mul, hw1, one_mul]
  · intro i
    dsimp only [pt]; rw [DR_sum_convex Finset.univ L (T.yRay i) w hw1]
    have hterm : ∀ j : Fin 3, w j * DR L (T.yRay i) (p j) = if j = i then Y i else 0 := by
      intro j; by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, hpy_self j]; dsimp only [w]; exact div_mul_cancel₀ _ hA_ne
      · rw [ite_eq_right hji, hpy j i (Ne.symm hji), mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm j]; simp

/-- Full base triangle `(x, t) = (0, 0)` on `L`. -/
lemma full_layer_zero (T : TriFace4D F) (L : SmoothPolytopeD F)
    (Y : Fin 3 → ℤ) (hY0 : ∀ j, 0 ≤ Y j) (hYsum : ∑ j : Fin 3, Y j = T.a L) :
    ∃ p : Fin 4 → ℤ, InP L p ∧ D L T.xRay p = 0 ∧ D L T.tRay p = 0 ∧
      ∀ j : Fin 3, D L (T.yRay j) p = Y j := by
  refine T.exists_int_of_real_slice L ?_
  have ha_pos : (0 : ℝ) < (T.a L : ℝ) + (T.b : ℝ) * 0 + (T.c : ℝ) * 0 := by
    have : (1 : ℝ) ≤ (T.a L : ℝ) := by exact_mod_cast T.a_pos L
    linarith
  have hYsum_r : ∑ j : Fin 3, (Y j : ℝ) = (T.a L : ℝ) + (T.b : ℝ) * 0 + (T.c : ℝ) * 0 := by
    have h : ((∑ j : Fin 3, Y j : ℤ) : ℝ) = (T.a L : ℝ) := by exact_mod_cast hYsum
    simp only [Int.cast_sum] at h; linarith
  refine T.full_layer_of_pure_pts L ha_pos (fun j => ?_) (fun j => (Y j : ℝ))
    (fun j => by exact_mod_cast hY0 j) hYsum_r
  exact ⟨toReal (L.vertex (T.baseCone j)), L.vertex_mem _,
    by rw [DR_toReal, T.D_xRay_baseCone]; simp,
    by rw [DR_toReal, T.D_tRay_baseCone]; simp,
    fun i hij => by rw [DR_toReal, T.D_yRay_baseCone_ne L j i hij]; simp⟩

/-- Pure point `(x, t) = (1, 0)` on label `j` of `L`. -/
lemma pure_x1_mem (T : TriFace4D F) (L : SmoothPolytopeD F) (j : Fin 3) :
    ∃ pt ∈ L.toSet, DR L T.xRay pt = 1 ∧ DR L T.tRay pt = 0 ∧
      ∀ i : Fin 3, i ≠ j → DR L (T.yRay i) pt = 0 := by
  refine ⟨toReal (L.vertex (T.baseCone j) + F.edgeStep (T.baseCone j) (T.xIdx j)),
    L.first_step_mem (T.baseCone j) (T.xIdx j), ?_, ?_, ?_⟩
  · rw [DR_toReal, D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx j]
    change (0 - intPairing (F.ray (F.coneRays (T.baseCone j) (T.xIdx j)))
      (F.edgeStep (T.baseCone j) (T.xIdx j)) : ℤ) = (1 : ℝ)
    rw [F.intPairing_coneRay_edgeStep]; simp
  · rw [DR_toReal, D_add, T.D_tRay_baseCone, ← T.coneRays_tIdx j]
    change (0 - intPairing (F.ray (F.coneRays (T.baseCone j) (T.tIdx j)))
      (F.edgeStep (T.baseCone j) (T.xIdx j)) : ℤ) = (0 : ℝ)
    rw [F.intPairing_coneRay_edgeStep, ite_eq_right (T.xIdx_ne_tIdx j).symm]; simp
  · intro i hij
    rw [DR_toReal, D_add, T.D_yRay_baseCone_ne L j i hij, ← T.coneRays_yIdx j i hij]
    change (0 - intPairing (F.ray (F.coneRays (T.baseCone j) (T.yIdx j i)))
      (F.edgeStep (T.baseCone j) (T.xIdx j)) : ℤ) = (0 : ℝ)
    rw [F.intPairing_coneRay_edgeStep, ite_eq_right (T.yIdx_ne_xIdx j i)]; simp

/-- Full triangle `(x, t) = (1, 0)` on `L` (when `0 ≤ T.b`). -/
lemma full_layer_x1 (T : TriFace4D F) (L : SmoothPolytopeD F) (hb : 0 ≤ T.b)
    (Y : Fin 3 → ℤ) (hY0 : ∀ j, 0 ≤ Y j) (hYsum : ∑ j : Fin 3, Y j = T.a L + T.b) :
    ∃ p : Fin 4 → ℤ, InP L p ∧ D L T.xRay p = 1 ∧ D L T.tRay p = 0 ∧
      ∀ j : Fin 3, D L (T.yRay j) p = Y j := by
  refine T.exists_int_of_real_slice L ?_
  have htot : (0 : ℝ) < (T.a L : ℝ) + (T.b : ℝ) * 1 + (T.c : ℝ) * 0 := by
    have : (1 : ℤ) ≤ T.a L + T.b := by linarith [T.a_pos L]
    have : (1 : ℝ) ≤ (T.a L : ℝ) + (T.b : ℝ) := by exact_mod_cast this
    linarith
  have hYsum_r : ∑ j : Fin 3, (Y j : ℝ) = (T.a L : ℝ) + (T.b : ℝ) * 1 + (T.c : ℝ) * 0 := by
    have h : ((∑ j : Fin 3, Y j : ℤ) : ℝ) = ((T.a L + T.b : ℤ) : ℝ) := by exact_mod_cast hYsum
    simp only [Int.cast_sum, Int.cast_add] at h; linarith
  simpa using T.full_layer_of_pure_pts L htot (T.pure_x1_mem L) (fun j => (Y j : ℝ))
    (fun j => by exact_mod_cast hY0 j) hYsum_r

/-- Full triangle `(x, t) = (0, 1)` on `L` (when `0 ≤ T.c`). -/
lemma full_layer_t1 (T : TriFace4D F) (L : SmoothPolytopeD F) (hc : 0 ≤ T.c)
    (Y : Fin 3 → ℤ) (hY0 : ∀ j, 0 ≤ Y j) (hYsum : ∑ j : Fin 3, Y j = T.a L + T.c) :
    ∃ p : Fin 4 → ℤ, InP L p ∧ D L T.xRay p = 0 ∧ D L T.tRay p = 1 ∧
      ∀ j : Fin 3, D L (T.yRay j) p = Y j := by
  obtain ⟨p, hp, ht, hx, hy⟩ := T.swapXT.full_layer_x1 L hc Y hY0 (by rw [T.swapXT_a]; exact hYsum)
  exact ⟨p, hp, hx, ht, hy⟩

/-- Every triangle edge leaving `T.baseCone j` along `yIdx j i` (`i ≠ j`) has length `T.a L`,
    ends at `L.vertex (T.baseCone i)`, and has opposite ray `T.yRay j`. -/
lemma edge_to_other_base (T : TriFace4D F) (L : SmoothPolytopeD F) {j i : Fin 3} (hij : i ≠ j) :
    L.edgeLength (T.baseCone j) (T.yIdx j i) = T.a L ∧
    oppRay F (T.baseCone j) (T.yIdx j i) = T.yRay j ∧
    L.vertex (F.adj (T.baseCone j) (T.yIdx j i)) = L.vertex (T.baseCone i) := by
  have hvi : L.vertex (T.baseCone i) = L.vertex (T.baseCone j) + T.a L • F.edgeStep (T.baseCone j) (T.yIdx j i) := by
    have hc := chartPt_coords L (T.baseCone j) (L.vertex (T.baseCone i))
    have hfun : (fun l : Fin 4 => D L (F.coneRays (T.baseCone j) l) (L.vertex (T.baseCone i)))
        = (fun l : Fin 4 => if l = T.yIdx j i then T.a L else 0) := by
      ext l
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm j k = l := ⟨(T.basePerm j).symm l, Equiv.apply_symm_apply _ _⟩
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · have hne : T.basePerm j 0 ≠ T.yIdx j i := (T.yIdx_ne_xIdx j i).symm
        simp [(T.baseCone_ray j).1, hne]
      · have hne : T.basePerm j 1 ≠ T.yIdx j i := (T.yIdx_ne_tIdx j i).symm
        simp [(T.baseCone_ray j).2.1, hne]
      · rw [(T.baseCone_ray j).2.2.1]
        by_cases h0 : i = j.succAbove 0
        · subst h0; simp [yIdx]
        · have hne : T.basePerm j 2 ≠ T.yIdx j i := by
            unfold yIdx; simp [h0]
          simp [hne, T.D_yRay_baseCone_ne L i _ (Ne.symm h0)]
      · rw [(T.baseCone_ray j).2.2.2]
        by_cases h0 : i = j.succAbove 0
        · have hne : T.basePerm j 3 ≠ T.yIdx j i := by
            unfold yIdx; simp [h0]
          have h1 : j.succAbove 1 ≠ i := by rw [h0]; exact (comp_fin3_other_two j).2.2.symm
          simp [hne, T.D_yRay_baseCone_ne L i _ h1]
        · have h1 : i = j.succAbove 1 := by
            rcases fin3_exhaust j i with rfl | h | h
            · exact (hij rfl).elim
            · exact (h0 h).elim
            · exact h
          subst h1
          have hne' : j.succAbove 1 ≠ j.succAbove 0 := (comp_fin3_other_two j).2.2.symm
          simp [yIdx, hne']
    rw [hfun] at hc
    simpa [chartPt] using hc.symm
  have hlen_ge : T.a L ≤ L.edgeLength (T.baseCone j) (T.yIdx j i) := by
    have hnn := InP.vert L (T.baseCone i) (oppRay F (T.baseCone j) (T.yIdx j i))
    rw [hvi, D_add, E_smul, D_oppRay_eq_edgeLength, E_oppRay_edgeStep, mul_one] at hnn
    omega
  have hE_yj : E F (T.yRay j) (F.edgeStep (T.baseCone j) (T.yIdx j i)) = 1 := by
    have h0 := T.D_yRay_baseCone_ne L i j hij.symm
    rw [hvi, D_add, E_smul, T.D_yRay_baseCone_self] at h0
    have ha := T.a_pos L
    nlinarith
  have hadj_yj : D L (T.yRay j) (L.vertex (F.adj (T.baseCone j) (T.yIdx j i)))
      = T.a L - L.edgeLength (T.baseCone j) (T.yIdx j i) := by
    rw [L.vertex_adj_eq, D_add, E_smul, T.D_yRay_baseCone_self, hE_yj, mul_one]
  have hnn_adj := InP.vert L (F.adj (T.baseCone j) (T.yIdx j i)) (T.yRay j)
  have hlen_eq : L.edgeLength (T.baseCone j) (T.yIdx j i) = T.a L := by omega
  have hopp : oppRay F (T.baseCone j) (T.yIdx j i) = T.yRay j :=
    (eq_oppRay_of_tight_adj (by rw [T.D_yRay_baseCone_self]; linarith [T.a_pos L])
      (by omega : D L (T.yRay j) (L.vertex (F.adj (T.baseCone j) (T.yIdx j i))) = 0)).symm
  have hv_eq : L.vertex (F.adj (T.baseCone j) (T.yIdx j i)) = L.vertex (T.baseCone i) := by
    rw [L.vertex_adj_eq, hlen_eq, hvi]
  exact ⟨hlen_eq, hopp, hv_eq⟩

end TriFace4D

/-- A marked triangular 2-face outside marked tetrahedra for `(P, Q)`:
    `T.a P = 1 ∨ T.a Q = 1`, and no base vertex `T.baseCone j` lies on any marked tetrahedron. -/
structure MarkedTri4D {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) extends TriFace4D F where
  marked : toTriFace4D.a P = 1 ∨ toTriFace4D.a Q = 1
  outside_tet : ∀ (S : SimplexFacet F), (S.a P = 1 ∨ S.a Q = 1) →
    ∀ (j : Fin 3) (l : Fin 4), F.coneRays (toTriFace4D.baseCone j) l ≠ S.xRay

namespace MarkedTri4D

variable {F : SmoothFanD 4}

def swapXT {P Q : SmoothPolytopeD F} (T : MarkedTri4D P Q) : MarkedTri4D P Q where
  toTriFace4D := T.toTriFace4D.swapXT
  marked := by simpa using T.marked
  outside_tet := T.outside_tet

def flip {P Q : SmoothPolytopeD F} (T : MarkedTri4D P Q) : MarkedTri4D Q P where
  toTriFace4D := T.toTriFace4D
  marked := T.marked.symm
  outside_tet S hS := T.outside_tet S hS.symm

end MarkedTri4D

/-- Helper: if `T.b < 0` on a side `L` with `T.a L = 1`, then `{T.tRay = 0}` is a unit
    tetrahedron `S : SimplexFacet F` with `S.xRay = T.tRay` and `S.a L = 1`. -/
private lemma marked_tri_b_nonneg {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    (T : MarkedTri4D P Q) : 0 ≤ T.b := by
  by_contra hneg
  have hb_le : T.b ≤ -1 := by omega
  have hside : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → T.toTriFace4D.a L = 1 → False := by
    intro L hL haL
    set apex := F.adj (T.baseCone 0) (T.xIdx 0)
    have hapex_t : D L T.tRay (L.vertex apex) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.tIdx 0) (T.xIdx_ne_tIdx 0).symm
      rw [T.coneRays_tIdx 0] at hm
      rw [← hm, D_tight]
    have hapex_y1 : D L (T.yRay 1) (L.vertex apex) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 1) (T.yIdx_ne_xIdx 0 1)
      rw [T.coneRays_yIdx 0 1 (by decide)] at hm
      rw [← hm, D_tight]
    have hapex_y2 : D L (T.yRay 2) (L.vertex apex) = 0 := by
      obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 2) (T.yIdx_ne_xIdx 0 2)
      rw [T.coneRays_yIdx 0 2 (by decide)] at hm
      rw [← hm, D_tight]
    have hapex_x : D L T.xRay (L.vertex apex) = L.edgeLength (T.baseCone 0) (T.xIdx 0) := by
      rw [L.vertex_adj_eq, D_add, T.D_xRay_baseCone, E_smul, ← T.coneRays_xIdx 0]
      have h1 := F.intPairing_coneRay_edgeStep (T.baseCone 0) (T.xIdx 0) (T.xIdx 0)
      simp only [ite_true] at h1
      change 0 - L.edgeLength (T.baseCone 0) (T.xIdx 0) *
        intPairing (F.ray (F.coneRays (T.baseCone 0) (T.xIdx 0))) (F.edgeStep (T.baseCone 0) (T.xIdx 0)) = _
      rw [h1]; ring
    have hmass := T.toTriFace4D.mass_sum L (L.vertex apex)
    rw [Fin.sum_univ_three, hapex_y1, hapex_y2, hapex_t, hapex_x, haL] at hmass
    have hlen_pos : 1 ≤ L.edgeLength (T.baseCone 0) (T.xIdx 0) := L.edgeLength_pos _ _
    have hy0_nn : 0 ≤ D L (T.yRay 0) (L.vertex apex) := InP.vert L apex (T.yRay 0)
    have hb_eq : T.b = -1 := by nlinarith
    have hlen_eq : L.edgeLength (T.baseCone 0) (T.xIdx 0) = 1 := by nlinarith
    have hapex_y0 : D L (T.yRay 0) (L.vertex apex) = 0 := by nlinarith
    have hray_sum4 : ∑ i : Fin 4, F.ray (![T.yRay 0, T.yRay 1, T.yRay 2, T.xRay] i) = T.c • F.ray T.tRay := by
      rw [Fin.sum_univ_four]
      have hs := T.ray_sum
      rw [Fin.sum_univ_three, hb_eq] at hs
      ext k
      have hk := congrFun hs k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hk ⊢
      linarith
    have hy01 : T.yRay 0 ≠ T.yRay 1 := fun h => by have := T.yRay_injective h; contradiction
    have hy02 : T.yRay 0 ≠ T.yRay 2 := fun h => by have := T.yRay_injective h; contradiction
    have hy12 : T.yRay 1 ≠ T.yRay 2 := fun h => by have := T.yRay_injective h; contradiction
    let p0 : Fin 4 ≃ Fin 4 := conePermOfFour (T.baseCone 0) T.tRay (T.yRay 1) (T.yRay 2) T.xRay
      ⟨T.tIdx 0, T.coneRays_tIdx 0⟩
      ⟨T.yIdx 0 1, T.coneRays_yIdx 0 1 (by decide)⟩
      ⟨T.yIdx 0 2, T.coneRays_yIdx 0 2 (by decide)⟩
      ⟨T.xIdx 0, T.coneRays_xIdx 0⟩
      (T.yRay_ne_tRay 1).symm (T.yRay_ne_tRay 2).symm T.xRay_ne_tRay.symm
      hy12 (T.yRay_ne_xRay 1) (T.yRay_ne_xRay 2)
    let p1 : Fin 4 ≃ Fin 4 := conePermOfFour (T.baseCone 1) (T.yRay 0) T.tRay (T.yRay 2) T.xRay
      ⟨T.yIdx 1 0, T.coneRays_yIdx 1 0 (by decide)⟩
      ⟨T.tIdx 1, T.coneRays_tIdx 1⟩
      ⟨T.yIdx 1 2, T.coneRays_yIdx 1 2 (by decide)⟩
      ⟨T.xIdx 1, T.coneRays_xIdx 1⟩
      (T.yRay_ne_tRay 0) hy02 (T.yRay_ne_xRay 0)
      (T.yRay_ne_tRay 2).symm T.xRay_ne_tRay.symm (T.yRay_ne_xRay 2)
    let p2 : Fin 4 ≃ Fin 4 := conePermOfFour (T.baseCone 2) (T.yRay 0) (T.yRay 1) T.tRay T.xRay
      ⟨T.yIdx 2 0, T.coneRays_yIdx 2 0 (by decide)⟩
      ⟨T.yIdx 2 1, T.coneRays_yIdx 2 1 (by decide)⟩
      ⟨T.tIdx 2, T.coneRays_tIdx 2⟩
      ⟨T.xIdx 2, T.coneRays_xIdx 2⟩
      hy01 (T.yRay_ne_tRay 0) (T.yRay_ne_xRay 0)
      (T.yRay_ne_tRay 1) (T.yRay_ne_xRay 1) T.xRay_ne_tRay.symm
    let p3 : Fin 4 ≃ Fin 4 := conePermOfFour apex (T.yRay 0) (T.yRay 1) (T.yRay 2) T.tRay
      (exists_coneRay_of_D_eq_zero hapex_y0)
      (exists_coneRay_of_D_eq_zero hapex_y1)
      (exists_coneRay_of_D_eq_zero hapex_y2)
      (exists_coneRay_of_D_eq_zero hapex_t)
      hy01 hy02 (T.yRay_ne_tRay 0) hy12 (T.yRay_ne_tRay 1) (T.yRay_ne_tRay 2)
    let S : SimplexFacet F :=
      { xRay := T.tRay
        yRay := ![T.yRay 0, T.yRay 1, T.yRay 2, T.xRay]
        b := T.c
        ray_sum := hray_sum4
        baseCone := ![T.baseCone 0, T.baseCone 1, T.baseCone 2, apex]
        basePerm := ![p0, p1, p2, p3]
        baseCone_ray := fun j i => by
          have hp0 := conePermOfFour_apply (T.baseCone 0) T.tRay (T.yRay 1) (T.yRay 2) T.xRay
            ⟨T.tIdx 0, T.coneRays_tIdx 0⟩ ⟨T.yIdx 0 1, T.coneRays_yIdx 0 1 (by decide)⟩
            ⟨T.yIdx 0 2, T.coneRays_yIdx 0 2 (by decide)⟩ ⟨T.xIdx 0, T.coneRays_xIdx 0⟩
            (T.yRay_ne_tRay 1).symm (T.yRay_ne_tRay 2).symm T.xRay_ne_tRay.symm
            hy12 (T.yRay_ne_xRay 1) (T.yRay_ne_xRay 2)
          have hp1 := conePermOfFour_apply (T.baseCone 1) (T.yRay 0) T.tRay (T.yRay 2) T.xRay
            ⟨T.yIdx 1 0, T.coneRays_yIdx 1 0 (by decide)⟩ ⟨T.tIdx 1, T.coneRays_tIdx 1⟩
            ⟨T.yIdx 1 2, T.coneRays_yIdx 1 2 (by decide)⟩ ⟨T.xIdx 1, T.coneRays_xIdx 1⟩
            (T.yRay_ne_tRay 0) hy02 (T.yRay_ne_xRay 0)
            (T.yRay_ne_tRay 2).symm T.xRay_ne_tRay.symm (T.yRay_ne_xRay 2)
          have hp2 := conePermOfFour_apply (T.baseCone 2) (T.yRay 0) (T.yRay 1) T.tRay T.xRay
            ⟨T.yIdx 2 0, T.coneRays_yIdx 2 0 (by decide)⟩ ⟨T.yIdx 2 1, T.coneRays_yIdx 2 1 (by decide)⟩
            ⟨T.tIdx 2, T.coneRays_tIdx 2⟩ ⟨T.xIdx 2, T.coneRays_xIdx 2⟩
            hy01 (T.yRay_ne_tRay 0) (T.yRay_ne_xRay 0)
            (T.yRay_ne_tRay 1) (T.yRay_ne_xRay 1) T.xRay_ne_tRay.symm
          have hp3 := conePermOfFour_apply apex (T.yRay 0) (T.yRay 1) (T.yRay 2) T.tRay
            (exists_coneRay_of_D_eq_zero hapex_y0) (exists_coneRay_of_D_eq_zero hapex_y1)
            (exists_coneRay_of_D_eq_zero hapex_y2) (exists_coneRay_of_D_eq_zero hapex_t)
            hy01 hy02 (T.yRay_ne_tRay 0) hy12 (T.yRay_ne_tRay 1) (T.yRay_ne_tRay 2)
          fin_cases j <;> fin_cases i <;>
            simp [p0, p1, p2, p3, hp0, hp1, hp2, hp3]
        yRay_not_mem := fun j l => by
          fin_cases j
          · exact T.yRay_not_mem 0 l
          · exact T.yRay_not_mem 1 l
          · exact T.yRay_not_mem 2 l
          · simpa [apex, T.coneRays_xIdx 0] using F.adj_not_mem (T.baseCone 0) (T.xIdx 0) l }
    have hSa : S.a L = 1 := by
      change (∑ i : Fin 4, L.h (![T.yRay 0, T.yRay 1, T.yRay 2, T.xRay] i)) - T.c * L.h T.tRay = 1
      rw [Fin.sum_univ_four]
      unfold TriFace4D.a at haL
      rw [Fin.sum_univ_three, hb_eq] at haL
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have hSmark : S.a P = 1 ∨ S.a Q = 1 := by rcases hL with rfl | rfl; exact Or.inl hSa; exact Or.inr hSa
    exact T.outside_tet S hSmark 0 (T.tIdx 0) (T.coneRays_tIdx 0)
  rcases T.marked with hP | hQ
  · exact hside P (Or.inl rfl) hP
  · exact hside Q (Or.inr rfl) hQ

/-- **Section 4.1 (Nonnegative slopes at a marked triangle outside marked tetrahedra):**
    Both slopes `b, c` satisfy `0 ≤ b` and `0 ≤ c`. -/
theorem marked_tri_slopes_nonneg {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    (T : MarkedTri4D P Q) : 0 ≤ T.b ∧ 0 ≤ T.c :=
  ⟨marked_tri_b_nonneg T, marked_tri_b_nonneg T.swapXT⟩

/-- **Section 4.1 (At least one positive slope):**
    Either `Split P Q z` (via `two_planes_split_4d` when `b = c = 0`) or `0 ≤ b`, `0 ≤ c`, `1 ≤ b + c`. -/
theorem marked_tri_slopes_pos_or_split {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (T : MarkedTri4D P Q) :
    Split P Q z ∨ (0 ≤ T.b ∧ 0 ≤ T.c ∧ 1 ≤ T.b + T.c) := by
  obtain ⟨hb, hc⟩ := marked_tri_slopes_nonneg T
  by_cases hpos : 1 ≤ T.b + T.c
  · exact Or.inr ⟨hb, hc, hpos⟩
  · left
    have hb0 : T.b = 0 := by omega
    have hc0 : T.c = 0 := by omega
    have hside : ∀ L : SmoothPolytopeD F, T.toTriFace4D.a L = 1 → Split P Q z := fun L haL => by
      refine two_planes_split_4d P Q L (T.yRay 0) (twoPlanes4D_of_thin (T.yRay 0) ?_) z hz
      rintro ⟨σ, hσ⟩
      have hsum := T.toTriFace4D.mass_sum L (L.vertex σ)
      rw [haL, hb0, hc0, Fin.sum_univ_three] at hsum
      have h1 := InP.vert L σ (T.yRay 1)
      have h2 := InP.vert L σ (T.yRay 2)
      omega
    rcases T.marked with hP | hQ
    · exact hside P hP
    · exact hside Q hQ

/-! ### 3. Lemma `incline` (Zero Slope & First Strip, Section 4.1) -/

/-- **Lemma `incline` (Common far facet of `{t = 0}` when `b = 0`):**
    At a marked triangle `T` with `b = 0` and `0 ≤ c`, all three pure `x`-axes leaving `T` end on
    the exact same global far facet `W = oppRay F (T.baseCone 0) (T.xIdx 0)`, giving the affine
    description `D L W q = B_L + p * t + ∑ d_j y_j - x` on every polytope `L` on `F`. -/
theorem marked_tri_incline_far_facet {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    (T : MarkedTri4D P Q) (hb0 : T.b = 0) :
    let W := oppRay F (T.baseCone 0) (T.xIdx 0)
    (∀ j : Fin 3, oppRay F (T.baseCone j) (T.xIdx j) = W) ∧
    ∃ (p : ℤ) (d : Fin 3 → ℤ), d 0 = 0 ∧
      ∀ (L : SmoothPolytopeD F) (q : Fin 4 → ℤ),
        D L W q = L.edgeLength (T.baseCone 0) (T.xIdx 0) + p * D L T.tRay q
          + ∑ j : Fin 3, d j * D L (T.yRay j) q - D L T.xRay q := by
  intro W
  -- Pick witnessing side `L₀` with `T.a L₀ = 1`.
  obtain ⟨L₀, ha₀⟩ : ∃ L₀ : SmoothPolytopeD F, T.toTriFace4D.a L₀ = 1 := by
    rcases T.marked with hP | hQ
    · exact ⟨P, hP⟩
    · exact ⟨Q, hQ⟩
  -- Every cone containing `T.tRay` is pure on `{yRay 0, yRay 1, yRay 2}`.
  have hpure_t : ∀ σ : F.ConeIdx, (∃ l : Fin 4, F.coneRays σ l = T.tRay) →
      ∃ lab : Fin 3, ∀ i : Fin 3, i ≠ lab → D L₀ (T.yRay i) (L₀.vertex σ) = 0 := by
    rintro σ ⟨l, hl⟩
    have ht0 : D L₀ T.tRay (L₀.vertex σ) = 0 := by rw [← hl, D_tight]
    have hsum := T.toTriFace4D.mass_sum L₀ (L₀.vertex σ)
    rw [ha₀, hb0, ht0, zero_mul, mul_zero, add_zero, add_zero, Fin.sum_univ_three] at hsum
    have h0 := InP.vert L₀ σ (T.yRay 0)
    have h1 := InP.vert L₀ σ (T.yRay 1)
    have h2 := InP.vert L₀ σ (T.yRay 2)
    by_cases h0p : D L₀ (T.yRay 0) (L₀.vertex σ) = 1
    · exact ⟨0, fun i hi => by fin_cases i <;> simp_all <;> omega⟩
    · by_cases h1p : D L₀ (T.yRay 1) (L₀.vertex σ) = 1
      · exact ⟨1, fun i hi => by fin_cases i <;> simp_all <;> omega⟩
      · exact ⟨2, fun i hi => by fin_cases i <;> simp_all <;> omega⟩
  have hopp_all : ∀ j : Fin 3, oppRay F (T.baseCone j) (T.xIdx j) = W := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · set hi0 := F.adj (T.baseCone 0) (T.xIdx 0)
      obtain ⟨mj, hmj⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 j) (T.yIdx_ne_xIdx 0 j)
      rw [T.coneRays_yIdx 0 j hj0] at hmj
      set τ := F.adj hi0 mj
      -- `τ` contains `T.tRay`, `W`, and the third mass ray `T.yRay k` (`k ∉ {0, j}`), and NOT `T.yRay j`.
      obtain ⟨mt0, hmt0⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.tIdx 0) (T.xIdx_ne_tIdx 0).symm
      rw [T.coneRays_tIdx 0] at hmt0
      have hmt0_ne : mt0 ≠ mj := fun e => T.yRay_ne_tRay j (hmj.symm.trans (e ▸ hmt0))
      obtain ⟨mtτ, hmtτ⟩ := F.adj_shares hi0 mj mt0 hmt0_ne
      have hτ_t : F.coneRays τ mtτ = T.tRay := hmtτ.trans hmt0
      have hopp_ne_mj : oppIdx F (T.baseCone 0) (T.xIdx 0) ≠ mj := by
        intro e
        have h1 : W = T.yRay j := by unfold W oppRay; rw [e]; exact hmj
        exact oppRay_ne_coneRays F (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 j)
          (by rw [T.coneRays_yIdx 0 j hj0, ← h1])
      obtain ⟨mWτ, hmWτ⟩ := F.adj_shares hi0 mj (oppIdx F (T.baseCone 0) (T.xIdx 0)) hopp_ne_mj
      have hτ_W : F.coneRays τ mWτ = W := hmWτ
      have hτ_not_yj : ∀ l : Fin 4, F.coneRays τ l ≠ T.yRay j := fun l => by
        rw [← hmj]; exact F.adj_not_mem hi0 mj l
      -- By `hpure_t`, `τ` has pure label `j`, so `D L₀ (T.yRay i) (L₀.vertex τ) = 0` for all `i ≠ j`.
      obtain ⟨lab, hlab⟩ := hpure_t τ ⟨mtτ, hτ_t⟩
      have hlab_eq : lab = j := by
        by_contra hne
        obtain ⟨l, hl⟩ := exists_coneRay_of_D_eq_zero (hlab j (Ne.symm hne))
        exact hτ_not_yj l hl
      subst lab
      -- `W` is NOT a ray of `T.baseCone j` (otherwise `W ∈ {xRay, tRay, yRay i (i ≠ j)}`, impossible).
      have hW_not_base : ∀ l : Fin 4, F.coneRays (T.baseCone j) l ≠ W := by
        intro l hl
        obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm j k = l := ⟨(T.basePerm j).symm l, Equiv.apply_symm_apply _ _⟩
        rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
        · rw [(T.baseCone_ray j).1] at hl
          exact oppRay_ne_coneRays F (T.baseCone 0) (T.xIdx 0) (T.xIdx 0) (by rw [T.coneRays_xIdx 0, hl])
        · rw [(T.baseCone_ray j).2.1] at hl
          exact oppRay_ne_coneRays F (T.baseCone 0) (T.xIdx 0) (T.tIdx 0) (by rw [T.coneRays_tIdx 0, hl])
        · rw [(T.baseCone_ray j).2.2.1] at hl
          have h0 : j.succAbove 0 ≠ j := (comp_fin3_other_two j).1
          -- `j.succAbove 0` is either `0` or the third label `≠ 0, j`.
          by_cases hzero : j.succAbove 0 = 0
          · -- `W = T.yRay 0`? Wait: `W` is tight at `τ`, AND `T.yRay 0` is tight at `τ`!
            -- Wait: if `W = T.yRay 0`, then at `baseCone 0`, `D L₀ (T.yRay 0) = 1`, so `hi0` has `yRay 0 = 0`,
            -- wait: `W = T.yRay 0` IS POSSIBLE if `hi0` hits `yRay 0 = 0`?!
            -- NO! `b = 0` means `yRay 0 + yRay 1 + yRay 2 = 1` on `{t = 0}`!
            -- At `hi0`, `t = 0, yRay 1 = 0, yRay 2 = 0`, so `yRay 0 = 1 > 0`, whereas `W = 0` at `hi0`!!
            have hhi0_t : D L₀ T.tRay (L₀.vertex hi0) = 0 := by rw [← hmt0, D_tight]
            have hhi0_y1 : D L₀ (T.yRay 1) (L₀.vertex hi0) = 0 := by
              obtain ⟨m1, hm1⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 1) (T.yIdx_ne_xIdx 0 1)
              rw [T.coneRays_yIdx 0 1 (by decide)] at hm1; rw [← hm1, D_tight]
            have hhi0_y2 : D L₀ (T.yRay 2) (L₀.vertex hi0) = 0 := by
              obtain ⟨m2, hm2⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 2) (T.yIdx_ne_xIdx 0 2)
              rw [T.coneRays_yIdx 0 2 (by decide)] at hm2; rw [← hm2, D_tight]
            have hsum := T.toTriFace4D.mass_sum L₀ (L₀.vertex hi0)
            rw [ha₀, hb0, hhi0_t, Fin.sum_univ_three, hhi0_y1, hhi0_y2] at hsum
            have hW0 : D L₀ W (L₀.vertex hi0) = 0 := D_tight L₀ hi0 (oppIdx F (T.baseCone 0) (T.xIdx 0))
            rw [hzero] at hl; rw [← hl] at hW0; omega
          · exact oppRay_ne_coneRays F (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 (j.succAbove 0))
              (by rw [T.coneRays_yIdx 0 _ hzero, hl])
        · rw [(T.baseCone_ray j).2.2.2] at hl
          by_cases hzero : j.succAbove 1 = 0
          · have hhi0_t : D L₀ T.tRay (L₀.vertex hi0) = 0 := by rw [← hmt0, D_tight]
            have hhi0_y1 : D L₀ (T.yRay 1) (L₀.vertex hi0) = 0 := by
              obtain ⟨m1, hm1⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 1) (T.yIdx_ne_xIdx 0 1)
              rw [T.coneRays_yIdx 0 1 (by decide)] at hm1; rw [← hm1, D_tight]
            have hhi0_y2 : D L₀ (T.yRay 2) (L₀.vertex hi0) = 0 := by
              obtain ⟨m2, hm2⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 2) (T.yIdx_ne_xIdx 0 2)
              rw [T.coneRays_yIdx 0 2 (by decide)] at hm2; rw [← hm2, D_tight]
            have hsum := T.toTriFace4D.mass_sum L₀ (L₀.vertex hi0)
            rw [ha₀, hb0, hhi0_t, Fin.sum_univ_three, hhi0_y1, hhi0_y2] at hsum
            have hW0 : D L₀ W (L₀.vertex hi0) = 0 := D_tight L₀ hi0 (oppIdx F (T.baseCone 0) (T.xIdx 0))
            rw [hzero] at hl; rw [← hl] at hW0; omega
          · exact oppRay_ne_coneRays F (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 (j.succAbove 1))
              (by rw [T.coneRays_yIdx 0 _ hzero, hl])
      have hW_pos_base : 0 < D L₀ W (L₀.vertex (T.baseCone j)) := by
        have hlt := L₀.vertex_strict (T.baseCone j) W hW_not_base
        unfold D; omega
      -- Express `L₀.vertex τ` in the chart at `T.baseCone j`: it lies strictly along the `xIdx j` edge.
      have hτ_eq : L₀.vertex τ = L₀.vertex (T.baseCone j) +
          D L₀ T.xRay (L₀.vertex τ) • F.edgeStep (T.baseCone j) (T.xIdx j) := by
        have hc := chartPt_coords L₀ (T.baseCone j) (L₀.vertex τ)
        have hfun : (fun l : Fin 4 => D L₀ (F.coneRays (T.baseCone j) l) (L₀.vertex τ))
            = (fun l : Fin 4 => if l = T.xIdx j then D L₀ T.xRay (L₀.vertex τ) else 0) := by
          ext l
          obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm j k = l := ⟨(T.basePerm j).symm l, Equiv.apply_symm_apply _ _⟩
          rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
          · simp [TriFace4D.xIdx, (T.baseCone_ray j).1]
          · have hne : T.basePerm j 1 ≠ T.xIdx j := (T.xIdx_ne_tIdx j).symm
            rw [(T.baseCone_ray j).2.1, ite_eq_right hne, ← hτ_t, D_tight]
          · have hne : T.basePerm j 2 ≠ T.xIdx j := by
              intro h; exact (by decide : (2 : Fin 4) ≠ 0) ((T.basePerm j).injective h)
            rw [(T.baseCone_ray j).2.2.1, ite_eq_right hne]
            exact hlab _ (comp_fin3_other_two j).1
          · have hne : T.basePerm j 3 ≠ T.xIdx j := by
              intro h; exact (by decide : (3 : Fin 4) ≠ 0) ((T.basePerm j).injective h)
            rw [(T.baseCone_ray j).2.2.2, ite_eq_right hne]
            exact hlab _ (comp_fin3_other_two j).2.1
        rw [hfun] at hc
        simpa [chartPt] using hc.symm
      set kx := D L₀ T.xRay (L₀.vertex τ)
      have hkx_pos : 1 ≤ kx := by
        have hτ_W0 : D L₀ W (L₀.vertex τ) = 0 := by rw [← hτ_W, D_tight]
        by_contra h0
        have hkx0 : kx = 0 := by have := InP.vert L₀ τ T.xRay; omega
        rw [hkx0, zero_smul, add_zero] at hτ_eq
        rw [hτ_eq] at hτ_W0
        omega
      have hkx_le : kx ≤ L₀.edgeLength (T.baseCone j) (T.xIdx j) := by
        have hnn := InP.vert L₀ τ (oppRay F (T.baseCone j) (T.xIdx j))
        rw [hτ_eq, D_add, E_smul, D_oppRay_eq_edgeLength, E_oppRay_edgeStep, mul_one] at hnn
        omega
      have hEW_eq : D L₀ W (L₀.vertex (T.baseCone j)) = kx * E F W (F.edgeStep (T.baseCone j) (T.xIdx j)) := by
        have hτ_W0 : D L₀ W (L₀.vertex τ) = 0 := by rw [← hτ_W, D_tight]
        rw [hτ_eq, D_add, E_smul] at hτ_W0
        omega
      have hEW_pos : 1 ≤ E F W (F.edgeStep (T.baseCone j) (T.xIdx j)) := by nlinarith
      have hhi_W : D L₀ W (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j)))
          = D L₀ W (L₀.vertex (T.baseCone j)) -
            L₀.edgeLength (T.baseCone j) (T.xIdx j) * E F W (F.edgeStep (T.baseCone j) (T.xIdx j)) := by
        rw [L₀.vertex_adj_eq, D_add, E_smul]
      have hhi_W_nn : 0 ≤ D L₀ W (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j))) := InP.vert L₀ _ W
      have hhi_W0 : D L₀ W (L₀.vertex (F.adj (T.baseCone j) (T.xIdx j))) = 0 := by nlinarith
      exact (eq_oppRay_of_tight_adj hW_pos_base hhi_W0).symm
  -- Expand `D L W q` at `T.baseCone 0`.
  let p_sl : ℤ := -E F W (F.edgeStep (T.baseCone 0) (T.tIdx 0))
  let d_vec : Fin 3 → ℤ := ![0, -E F W (F.edgeStep (T.baseCone 0) (T.yIdx 0 1)),
    -E F W (F.edgeStep (T.baseCone 0) (T.yIdx 0 2))]
  refine ⟨hopp_all, p_sl, d_vec, rfl, fun L q => ?_⟩
  rw [D_oppRay_eq L (T.baseCone 0) (T.xIdx 0) q, T.coneRays_xIdx 0]
  have hsum : ∑ l ∈ Finset.univ.erase (T.xIdx 0),
        (-E F W (F.edgeStep (T.baseCone 0) l)) * D L (F.coneRays (T.baseCone 0) l) q
      = p_sl * D L T.tRay q + ∑ j : Fin 3, d_vec j * D L (T.yRay j) q := by
    have herase : Finset.univ.erase (T.xIdx 0) = {T.tIdx 0, T.yIdx 0 1, T.yIdx 0 2} := by
      ext l
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm 0 k = l := ⟨(T.basePerm 0).symm l, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx]
      · simp [TriFace4D.xIdx, TriFace4D.tIdx]
      · have h2 : T.basePerm 0 2 = T.yIdx 0 1 := by simp [TriFace4D.yIdx]
        rw [h2]; simp [T.yIdx_ne_xIdx 0 1]
      · have h3 : T.basePerm 0 3 = T.yIdx 0 2 := by
          unfold TriFace4D.yIdx
          simp
        rw [h3]; simp [T.yIdx_ne_xIdx 0 2]
    rw [herase, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · rw [T.coneRays_tIdx 0, T.coneRays_yIdx 0 1 (by decide), T.coneRays_yIdx 0 2 (by decide),
        Fin.sum_univ_three]
      simp only [p_sl, d_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, zero_add]
    · simp [T.yIdx_ne_yIdx (j := 0) (i₁ := 1) (i₂ := 2) (by decide) (by decide) (by decide)]
    · simp [(T.yIdx_ne_tIdx 0 1).symm, (T.yIdx_ne_tIdx 0 2).symm]
  change L.edgeLength (T.baseCone 0) (T.xIdx 0) - D L T.xRay q +
    ∑ l ∈ Finset.univ.erase (T.xIdx 0),
      (-E F W (F.edgeStep (T.baseCone 0) l)) * D L (F.coneRays (T.baseCone 0) l) q = _
  rw [hsum]; ring

/-- **Lemma `incline` (`H_t ≤ 2` split when `b = 0`, Sec. 4.1):**
    Directly reduces to `first_strip_from_base_cones` + `first_strip_split_of_Ht_le_2`
    (`Oda4D/Slices.lean`) via `permuteFan`. -/
theorem marked_tri_incline_split_of_Ht_le_2 {F : SmoothFanD 4} {P Q : SmoothPolytopeD F}
    {z : Fin 4 → ℤ} (hz : InP (P.add Q) z) (T : MarkedTri4D P Q)
    (hb0 : T.b = 0) (hHt : D (P.add Q) T.tRay z ≤ 2) : Split P Q z := by
  have hc : 0 ≤ T.c := (marked_tri_slopes_nonneg T).2
  obtain ⟨hopp_all, p_sl, d_vec, hd0, hW_eq⟩ := marked_tri_incline_far_facet T hb0
  set W := oppRay F (T.baseCone 0) (T.xIdx 0)
  -- Permute ONLY `T.baseCone 0` so slots `(0, 1, 2, 3)` become `(tRay, yRay 1, yRay 2, xRay)`.
  let π0 : Fin 4 ≃ Fin 4 := conePermOfFour (T.baseCone 0) T.tRay (T.yRay 1) (T.yRay 2) T.xRay
    ⟨T.tIdx 0, T.coneRays_tIdx 0⟩
    ⟨T.yIdx 0 1, T.coneRays_yIdx 0 1 (by decide)⟩
    ⟨T.yIdx 0 2, T.coneRays_yIdx 0 2 (by decide)⟩
    ⟨T.xIdx 0, T.coneRays_xIdx 0⟩
    (T.yRay_ne_tRay 1).symm (T.yRay_ne_tRay 2).symm T.xRay_ne_tRay.symm
    (fun h => by have := T.yRay_injective h; contradiction)
    (T.yRay_ne_xRay 1) (T.yRay_ne_xRay 2)
  have hπ0 := conePermOfFour_apply (T.baseCone 0) T.tRay (T.yRay 1) (T.yRay 2) T.xRay
    ⟨T.tIdx 0, T.coneRays_tIdx 0⟩ ⟨T.yIdx 0 1, T.coneRays_yIdx 0 1 (by decide)⟩
    ⟨T.yIdx 0 2, T.coneRays_yIdx 0 2 (by decide)⟩ ⟨T.xIdx 0, T.coneRays_xIdx 0⟩
    (T.yRay_ne_tRay 1).symm (T.yRay_ne_tRay 2).symm T.xRay_ne_tRay.symm
    (fun h => by have := T.yRay_injective h; contradiction)
    (T.yRay_ne_xRay 1) (T.yRay_ne_xRay 2)
  let perm : F.ConeIdx → Equiv.Perm (Fin 4) := fun σ =>
    if σ = T.baseCone 0 then π0 else Equiv.refl (Fin 4)
  let F' := permuteFan F perm
  let P' := permutePolytope P perm
  let Q' := permutePolytope Q perm
  have hσ₀_0 : F'.coneRays (T.baseCone 0) 0 = T.tRay := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 0) = T.tRay
    simp only [perm, ite_true]; exact hπ0.1
  have hσ₀_1 : F'.coneRays (T.baseCone 0) 1 = T.yRay 1 := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 1) = T.yRay 1
    simp only [perm, ite_true]; exact hπ0.2.1
  have hσ₀_2 : F'.coneRays (T.baseCone 0) 2 = T.yRay 2 := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 2) = T.yRay 2
    simp only [perm, ite_true]; exact hπ0.2.2.1
  have hσ₀_3 : F'.coneRays (T.baseCone 0) 3 = T.xRay := by
    change F.coneRays (T.baseCone 0) (perm (T.baseCone 0) 3) = T.xRay
    simp only [perm, ite_true]; exact hπ0.2.2.2
  -- Extract the strip on any `L : SmoothPolytopeD F` via `first_strip_from_base_cones`.
  have hstrip_L : ∀ L : SmoothPolytopeD F,
      let L' := permutePolytope L perm
      let B_L := L.edgeLength (T.baseCone 0) (T.xIdx 0)
      (∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ j : Fin 3, 0 ≤ B_L + p_sl * t + d_vec j * (T.toTriFace4D.a L + T.c * t)) ∧
      (∀ t : ℤ, (t = 0 ∨ t = 1) → ∀ y : Fin 3 → ℤ,
        (∀ j, 0 ≤ y j) → (∑ j : Fin 3, y j = T.toTriFace4D.a L + T.c * t) →
        ∀ x : ℤ, 0 ≤ x → x ≤ B_L + p_sl * t + ∑ j : Fin 3, d_vec j * y j →
        InP L' (chartPt L' (T.baseCone 0) ![t, y 1, y 2, x])) := by
    intro L L' B_L
    let hiCone : Fin 3 → F.ConeIdx := fun j => F.adj (T.baseCone j) (T.xIdx j)
    have hloT_ex : ∀ j : Fin 3, ∃ m : Fin 4, F'.coneRays (T.baseCone j) m = T.tRay := fun j =>
      ⟨(perm (T.baseCone j)).symm (T.tIdx j), by
        change F.coneRays (T.baseCone j) (perm (T.baseCone j) ((perm (T.baseCone j)).symm (T.tIdx j))) = T.tRay
        simp [T.coneRays_tIdx j]⟩
    have hhiT_ex : ∀ j : Fin 3, ∃ m : Fin 4, F'.coneRays (hiCone j) m = T.tRay := fun j => by
      obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
      rw [T.coneRays_tIdx j] at hm
      exact ⟨(perm (hiCone j)).symm m, by
        change F.coneRays (hiCone j) (perm (hiCone j) ((perm (hiCone j)).symm m)) = T.tRay
        simpa using hm⟩
    let loT : Fin 3 → Fin 4 := fun j => Classical.choose (hloT_ex j)
    let hiT : Fin 3 → Fin 4 := fun j => Classical.choose (hhiT_ex j)
    have hfs := first_strip_from_base_cones (F := F') L' (T.baseCone 0) T.yRay W
      (a_L := T.toTriFace4D.a L) (c := T.c) (B_L := B_L) (p := p_sl) (d := d_vec)
      (T.toTriFace4D.a_pos L) hc hσ₀_1 hσ₀_2
      (fun q => by
        rw [hσ₀_0]
        change ∑ j : Fin 3, D L (T.yRay j) q = T.toTriFace4D.a L + T.c * D L T.tRay q
        simpa [hb0] using T.toTriFace4D.mass_sum L q)
      (fun q => by
        rw [hσ₀_0, hσ₀_3]
        exact hW_eq L q)
      T.baseCone hiCone loT hiT
      (fun j => (Classical.choose_spec (hloT_ex j)).trans hσ₀_0.symm)
      (fun j => (Classical.choose_spec (hhiT_ex j)).trans hσ₀_0.symm)
      (fun j => ⟨(perm (T.baseCone j)).symm (T.xIdx j), by
        rw [hσ₀_3]
        change F.coneRays (T.baseCone j) (perm (T.baseCone j) ((perm (T.baseCone j)).symm (T.xIdx j))) = T.xRay
        simp [T.coneRays_xIdx j]⟩)
      (fun j => ⟨(perm (hiCone j)).symm (oppIdx F (T.baseCone j) (T.xIdx j)), by
        change F.coneRays (hiCone j) (perm (hiCone j) ((perm (hiCone j)).symm _)) = W
        simp only [Equiv.apply_symm_apply]
        exact hopp_all j⟩)
      (fun j i hij => ⟨(perm (T.baseCone j)).symm (T.yIdx j i), by
        change F.coneRays (T.baseCone j) (perm (T.baseCone j) ((perm (T.baseCone j)).symm _)) = T.yRay i
        simp [T.coneRays_yIdx j i hij]⟩)
      (fun j i hij => by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j i) (T.yIdx_ne_xIdx j i)
        rw [T.coneRays_yIdx j i hij] at hm
        exact ⟨(perm (hiCone j)).symm m, by
          change F.coneRays (hiCone j) (perm (hiCone j) ((perm (hiCone j)).symm m)) = T.yRay i
          simpa using hm⟩)
    refine ⟨hfs.1, fun t ht y hy0 hysum x hx0 hxle => ?_⟩
    let σ₀' : F'.ConeIdx := T.baseCone 0
    change InP L' (chartPt L' σ₀' ![t, y 1, y 2, x])
    rw [inP_iff (F := F'), toReal_chartPt (F := F')]
    have hmem := hfs.2 (t : ℝ) (x : ℝ) (fun j => (y j : ℝ))
      (by rcases ht with rfl | rfl <;> norm_num)
      (by rcases ht with rfl | rfl <;> norm_num)
      (fun j => by exact_mod_cast hy0 j)
      (by
        have h : ((∑ j : Fin 3, y j : ℤ) : ℝ) = ((T.toTriFace4D.a L + T.c * t : ℤ) : ℝ) := by
          exact_mod_cast hysum
        simpa [Int.cast_sum] using h)
      (by exact_mod_cast hx0)
      (by
        have h : (x : ℝ) ≤ ((B_L + p_sl * t + ∑ j : Fin 3, d_vec j * y j : ℤ) : ℝ) := by
          exact_mod_cast hxle
        simpa [Int.cast_sum] using h)
    convert hmem using 1
    congr 1; ext k; fin_cases k <;> simp
  have hsP := hstrip_L P
  have hsQ := hstrip_L Q
  rw [← split_permutePolytope perm]
  refine first_strip_split_of_Ht_le_2 (F := F') P' Q' (T.baseCone 0) (T.yRay 0) z
    ((inP_permutePolytope perm).mpr hz)
    (T.toTriFace4D.a_pos P) (T.toTriFace4D.a_pos Q) hc hsP.1 hsQ.1 hsP.2 hsQ.2 ?_ ?_ ?_
  · rw [hσ₀_0, hσ₀_1, hσ₀_2, permutePolytope_add]
    have hm := T.toTriFace4D.mass_sum (P.add Q) z
    rw [Fin.sum_univ_three, T.toTriFace4D.a_add, hb0, zero_mul, add_zero] at hm
    exact hm
  · rw [hσ₀_0, hσ₀_1, hσ₀_2, hσ₀_3, permutePolytope_add]
    have hWz : 0 ≤ D (P.add Q) W z := hz W
    have hWeq := hW_eq (P.add Q) z
    have hlen_add : (P.add Q).edgeLength (T.baseCone 0) (T.xIdx 0)
        = P.edgeLength (T.baseCone 0) (T.xIdx 0) + Q.edgeLength (T.baseCone 0) (T.xIdx 0) := by
      simp only [SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]; ring
    rw [hlen_add, Fin.sum_univ_three] at hWeq
    simp only [D_permutePolytope]
    linarith
  · rw [hσ₀_0, permutePolytope_add]
    exact hHt

/-! ### 4. Lemma `depth` (Triangle Part, Section 4.2) -/

section TriDepth

variable {F : SmoothFanD 4}

/-- Pure polygon lattice point `(x, t)` at base vertex `j` of a triangular 2-face `T`. -/
def triPurePt (T : TriFace4D F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) : Fin 4 → ℤ :=
  twoFacePt L (T.baseCone j) (T.xIdx j) (T.tIdx j) x t

lemma D_triPurePt (T : TriFace4D F) (L : SmoothPolytopeD F) (j : Fin 3) (x t : ℤ) :
    D L T.xRay (triPurePt T L j x t) = x ∧
    D L T.tRay (triPurePt T L j x t) = t ∧
    (∀ i : Fin 3, i ≠ j → D L (T.yRay i) (triPurePt T L j x t) = 0) := by
  unfold triPurePt twoFacePt
  refine ⟨?_, ?_, fun i hij => ?_⟩
  · rw [← T.coneRays_xIdx j, D_chartPt_coneRay]; simp
  · rw [← T.coneRays_tIdx j, D_chartPt_coneRay]; simp [(T.xIdx_ne_tIdx j).symm]
  · rw [← T.coneRays_yIdx j i hij, D_chartPt_coneRay]
    simp [T.yIdx_ne_xIdx j i, T.yIdx_ne_tIdx j i]

/-- Receiver coefficient `β_r` of the opposite facet `W_j = oppRay (baseCone j) (xIdx j)`. -/
def triOppBeta (T : TriFace4D F) (j r : Fin 3) : ℤ :=
  if r = j then 0 else -E F (oppRay F (T.baseCone j) (T.xIdx j)) (F.edgeStep (T.baseCone j) (T.yIdx j r))

@[simp] lemma triOppBeta_self (T : TriFace4D F) (j : Fin 3) : triOppBeta T j j = 0 := by
  simp [triOppBeta]

/-- **Section 4.2 (Opposite facet of a pure polygon missing `(1, 1)`):**
    If `D_j` misses `(1, 1)` on `L ∈ {P, Q}`, then `D_j` is the unit triangle `{x + t ≤ 1}`,
    its opposite facet `W = oppRay F (T.baseCone j) (T.xIdx j)` satisfies
    `D M W q = M.edgeLength (T.baseCone j) (T.xIdx j) - x - t + ∑ r, β_r y_r` on EVERY
    polytope `M` on `F`, every `β_r ≥ 0` (by `T.outside_tet`), and either `Split P Q z`
    (via `two_planes_split_4d`) or some `β_r ≥ 1`. -/
theorem marked_tri_missing_one_one {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (T : MarkedTri4D P Q)
    (L : SmoothPolytopeD F) (hL : L = P ∨ L = Q) (j : Fin 3)
    (hmiss : ¬ InP L (triPurePt T.toTriFace4D L j 1 1)) :
    let W := oppRay F (T.baseCone j) (T.xIdx j)
    let β := triOppBeta T.toTriFace4D j
    L.edgeLength (T.baseCone j) (T.xIdx j) = 1 ∧
    L.edgeLength (T.baseCone j) (T.tIdx j) = 1 ∧
    oppRay F (T.baseCone j) (T.tIdx j) = W ∧
    (∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ),
      D M W q = M.edgeLength (T.baseCone j) (T.xIdx j) - D M T.xRay q - D M T.tRay q
        + ∑ r : Fin 3, β r * D M (T.yRay r) q) ∧
    (∀ r : Fin 3, 0 ≤ β r) ∧
    (Split P Q z ∨ ∃ r : Fin 3, 1 ≤ β r) := by
  intro W β
  obtain ⟨hlen_x, hlen_t, hopp_xt, hE_t⟩ :=
    twoface_missing_one_one_is_unit_triangle L (T.baseCone j) (T.xIdx_ne_tIdx j) hmiss
  have hformula : ∀ (M : SmoothPolytopeD F) (q : Fin 4 → ℤ),
      D M W q = M.edgeLength (T.baseCone j) (T.xIdx j) - D M T.xRay q - D M T.tRay q
        + ∑ r : Fin 3, β r * D M (T.yRay r) q := by
    intro M q
    rw [D_oppRay_eq M (T.baseCone j) (T.xIdx j) q, T.coneRays_xIdx j]
    set r0 := j.succAbove 0
    set r1 := j.succAbove 1
    have hr0j : r0 ≠ j := (comp_fin3_other_two j).1
    have hr1j : r1 ≠ j := (comp_fin3_other_two j).2.1
    have hr01 : r0 ≠ r1 := (comp_fin3_other_two j).2.2
    have herase : Finset.univ.erase (T.xIdx j) = {T.tIdx j, T.yIdx j r0, T.yIdx j r1} := by
      ext l
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm j k = l := ⟨(T.basePerm j).symm l, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx, r0, r1]
      · simp [TriFace4D.xIdx, TriFace4D.tIdx]
      · have h2 : T.basePerm j 2 = T.yIdx j r0 := by simp [TriFace4D.yIdx, r0]
        rw [h2]; simp [T.yIdx_ne_xIdx j r0]
      · have h3 : T.basePerm j 3 = T.yIdx j r1 := by
          unfold TriFace4D.yIdx; rw [ite_eq_right hr01.symm]
        rw [h3]; simp [T.yIdx_ne_xIdx j r1]
    have hsum : ∑ l ∈ Finset.univ.erase (T.xIdx j),
          (-E F W (F.edgeStep (T.baseCone j) l)) * D M (F.coneRays (T.baseCone j) l) q
        = -D M T.tRay q + ∑ r : Fin 3, β r * D M (T.yRay r) q := by
      rw [herase, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · rw [T.coneRays_tIdx j, T.coneRays_yIdx j r0 hr0j, T.coneRays_yIdx j r1 hr1j, hE_t,
          fin3_sum_split j]
        change (-1 : ℤ) * D M T.tRay q +
            (-E F W (F.edgeStep (T.baseCone j) (T.yIdx j r0)) * D M (T.yRay r0) q +
             -E F W (F.edgeStep (T.baseCone j) (T.yIdx j r1)) * D M (T.yRay r1) q)
          = -D M T.tRay q + (β j * D M (T.yRay j) q + β r0 * D M (T.yRay r0) q +
             β r1 * D M (T.yRay r1) q)
        simp only [β, triOppBeta, ite_true, hr0j, hr1j, ite_false, zero_mul, zero_add]
        ring
      · simp [T.yIdx_ne_yIdx hr0j hr1j hr01]
      · simp [(T.yIdx_ne_tIdx j r0).symm, (T.yIdx_ne_tIdx j r1).symm]
    change M.edgeLength (T.baseCone j) (T.xIdx j) - D M T.xRay q +
      ∑ l ∈ Finset.univ.erase (T.xIdx j),
        (-E F W (F.edgeStep (T.baseCone j) l)) * D M (F.coneRays (T.baseCone j) l) q = _
    rw [hsum]; ring
  -- Nonnegativity `0 ≤ β r` via `T.outside_tet`.
  have hβ_nonneg : ∀ r : Fin 3, 0 ≤ β r := by
    intro r
    by_cases hrj : r = j
    · subst hrj; simp [β]
    · by_contra hneg
      have hβ_le : β r ≤ -1 := by omega
      -- Pick the third label `k ∉ {j, r}`.
      obtain ⟨k, hkj, hkr⟩ : ∃ k : Fin 3, k ≠ j ∧ k ≠ r := by
        rcases fin3_exhaust j r with rfl | h | h
        · exact (hrj rfl).elim
        · exact ⟨j.succAbove 1, (comp_fin3_other_two j).2.1, h ▸ (comp_fin3_other_two j).2.2.symm⟩
        · exact ⟨j.succAbove 0, (comp_fin3_other_two j).1, h ▸ (comp_fin3_other_two j).2.2⟩
      have hsum_jrk : ∀ f : Fin 3 → ℤ, ∑ m : Fin 3, f m = f j + f r + f k := fun f => by
        rw [fin3_sum_split j]
        rcases fin3_exhaust j r with rfl | hr0 | hr1
        · exact (hrj rfl).elim
        · have hk1 : k = j.succAbove 1 := by
            rcases fin3_exhaust j k with h | h | h
            · exact (hkj h).elim
            · exact (hkr (h.trans hr0.symm)).elim
            · exact h
          rw [hr0, hk1]
        · have hk0 : k = j.succAbove 0 := by
            rcases fin3_exhaust j k with h | h | h
            · exact (hkj h).elim
            · exact h
            · exact (hkr (h.trans hr1.symm)).elim
          rw [hr1, hk0]; ring
      -- Evaluate `D L W` at `L.vertex (T.baseCone r)`.
      have hW_r := hformula L (L.vertex (T.baseCone r))
      rw [hlen_x, T.D_xRay_baseCone, T.D_tRay_baseCone, hsum_jrk,
        T.D_yRay_baseCone_ne L r j (Ne.symm hrj), T.D_yRay_baseCone_self,
        T.D_yRay_baseCone_ne L r k hkr] at hW_r
      have hW_r_nn : 0 ≤ D L W (L.vertex (T.baseCone r)) := InP.vert L (T.baseCone r) W
      have haL := T.toTriFace4D.a_pos L
      have hβ_eq : β r = -1 := by nlinarith
      have ha_eq : T.toTriFace4D.a L = 1 := by nlinarith
      have hW_r0 : D L W (L.vertex (T.baseCone r)) = 0 := by nlinarith
      -- Since `L.vertex (F.adj (T.baseCone j) (T.yIdx j r)) = L.vertex (T.baseCone r)`,
      -- `W = oppRay F (T.baseCone j) (T.yIdx j r) = T.yRay j`!
      obtain ⟨_, hopp_yr, hv_yr⟩ := T.toTriFace4D.edge_to_other_base L hrj
      have hW_pos_j : 0 < D L W (L.vertex (T.baseCone j)) := by
        rw [D_oppRay_eq_edgeLength, hlen_x]; omega
      have hW_eq_yj : W = T.yRay j := by
        have h1 : W = oppRay F (T.baseCone j) (T.yIdx j r) :=
          eq_oppRay_of_tight_adj hW_pos_j (by rw [hv_yr]; exact hW_r0)
        exact h1.trans hopp_yr
      -- Now `{T.yRay k = 0}` is a unit tetrahedron `S : SimplexFacet F` with `S.a L = 1`!
      have hW_all : ∀ q : Fin 4 → ℤ,
          D L (T.yRay j) q + D L (T.yRay r) q + D L T.xRay q + D L T.tRay q
            = 1 + β k * D L (T.yRay k) q := by
        intro q
        have h := hformula L q
        rw [hW_eq_yj, hlen_x, hsum_jrk, hβ_eq] at h
        have hβj : β j = 0 := by simp [β]
        rw [hβj] at h
        linarith
      have hray_sum4 : ∑ i : Fin 4, F.ray (![T.yRay j, T.yRay r, T.xRay, T.tRay] i)
          = β k • F.ray (T.yRay k) := by
        rw [Fin.sum_univ_four]
        ext m
        have h0 := hW_all 0
        have hm := hW_all (Pi.single m 1)
        simp only [D, intPairing, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, sub_zero] at h0 hm
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        linarith
      have hyjr : T.yRay j ≠ T.yRay r := fun h => hrj (T.yRay_injective h).symm
      set τx := F.adj (T.baseCone j) (T.xIdx j)
      set τt := F.adj (T.baseCone j) (T.tIdx j)
      have hτx_k : ∃ m, F.coneRays τx m = T.yRay k := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j k) (T.yIdx_ne_xIdx j k)
        exact ⟨m, hm.trans (T.coneRays_yIdx j k hkj)⟩
      have hτx_r : ∃ m, F.coneRays τx m = T.yRay r := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j r) (T.yIdx_ne_xIdx j r)
        exact ⟨m, hm.trans (T.coneRays_yIdx j r hrj)⟩
      have hτx_t : ∃ m, F.coneRays τx m = T.tRay := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
        exact ⟨m, hm.trans (T.coneRays_tIdx j)⟩
      have hτx_j : ∃ m, F.coneRays τx m = T.yRay j :=
        ⟨oppIdx F (T.baseCone j) (T.xIdx j), hW_eq_yj⟩
      have hτt_k : ∃ m, F.coneRays τt m = T.yRay k := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j k) (T.yIdx_ne_tIdx j k)
        exact ⟨m, hm.trans (T.coneRays_yIdx j k hkj)⟩
      have hτt_r : ∃ m, F.coneRays τt m = T.yRay r := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j r) (T.yIdx_ne_tIdx j r)
        exact ⟨m, hm.trans (T.coneRays_yIdx j r hrj)⟩
      have hτt_x : ∃ m, F.coneRays τt m = T.xRay := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
        exact ⟨m, hm.trans (T.coneRays_xIdx j)⟩
      have hτt_j : ∃ m, F.coneRays τt m = T.yRay j :=
        ⟨oppIdx F (T.baseCone j) (T.tIdx j), hopp_xt.symm.trans hW_eq_yj⟩
      have hykr : T.yRay k ≠ T.yRay r := fun h => hkr (T.yRay_injective h)
      have hykj : T.yRay k ≠ T.yRay j := fun h => hkj (T.yRay_injective h)
      let p0 := conePermOfFour (T.baseCone j) (T.yRay k) (T.yRay r) T.xRay T.tRay
        ⟨T.yIdx j k, T.coneRays_yIdx j k hkj⟩ ⟨T.yIdx j r, T.coneRays_yIdx j r hrj⟩
        ⟨T.xIdx j, T.coneRays_xIdx j⟩ ⟨T.tIdx j, T.coneRays_tIdx j⟩
        hykr (T.yRay_ne_xRay k) (T.yRay_ne_tRay k) (T.yRay_ne_xRay r) (T.yRay_ne_tRay r) T.xRay_ne_tRay
      let p1 := conePermOfFour (T.baseCone r) (T.yRay j) (T.yRay k) T.xRay T.tRay
        ⟨T.yIdx r j, T.coneRays_yIdx r j (Ne.symm hrj)⟩ ⟨T.yIdx r k, T.coneRays_yIdx r k hkr⟩
        ⟨T.xIdx r, T.coneRays_xIdx r⟩ ⟨T.tIdx r, T.coneRays_tIdx r⟩
        hykj.symm (T.yRay_ne_xRay j) (T.yRay_ne_tRay j) (T.yRay_ne_xRay k) (T.yRay_ne_tRay k) T.xRay_ne_tRay
      let p2 := conePermOfFour τx (T.yRay j) (T.yRay r) (T.yRay k) T.tRay
        hτx_j hτx_r hτx_k hτx_t
        hyjr hykj.symm (T.yRay_ne_tRay j) hykr.symm (T.yRay_ne_tRay r) (T.yRay_ne_tRay k)
      let p3 := conePermOfFour τt (T.yRay j) (T.yRay r) T.xRay (T.yRay k)
        hτt_j hτt_r hτt_x hτt_k
        hyjr (T.yRay_ne_xRay j) hykj.symm (T.yRay_ne_xRay r) hykr.symm (T.yRay_ne_xRay k).symm
      let S : SimplexFacet F :=
        { xRay := T.yRay k
          yRay := ![T.yRay j, T.yRay r, T.xRay, T.tRay]
          b := β k
          ray_sum := hray_sum4
          baseCone := ![T.baseCone j, T.baseCone r, τx, τt]
          basePerm := ![p0, p1, p2, p3]
          baseCone_ray := fun a c => by
            have hp0 := conePermOfFour_apply (T.baseCone j) (T.yRay k) (T.yRay r) T.xRay T.tRay
              ⟨T.yIdx j k, T.coneRays_yIdx j k hkj⟩ ⟨T.yIdx j r, T.coneRays_yIdx j r hrj⟩
              ⟨T.xIdx j, T.coneRays_xIdx j⟩ ⟨T.tIdx j, T.coneRays_tIdx j⟩
              hykr (T.yRay_ne_xRay k) (T.yRay_ne_tRay k) (T.yRay_ne_xRay r) (T.yRay_ne_tRay r) T.xRay_ne_tRay
            have hp1 := conePermOfFour_apply (T.baseCone r) (T.yRay j) (T.yRay k) T.xRay T.tRay
              ⟨T.yIdx r j, T.coneRays_yIdx r j (Ne.symm hrj)⟩ ⟨T.yIdx r k, T.coneRays_yIdx r k hkr⟩
              ⟨T.xIdx r, T.coneRays_xIdx r⟩ ⟨T.tIdx r, T.coneRays_tIdx r⟩
              hykj.symm (T.yRay_ne_xRay j) (T.yRay_ne_tRay j) (T.yRay_ne_xRay k) (T.yRay_ne_tRay k) T.xRay_ne_tRay
            have hp2 := conePermOfFour_apply τx (T.yRay j) (T.yRay r) (T.yRay k) T.tRay
              hτx_j hτx_r hτx_k hτx_t
              hyjr hykj.symm (T.yRay_ne_tRay j) hykr.symm (T.yRay_ne_tRay r) (T.yRay_ne_tRay k)
            have hp3 := conePermOfFour_apply τt (T.yRay j) (T.yRay r) T.xRay (T.yRay k)
              hτt_j hτt_r hτt_x hτt_k
              hyjr (T.yRay_ne_xRay j) hykj.symm (T.yRay_ne_xRay r) hykr.symm (T.yRay_ne_xRay k).symm
            fin_cases a <;> fin_cases c <;> simp [p0, p1, p2, p3, hp0, hp1, hp2, hp3]
          yRay_not_mem := fun a l => by
            fin_cases a
            · exact T.yRay_not_mem j l
            · exact T.yRay_not_mem r l
            · simpa [τx, T.coneRays_xIdx j] using F.adj_not_mem (T.baseCone j) (T.xIdx j) l
            · simpa [τt, T.coneRays_tIdx j] using F.adj_not_mem (T.baseCone j) (T.tIdx j) l }
      have hSa : S.a L = 1 := by
        change (∑ i : Fin 4, L.h (![T.yRay j, T.yRay r, T.xRay, T.tRay] i)) - β k * L.h (T.yRay k) = 1
        rw [Fin.sum_univ_four]
        have h0 := hW_all 0
        simp only [D, intPairing, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      have hSmark : S.a P = 1 ∨ S.a Q = 1 := by rcases hL with rfl | rfl; exact Or.inl hSa; exact Or.inr hSa
      exact T.outside_tet S hSmark j (T.yIdx j k) (T.coneRays_yIdx j k hkj)
  -- At least one `β r ≥ 1`, else `TwoPlanes4D L T.xRay` → `Split P Q z`.
  refine ⟨hlen_x, hlen_t, hopp_xt.symm, hformula, hβ_nonneg, ?_⟩
  by_cases hex : ∃ r : Fin 3, 1 ≤ β r
  · exact Or.inr hex
  · left
    push Not at hex
    have hβ0 : ∀ r : Fin 3, β r = 0 := fun r => by have := hβ_nonneg r; have := hex r; omega
    refine two_planes_split_4d P Q L T.xRay (twoPlanes4D_of_thin T.xRay ?_) z hz
    rintro ⟨σ, hσ⟩
    have hW := hformula L (L.vertex σ)
    rw [hlen_x] at hW
    have hsum0 : ∑ r : Fin 3, β r * D L (T.yRay r) (L.vertex σ) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hβ0 r, zero_mul]
    rw [hsum0, add_zero] at hW
    have hWnn := InP.vert L σ W
    have htnn := InP.vert L σ T.tRay
    omega

/-- Stopping-group equivalence relation at `(x, t) = (1, 1)` on a triangular 2-face `T`. -/
def sameMixGroup (T : TriFace4D F) (L : SmoothPolytopeD F) (j₁ j₂ : Fin 3) : Prop :=
  j₁ = j₂ ∨
    (¬ InP L (triPurePt T L j₁ 1 1) ∧ ¬ InP L (triPurePt T L j₂ 1 1) ∧
     oppRay F (T.baseCone j₁) (T.xIdx j₁) = oppRay F (T.baseCone j₂) (T.xIdx j₂))

lemma sameMixGroup_equiv (T : TriFace4D F) (L : SmoothPolytopeD F) :
    Equivalence (sameMixGroup T L) where
  refl _ := Or.inl rfl
  symm := by rintro a b (rfl | ⟨h1, h2, h3⟩); exact Or.inl rfl; exact Or.inr ⟨h2, h1, h3.symm⟩
  trans := by
    rintro a b c (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨h4, h5, h6⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h4, h5, h6⟩
    · exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h5, h3.trans h6⟩

/-- When `D_j` misses `(1, 1)` on `L ∈ {P, Q}`, `triOppBeta T j r = 0 ↔ sameMixGroup T L j r`
    for every `r ≠ j`. -/
lemma triOppBeta_zero_iff_sameMixGroup {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (T : MarkedTri4D P Q)
    (L : SmoothPolytopeD F) (hL : L = P ∨ L = Q) (j : Fin 3)
    (hmiss : ¬ InP L (triPurePt T.toTriFace4D L j 1 1)) :
    ∀ r : Fin 3, r ≠ j → (triOppBeta T.toTriFace4D j r = 0 ↔ sameMixGroup T.toTriFace4D L j r) := by
  obtain ⟨hb, _⟩ := marked_tri_slopes_nonneg T
  obtain ⟨hlen_x, _, _, hformula, _, _⟩ := marked_tri_missing_one_one hz T L hL j hmiss
  set W := oppRay F (T.baseCone j) (T.xIdx j)
  intro r hrj
  obtain ⟨k, hkj, hkr⟩ : ∃ k : Fin 3, k ≠ j ∧ k ≠ r := by
    rcases fin3_exhaust j r with rfl | h | h
    · exact (hrj rfl).elim
    · exact ⟨j.succAbove 1, (comp_fin3_other_two j).2.1, h ▸ (comp_fin3_other_two j).2.2.symm⟩
    · exact ⟨j.succAbove 0, (comp_fin3_other_two j).1, h ▸ (comp_fin3_other_two j).2.2⟩
  have hsum_jrk : ∀ f : Fin 3 → ℤ, ∑ m : Fin 3, f m = f j + f r + f k := fun f => by
    rw [fin3_sum_split j]
    rcases fin3_exhaust j r with rfl | hr0 | hr1
    · exact (hrj rfl).elim
    · have hk1 : k = j.succAbove 1 := by
        rcases fin3_exhaust j k with h | h | h
        · exact (hkj h).elim
        · exact (hkr (h.trans hr0.symm)).elim
        · exact h
      rw [hr0, hk1]
    · have hk0 : k = j.succAbove 0 := by
        rcases fin3_exhaust j k with h | h | h
        · exact (hkj h).elim
        · exact h
        · exact (hkr (h.trans hr1.symm)).elim
      rw [hr1, hk0]; ring
  constructor
  · intro hβ0
    have hmiss_r : ¬ InP L (triPurePt T.toTriFace4D L r 1 1) := by
      intro hin
      have hW := hformula L (triPurePt T.toTriFace4D L r 1 1)
      obtain ⟨hx, ht, hy⟩ := D_triPurePt T.toTriFace4D L r 1 1
      rw [hlen_x, hx, ht, hsum_jrk, hy j hrj.symm, hy k hkr, hβ0] at hW
      have hnn := hin W
      omega
    have hWr_pos : 0 < D L W (L.vertex (T.baseCone r)) := by
      have hW := hformula L (L.vertex (T.baseCone r))
      rw [hlen_x, T.D_xRay_baseCone, T.D_tRay_baseCone, hsum_jrk,
        T.D_yRay_baseCone_ne L r j hrj.symm, T.D_yRay_baseCone_ne L r k hkr, hβ0] at hW
      omega
    have hWr_adj0 : D L W (L.vertex (F.adj (T.baseCone r) (T.xIdx r))) = 0 := by
      obtain ⟨hlen_rx, _, _, _, _, _⟩ := marked_tri_missing_one_one hz T L hL r hmiss_r
      have hW := hformula L (L.vertex (F.adj (T.baseCone r) (T.xIdx r)))
      have hadj_x : D L T.xRay (L.vertex (F.adj (T.baseCone r) (T.xIdx r))) = 1 := by
        rw [L.vertex_adj_eq, hlen_rx, one_smul, D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx r]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.xIdx r) (T.xIdx r)
        simp only [ite_true] at he
        change 0 - intPairing _ _ = 1; rw [he]; ring
      have hadj_t : D L T.tRay (L.vertex (F.adj (T.baseCone r) (T.xIdx r))) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.tIdx r) (T.xIdx_ne_tIdx r).symm
        rw [← hm.trans (T.coneRays_tIdx r), D_tight]
      have hadj_yj : D L (T.yRay j) (L.vertex (F.adj (T.baseCone r) (T.xIdx r))) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.yIdx r j) (T.yIdx_ne_xIdx r j)
        rw [← hm.trans (T.coneRays_yIdx r j hrj.symm), D_tight]
      have hadj_yk : D L (T.yRay k) (L.vertex (F.adj (T.baseCone r) (T.xIdx r))) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.yIdx r k) (T.yIdx_ne_xIdx r k)
        rw [← hm.trans (T.coneRays_yIdx r k hkr), D_tight]
      rw [hlen_x, hadj_x, hadj_t, hsum_jrk, hadj_yj, hadj_yk, hβ0] at hW
      omega
    have hopp_eq : W = oppRay F (T.baseCone r) (T.xIdx r) :=
      eq_oppRay_of_tight_adj hWr_pos hWr_adj0
    exact Or.inr ⟨hmiss, hmiss_r, hopp_eq⟩
  · rintro (heq | ⟨_, hmiss_r, hopp_eq⟩)
    · exact (hrj heq.symm).elim
    · obtain ⟨hlen_rx, _, _, _, _, _⟩ := marked_tri_missing_one_one hz T L hL r hmiss_r
      set τ := F.adj (T.baseCone r) (T.xIdx r)
      have hW0 : D L W (L.vertex τ) = 0 := by
        dsimp only [W]; rw [hopp_eq]; exact D_tight L τ (oppIdx F (T.baseCone r) (T.xIdx r))
      have hadj_x : D L T.xRay (L.vertex τ) = 1 := by
        rw [L.vertex_adj_eq, hlen_rx, one_smul, D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx r]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.xIdx r) (T.xIdx r)
        simp only [ite_true] at he
        change 0 - intPairing _ _ = 1; rw [he]; ring
      have hadj_t : D L T.tRay (L.vertex τ) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.tIdx r) (T.xIdx_ne_tIdx r).symm
        rw [← hm.trans (T.coneRays_tIdx r), D_tight]
      have hadj_yj : D L (T.yRay j) (L.vertex τ) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.yIdx r j) (T.yIdx_ne_xIdx r j)
        rw [← hm.trans (T.coneRays_yIdx r j hrj.symm), D_tight]
      have hadj_yk : D L (T.yRay k) (L.vertex τ) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.yIdx r k) (T.yIdx_ne_xIdx r k)
        rw [← hm.trans (T.coneRays_yIdx r k hkr), D_tight]
      have hadj_yr : D L (T.yRay r) (L.vertex τ) = T.toTriFace4D.a L + T.b := by
        have hm := T.toTriFace4D.mass_sum L (L.vertex τ)
        rw [hsum_jrk, hadj_yj, hadj_yk, hadj_x, hadj_t] at hm
        linarith
      have hW := hformula L (L.vertex τ)
      rw [hW0, hlen_x, hadj_x, hadj_t, hsum_jrk, hadj_yj, hadj_yk, hadj_yr] at hW
      have hpos : 1 ≤ T.toTriFace4D.a L + T.b := by linarith [T.toTriFace4D.a_pos L]
      nlinarith

/-- Releasing a positive receiver `y_r` (`1 ≤ triOppBeta T j r`) by step `s ∈ [0, 1]` at the
    far endpoints `(1, 0)` and `(0, 1)` of unit pure triangle `D_j`. -/
lemma tri_release_endpoints {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (T : MarkedTri4D P Q)
    (L : SmoothPolytopeD F) (hL : L = P ∨ L = Q) {j r : Fin 3}
    (hmiss : ¬ InP L (triPurePt T.toTriFace4D L j 1 1))
    (hβ : 1 ≤ triOppBeta T.toTriFace4D j r)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∃ pt ∈ L.toSet, DR L T.xRay pt = 1 + s * (triOppBeta T.toTriFace4D j r : ℝ) ∧
      DR L T.tRay pt = 0 ∧ DR L (T.yRay r) pt = s ∧
      ∀ k : Fin 3, k ≠ j → k ≠ r → DR L (T.yRay k) pt = 0) ∧
    (∃ pt ∈ L.toSet, DR L T.xRay pt = 0 ∧
      DR L T.tRay pt = 1 + s * (triOppBeta T.toTriFace4D j r : ℝ) ∧
      DR L (T.yRay r) pt = s ∧
      ∀ k : Fin 3, k ≠ j → k ≠ r → DR L (T.yRay k) pt = 0) := by
  have hrj : r ≠ j := fun h => by subst h; simp at hβ
  obtain ⟨hlen_x, hlen_t, hopp_t, hformula, _, _⟩ := marked_tri_missing_one_one hz T L hL j hmiss
  set W := oppRay F (T.baseCone j) (T.xIdx j)
  set β := triOppBeta T.toTriFace4D j
  have hformulaR : ∀ pt : Fin 4 → ℝ,
      DR L W pt = 1 - DR L T.xRay pt - DR L T.tRay pt + ∑ i : Fin 3, (β i : ℝ) * DR L (T.yRay i) pt := by
    intro pt
    conv_lhs => rw [← chartPtR_coords L (T.baseCone j) pt]
    have hlin := DR_expand_at_cone L (T.baseCone j) W (chartPtR L (T.baseCone j)
      (fun l => DR L (F.coneRays (T.baseCone j) l) pt))
    rw [hlin, D_oppRay_eq_edgeLength, hlen_x]
    simp only [DR_chartPtR_coneRay, Int.cast_one]
    have hE_eq : ∀ l : Fin 4, -E F W (F.edgeStep (T.baseCone j) l) =
        if l = T.xIdx j then -1
        else if l = T.tIdx j then -1
        else if l = T.yIdx j (j.succAbove 0) then β (j.succAbove 0)
        else β (j.succAbove 1) := by
      intro l
      let p1 := L.vertex (T.baseCone j) + F.edgeStep (T.baseCone j) l
      have h1 := hformula L p1
      have h2 : D L W p1 = 1 - E F W (F.edgeStep (T.baseCone j) l) := by
        dsimp only [p1]; rw [D_add, D_oppRay_eq_edgeLength, hlen_x]
      have hp1 : ∀ m : Fin 4, D L (F.coneRays (T.baseCone j) m) p1 = if m = l then 1 else 0 := by
        intro m; dsimp only [p1]; rw [D_add, D_tight]
        change 0 - intPairing (F.ray (F.coneRays (T.baseCone j) m)) (F.edgeStep (T.baseCone j) l) = _
        rw [F.intPairing_coneRay_edgeStep]; split_ifs <;> ring
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm j k = l := ⟨(T.basePerm j).symm l, Equiv.apply_symm_apply _ _⟩
      have hx1 : D L T.xRay p1 = if T.xIdx j = T.basePerm j k then 1 else 0 := by
        rw [← T.coneRays_xIdx j, hp1]
      have ht1 : D L T.tRay p1 = if T.tIdx j = T.basePerm j k then 1 else 0 := by
        rw [← T.coneRays_tIdx j, hp1]
      have hy0 : D L (T.yRay (j.succAbove 0)) p1 = if T.yIdx j (j.succAbove 0) = T.basePerm j k then 1 else 0 := by
        rw [← T.coneRays_yIdx j _ (comp_fin3_other_two j).1, hp1]
      have hy1 : D L (T.yRay (j.succAbove 1)) p1 = if T.yIdx j (j.succAbove 1) = T.basePerm j k then 1 else 0 := by
        rw [← T.coneRays_yIdx j _ (comp_fin3_other_two j).2.1, hp1]
      rw [hlen_x, hx1, ht1, fin3_sum_split j, hy0, hy1] at h1
      have hβj : β j = 0 := triOppBeta_self _ j
      rw [hβj, zero_mul, zero_add] at h1
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx] at h1 ⊢; linarith
      · simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx] at h1 ⊢; linarith
      · have hne01 : j.succAbove 1 ≠ j.succAbove 0 := (comp_fin3_other_two j).2.2.symm
        simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx, hne01] at h1 ⊢; linarith
      · have hne01 : j.succAbove 1 ≠ j.succAbove 0 := (comp_fin3_other_two j).2.2.symm
        simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx, hne01] at h1 ⊢; linarith
    have hsum_l : ∑ l : Fin 4, (-(E F W (F.edgeStep (T.baseCone j) l)) : ℝ) * DR L (F.coneRays (T.baseCone j) l) pt
        = -DR L T.xRay pt - DR L T.tRay pt + ∑ i : Fin 3, (β i : ℝ) * DR L (T.yRay i) pt := by
      rw [← Equiv.sum_comp (T.basePerm j), Fin.sum_univ_four, fin3_sum_split j]
      have h0 := hE_eq (T.basePerm j 0)
      have h1 := hE_eq (T.basePerm j 1)
      have h2 := hE_eq (T.basePerm j 2)
      have h3 := hE_eq (T.basePerm j 3)
      have hne01 : j.succAbove 1 ≠ j.succAbove 0 := (comp_fin3_other_two j).2.2.symm
      simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx] at h0 h1 h2 h3
      have h0r : (-(E F W (F.edgeStep (T.baseCone j) (T.basePerm j 0))) : ℝ) = -1 := by
        have h0' : (E F W (F.edgeStep (T.baseCone j) (T.basePerm j 0)) : ℝ) = 1 := by exact_mod_cast h0
        linarith
      have h1r : (-(E F W (F.edgeStep (T.baseCone j) (T.basePerm j 1))) : ℝ) = -1 := by
        have h1' : (E F W (F.edgeStep (T.baseCone j) (T.basePerm j 1)) : ℝ) = 1 := by exact_mod_cast h1
        linarith
      have h2r : (-(E F W (F.edgeStep (T.baseCone j) (T.basePerm j 2))) : ℝ) = (β (j.succAbove 0) : ℝ) := by exact_mod_cast h2
      have h3r : (-(E F W (F.edgeStep (T.baseCone j) (T.basePerm j 3))) : ℝ) = (β (j.succAbove 1) : ℝ) := by exact_mod_cast h3
      rw [h0r, h1r, h2r, h3r, (T.baseCone_ray j).1, (T.baseCone_ray j).2.1,
        (T.baseCone_ray j).2.2.1, (T.baseCone_ray j).2.2.2]
      have hβj : β j = 0 := triOppBeta_self _ j
      rw [hβj, Int.cast_zero, zero_mul, zero_add]; ring
    rw [hsum_l]; ring
  constructor
  · -- Release `y_r` from `τ_x = F.adj (T.baseCone j) (T.xIdx j)`.
    set τx := F.adj (T.baseCone j) (T.xIdx j)
    obtain ⟨mr, hmr⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j r) (T.yIdx_ne_xIdx j r)
    rw [T.coneRays_yIdx j r hrj] at hmr
    let pt := toReal (L.vertex τx) + s • toReal (F.edgeStep τx mr)
    have hmem : pt ∈ L.toSet :=
      edge_point_mem L τx mr hs0 (hs1.trans (by exact_mod_cast L.edgeLength_pos τx mr))
    have hpt_yr : DR L (T.yRay r) pt = s := by
      dsimp only [pt]; rw [DR_add_smul_int, ← hmr, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
    have hpt_t : DR L T.tRay pt = 0 := by
      obtain ⟨mt, hmt⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
      rw [T.coneRays_tIdx j] at hmt
      have hne : mt ≠ mr := fun e => T.yRay_ne_tRay r (hmr.symm.trans (e ▸ hmt))
      dsimp only [pt]; rw [DR_add_smul_int, ← hmt, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hpt_W : DR L W pt = 0 := by
      have hne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ mr := by
        intro e
        have h1 : W = T.yRay r := by unfold W oppRay; rw [e]; exact hmr
        exact oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j r)
          (by rw [T.coneRays_yIdx j r hrj, ← h1])
      dsimp only [pt, W, oppRay]; rw [DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hpt_yk : ∀ k : Fin 3, k ≠ j → k ≠ r → DR L (T.yRay k) pt = 0 := by
      intro k hkj hkr
      obtain ⟨mk, hmk⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j k) (T.yIdx_ne_xIdx j k)
      rw [T.coneRays_yIdx j k hkj] at hmk
      have hne : mk ≠ mr := fun e => hkr (T.yRay_injective (hmk.symm.trans (e ▸ hmr)))
      dsimp only [pt]; rw [DR_add_smul_int, ← hmk, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hpt_x : DR L T.xRay pt = 1 + s * (β r : ℝ) := by
      have hW := hformulaR pt
      rw [hpt_W, hpt_t] at hW
      have hsum : ∑ i : Fin 3, (β i : ℝ) * DR L (T.yRay i) pt = s * (β r : ℝ) := by
        have hterm : ∀ i : Fin 3, (β i : ℝ) * DR L (T.yRay i) pt = if i = r then s * (β r : ℝ) else 0 := by
          intro i; by_cases hij : i = j
          · subst hij; simp [β, hrj.symm]
          · by_cases hir : i = r
            · subst hir; simp [hpt_yr, mul_comm]
            · simp [hir, hpt_yk i hij hir]
        rw [Finset.sum_congr rfl fun i _ => hterm i]; simp
      rw [hsum] at hW; linarith
    exact ⟨pt, hmem, hpt_x, hpt_t, hpt_yr, hpt_yk⟩
  · -- Release `y_r` from `τ_t = F.adj (T.baseCone j) (T.tIdx j)`.
    set τt := F.adj (T.baseCone j) (T.tIdx j)
    obtain ⟨mr, hmr⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j r) (T.yIdx_ne_tIdx j r)
    rw [T.coneRays_yIdx j r hrj] at hmr
    let pt := toReal (L.vertex τt) + s • toReal (F.edgeStep τt mr)
    have hmem : pt ∈ L.toSet :=
      edge_point_mem L τt mr hs0 (hs1.trans (by exact_mod_cast L.edgeLength_pos τt mr))
    have hpt_yr : DR L (T.yRay r) pt = s := by
      dsimp only [pt]; rw [DR_add_smul_int, ← hmr, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
    have hpt_x : DR L T.xRay pt = 0 := by
      obtain ⟨mx, hmx⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.xIdx j) (T.xIdx_ne_tIdx j)
      rw [T.coneRays_xIdx j] at hmx
      have hne : mx ≠ mr := fun e => T.yRay_ne_xRay r (hmr.symm.trans (e ▸ hmx))
      dsimp only [pt]; rw [DR_add_smul_int, ← hmx, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hpt_W : DR L W pt = 0 := by
      have hne : oppIdx F (T.baseCone j) (T.tIdx j) ≠ mr := by
        intro e
        have h1 : oppRay F (T.baseCone j) (T.tIdx j) = T.yRay r := by unfold oppRay; rw [e]; exact hmr
        exact oppRay_ne_coneRays F (T.baseCone j) (T.tIdx j) (T.yIdx j r)
          (by rw [T.coneRays_yIdx j r hrj, ← h1])
      rw [← hopp_t]
      dsimp only [pt, oppRay]; rw [DR_add_smul_int, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hpt_yk : ∀ k : Fin 3, k ≠ j → k ≠ r → DR L (T.yRay k) pt = 0 := by
      intro k hkj hkr
      obtain ⟨mk, hmk⟩ := F.adj_shares (T.baseCone j) (T.tIdx j) (T.yIdx j k) (T.yIdx_ne_tIdx j k)
      rw [T.coneRays_yIdx j k hkj] at hmk
      have hne : mk ≠ mr := fun e => hkr (T.yRay_injective (hmk.symm.trans (e ▸ hmr)))
      dsimp only [pt]; rw [DR_add_smul_int, ← hmk, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
    have hpt_t : DR L T.tRay pt = 1 + s * (β r : ℝ) := by
      have hW := hformulaR pt
      rw [hpt_W, hpt_x] at hW
      have hsum : ∑ i : Fin 3, (β i : ℝ) * DR L (T.yRay i) pt = s * (β r : ℝ) := by
        have hterm : ∀ i : Fin 3, (β i : ℝ) * DR L (T.yRay i) pt = if i = r then s * (β r : ℝ) else 0 := by
          intro i; by_cases hij : i = j
          · subst hij; simp [β, hrj.symm]
          · by_cases hir : i = r
            · subst hir; simp [hpt_yr, mul_comm]
            · simp [hir, hpt_yk i hij hir]
        rw [Finset.sum_congr rfl fun i _ => hterm i]; simp
      rw [hsum] at hW; linarith
    exact ⟨pt, hmem, hpt_x, hpt_t, hpt_yr, hpt_yk⟩

/-- **Reservation rule at `(x, t) = (1, 1)`** (Sec. 4.2):
    Any nonnegative integer mass vector `Y` summing to `a_L + b + c` with `Y k₁ ≥ 1, Y k₂ ≥ 1`
    in different `sameMixGroup` classes occurs at `(1, 1)` in `L`. -/
lemma mix_one_one_transfer {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (T : MarkedTri4D P Q)
    (L : SmoothPolytopeD F) (hL : L = P ∨ L = Q)
    (Y : Fin 3 → ℤ) (hY0 : ∀ j, 0 ≤ Y j)
    (hYsum : ∑ j : Fin 3, Y j = T.toTriFace4D.a L + T.b + T.c)
    {k₁ k₂ : Fin 3} (hYk₁ : 1 ≤ Y k₁) (hYk₂ : 1 ≤ Y k₂)
    (hdiff : ¬ sameMixGroup T.toTriFace4D L k₁ k₂) :
    ∃ p : Fin 4 → ℤ, InP L p ∧ D L T.xRay p = 1 ∧ D L T.tRay p = 1 ∧
      ∀ j : Fin 3, D L (T.yRay j) p = Y j := by
  refine T.toTriFace4D.exists_int_of_real_slice L ?_
  let Φ : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun pt j => DR L (T.yRay j) pt
  let slice11 : Set (Fin 4 → ℝ) := {pt ∈ L.toSet | DR L T.xRay pt = 1 ∧ DR L T.tRay pt = 1}
  let S : Set (Fin 3 → ℝ) := Φ '' slice11
  have hslice_comp : IsCompact slice11 := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
    exact L.isCompact_toSet.isClosed.inter
      ((isClosed_eq (continuous_DR L T.xRay) continuous_const).inter
       (isClosed_eq (continuous_DR L T.tRay) continuous_const))
  have hΦ_cont : Continuous Φ := continuous_pi fun j => continuous_DR L (T.yRay j)
  have hS_closed : IsClosed S := (hslice_comp.image hΦ_cont).isClosed
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨x, ⟨hxL, hxx, hxt⟩, rfl⟩ _ ⟨y, ⟨hyL, hyx, hyt⟩, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, ⟨L.convex_toSet hxL hyL ha hb hab, ?_, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, hxx, hyx, ← add_mul, hab, one_mul]
    · rw [DR_convex_comb L _ hab, hxt, hyt, ← add_mul, hab, one_mul]
    · ext j; simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact DR_convex_comb L (T.yRay j) hab x y
  have hS_sim : ∀ u ∈ S, (∀ j, 0 ≤ u j) ∧ ∑ j : Fin 3, u j = (T.toTriFace4D.a L : ℝ) + (T.b : ℝ) + (T.c : ℝ) := by
    rintro _ ⟨pt, ⟨hptL, hptx, hptt⟩, rfl⟩
    refine ⟨fun j => mem_toSet_iff_DR.mp hptL _, ?_⟩
    have hm := T.toTriFace4D.mass_sum_real L pt
    rw [hptx, hptt, mul_one, mul_one] at hm; exact hm
  have hYsum_r : ∑ j : Fin 3, (Y j : ℝ) = (T.toTriFace4D.a L : ℝ) + (T.b : ℝ) + (T.c : ℝ) := by
    have h : ((∑ j : Fin 3, Y j : ℤ) : ℝ) = ((T.toTriFace4D.a L + T.b + T.c : ℤ) : ℝ) := by exact_mod_cast hYsum
    simpa [Int.cast_sum] using h
  have hY_mem : (fun j => (Y j : ℝ)) ∈ S := by
    refine transfer_test hS_conv hS_closed hS_sim (fun j => (Y j : ℝ))
      (fun j => by exact_mod_cast hY0 j) hYsum_r ⟨k₁, by exact_mod_cast (by omega : (0 : ℤ) < Y k₁)⟩ ?_
    intro j _
    by_cases h11 : InP L (triPurePt T.toTriFace4D L j 1 1)
    · obtain ⟨hx, ht, hy⟩ := D_triPurePt T.toTriFace4D L j 1 1
      refine ⟨Φ (toReal (triPurePt T.toTriFace4D L j 1 1)),
        ⟨toReal (triPurePt T.toTriFace4D L j 1 1),
          ⟨inP_iff.mp h11, by rw [DR_toReal, hx]; simp, by rw [DR_toReal, ht]; simp⟩, rfl⟩, ?_⟩
      intro i hij
      dsimp only [Φ]
      rw [DR_toReal, hy i hij, Int.cast_zero]
      exact_mod_cast hY0 i
    · have heq := sameMixGroup_equiv T.toTriFace4D L
      have hβnn := (marked_tri_missing_one_one hz T L hL j h11).2.2.2.2.1
      have hiff := triOppBeta_zero_iff_sameMixGroup hz T L hL j h11
      have hex_r : ∃ r : Fin 3, r ≠ j ∧ 1 ≤ triOppBeta T.toTriFace4D j r ∧ 1 ≤ Y r := by
        by_cases h1 : sameMixGroup T.toTriFace4D L j k₁
        · have h2 : ¬ sameMixGroup T.toTriFace4D L j k₂ := fun h => hdiff (heq.trans (heq.symm h1) h)
          have hne : k₂ ≠ j := fun h => h2 (h ▸ heq.refl j)
          have hβne : triOppBeta T.toTriFace4D j k₂ ≠ 0 := fun h0 => h2 ((hiff k₂ hne).mp h0)
          have := hβnn k₂
          exact ⟨k₂, hne, by omega, hYk₂⟩
        · have hne : k₁ ≠ j := fun h => h1 (h ▸ heq.refl j)
          have hβne : triOppBeta T.toTriFace4D j k₁ ≠ 0 := fun h0 => h1 ((hiff k₁ hne).mp h0)
          have := hβnn k₁
          exact ⟨k₁, hne, by omega, hYk₁⟩
      obtain ⟨r, hrj, hβr, hYr⟩ := hex_r
      have hβ_pos : (0 : ℝ) < (triOppBeta T.toTriFace4D j r : ℝ) := by
        have h1 : (1 : ℝ) ≤ (triOppBeta T.toTriFace4D j r : ℝ) := by exact_mod_cast hβr
        linarith
      let s : ℝ := 1 / (triOppBeta T.toTriFace4D j r : ℝ)
      have hs0 : 0 ≤ s := div_nonneg zero_le_one (le_of_lt hβ_pos)
      have hs1 : s ≤ 1 := (div_le_one hβ_pos).mpr (by exact_mod_cast hβr)
      obtain ⟨⟨px, hpxL, hpx_x, hpx_t, hpx_yr, hpx_yk⟩,
              ⟨pt, hptL, hpt_x, hpt_t, hpt_yr, hpt_yk⟩⟩ :=
        tri_release_endpoints hz T L hL h11 hβr hs0 hs1
      have hsb : s * (triOppBeta T.toTriFace4D j r : ℝ) = 1 :=
        one_div_mul_cancel (ne_of_gt hβ_pos)
      let pmid := (1 / 2 : ℝ) • px + (1 / 2 : ℝ) • pt
      have hpmidL : pmid ∈ L.toSet := L.convex_toSet hpxL hptL (by norm_num) (by norm_num) (by norm_num)
      have hpmid_x : DR L T.xRay pmid = 1 := by
        rw [DR_convex_comb L _ (by norm_num), hpx_x, hpt_x, hsb]; ring
      have hpmid_t : DR L T.tRay pmid = 1 := by
        rw [DR_convex_comb L _ (by norm_num), hpx_t, hpt_t, hsb]; ring
      refine ⟨Φ pmid, ⟨pmid, ⟨hpmidL, hpmid_x, hpmid_t⟩, rfl⟩, ?_⟩
      intro i hij
      dsimp only [Φ]
      by_cases hir : i = r
      · subst hir
        rw [DR_convex_comb L _ (by norm_num), hpx_yr, hpt_yr]
        have hYr_r : (1 : ℝ) ≤ (Y i : ℝ) := by exact_mod_cast hYr
        linarith
      · rw [DR_convex_comb L _ (by norm_num), hpx_yk i hij hir, hpt_yk i hij hir]
        have : (0 : ℝ) ≤ (Y i : ℝ) := by exact_mod_cast hY0 i
        linarith
  rcases hY_mem with ⟨pt, ⟨hptL, hptx, hptt⟩, hpty⟩
  exact ⟨pt, hptL, hptx, hptt, fun j => congrFun hpty j⟩

/-- Nontriviality of `sameMixGroup` (either `Split P Q z` or two labels are not equivalent). -/
lemma sameMixGroup_nontrivial_or_split {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (T : MarkedTri4D P Q)
    (L : SmoothPolytopeD F) (hL : L = P ∨ L = Q) :
    Split P Q z ∨ ∃ a b : Fin 3, ¬ sameMixGroup T.toTriFace4D L a b := by
  by_cases h11 : InP L (triPurePt T.toTriFace4D L 0 1 1)
  · right; refine ⟨0, 1, ?_⟩
    rintro (h | ⟨hm, _, _⟩)
    · contradiction
    · exact hm h11
  · rcases (marked_tri_missing_one_one hz T L hL 0 h11).2.2.2.2.2 with hsp | ⟨r, hβr⟩
    · exact Or.inl hsp
    · right
      have hr0 : r ≠ 0 := fun h => by subst h; simp at hβr
      refine ⟨0, r, fun hsame => ?_⟩
      have h0 := (triOppBeta_zero_iff_sameMixGroup hz T L hL 0 h11 r hr0).mpr hsame
      omega

/-- Stopping-group equivalence relation at `(x, t) = (2, 0)` on `{T.tRay = 0}`. -/
def sameAxisXGroup (T : TriFace4D F) (L : SmoothPolytopeD F) (j₁ j₂ : Fin 3) : Prop :=
  j₁ = j₂ ∨
    (L.edgeLength (T.baseCone j₁) (T.xIdx j₁) = 1 ∧
     L.edgeLength (T.baseCone j₂) (T.xIdx j₂) = 1 ∧
     oppRay F (T.baseCone j₁) (T.xIdx j₁) = oppRay F (T.baseCone j₂) (T.xIdx j₂))

lemma sameAxisXGroup_equiv (T : TriFace4D F) (L : SmoothPolytopeD F) :
    Equivalence (sameAxisXGroup T L) where
  refl _ := Or.inl rfl
  symm := by rintro a b (rfl | ⟨h1, h2, h3⟩); exact Or.inl rfl; exact Or.inr ⟨h2, h1, h3.symm⟩
  trans := by
    rintro a b c (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨h4, h5, h6⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h4, h5, h6⟩
    · exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h5, h3.trans h6⟩

/-- On `{T.tRay = 0}`, opposite facet expansion of `W_j = oppRay (baseCone j) (xIdx j)` for
    any `p ∈ {tRay = 0}`. -/
lemma D_oppX_on_t0 (T : TriFace4D F) (L : SmoothPolytopeD F) (j : Fin 3) (p : Fin 4 → ℤ)
    (ht0 : D L T.tRay p = 0) :
    D L (oppRay F (T.baseCone j) (T.xIdx j)) p
      = L.edgeLength (T.baseCone j) (T.xIdx j) - D L T.xRay p
        + ∑ r : Fin 3, triOppBeta T j r * D L (T.yRay r) p := by
  set W := oppRay F (T.baseCone j) (T.xIdx j)
  set r0 := j.succAbove 0
  set r1 := j.succAbove 1
  have hr0j : r0 ≠ j := (comp_fin3_other_two j).1
  have hr1j : r1 ≠ j := (comp_fin3_other_two j).2.1
  have hr01 : r0 ≠ r1 := (comp_fin3_other_two j).2.2
  rw [D_oppRay_eq L (T.baseCone j) (T.xIdx j) p, T.coneRays_xIdx j]
  have herase : Finset.univ.erase (T.xIdx j) = {T.tIdx j, T.yIdx j r0, T.yIdx j r1} := by
    ext l
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm j k = l := ⟨(T.basePerm j).symm l, Equiv.apply_symm_apply _ _⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
    · simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx, r0, r1]
    · simp [TriFace4D.xIdx, TriFace4D.tIdx]
    · have h2 : T.basePerm j 2 = T.yIdx j r0 := by simp [TriFace4D.yIdx, r0]
      rw [h2]; simp [T.yIdx_ne_xIdx j r0]
    · have h3 : T.basePerm j 3 = T.yIdx j r1 := by unfold TriFace4D.yIdx; rw [ite_eq_right hr01.symm]
      rw [h3]; simp [T.yIdx_ne_xIdx j r1]
  rw [herase, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [T.coneRays_tIdx j, ht0, mul_zero, zero_add, T.coneRays_yIdx j r0 hr0j,
      T.coneRays_yIdx j r1 hr1j, fin3_sum_split j]
    dsimp only [r0, r1]
    simp only [triOppBeta, ite_true, (comp_fin3_other_two j).1, (comp_fin3_other_two j).2.1, ite_false,
      zero_mul, zero_add]
  · simp [T.yIdx_ne_yIdx hr0j hr1j hr01]
  · simp [(T.yIdx_ne_tIdx j r0).symm, (T.yIdx_ne_tIdx j r1).symm]

/-- Properties of `triOppBeta` when `L.edgeLength (T.baseCone j) (T.xIdx j) = 1`, `1 ≤ T.b`,
    and `max_{t=0} x ≥ 2` on `L`. -/
lemma axis_x1_beta_props (T : TriFace4D F) (L : SmoothPolytopeD F) (hb : 1 ≤ T.b) (j : Fin 3)
    (hlen : L.edgeLength (T.baseCone j) (T.xIdx j) = 1)
    (hmax2 : ∃ σ : F.ConeIdx, (∃ l : Fin 4, F.coneRays σ l = T.tRay) ∧ 2 ≤ D L T.xRay (L.vertex σ)) :
    (∀ r : Fin 3, 0 ≤ triOppBeta T j r) ∧
    (∀ r : Fin 3, r ≠ j → (triOppBeta T j r = 0 ↔ sameAxisXGroup T L j r)) ∧
    (∃ r : Fin 3, r ≠ j ∧ 1 ≤ triOppBeta T j r) := by
  set W := oppRay F (T.baseCone j) (T.xIdx j)
  set β := triOppBeta T j
  have hβ_nn : ∀ r : Fin 3, 0 ≤ β r := by
    intro r
    by_cases hrj : r = j
    · subst hrj; simp [β]
    · obtain ⟨k, hkj, hkr⟩ : ∃ k : Fin 3, k ≠ j ∧ k ≠ r := by
        rcases fin3_exhaust j r with rfl | h | h
        · exact (hrj rfl).elim
        · exact ⟨j.succAbove 1, (comp_fin3_other_two j).2.1, h ▸ (comp_fin3_other_two j).2.2.symm⟩
        · exact ⟨j.succAbove 0, (comp_fin3_other_two j).1, h ▸ (comp_fin3_other_two j).2.2⟩
      let p1 := L.vertex (T.baseCone r) + F.edgeStep (T.baseCone r) (T.xIdx r)
      have hp1_inP : InP L p1 := InP.step L (T.baseCone r) (T.xIdx r)
      have hp1_x : D L T.xRay p1 = 1 := by
        dsimp only [p1]; rw [D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx r]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.xIdx r) (T.xIdx r)
        simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
      have hp1_t : D L T.tRay p1 = 0 := by
        dsimp only [p1]; rw [D_add, T.D_tRay_baseCone, ← T.coneRays_tIdx r]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.tIdx r) (T.xIdx r)
        simp only [ite_eq_right (T.xIdx_ne_tIdx r).symm] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
      have hp1_yi : ∀ i : Fin 3, i ≠ r → D L (T.yRay i) p1 = 0 := fun i hir => by
        dsimp only [p1]; rw [D_add, T.D_yRay_baseCone_ne L r i hir, ← T.coneRays_yIdx r i hir]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.yIdx r i) (T.xIdx r)
        simp only [ite_eq_right (T.yIdx_ne_xIdx r i)] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
      have hp1_yr : D L (T.yRay r) p1 = T.a L + T.b := by
        have hm := T.mass_sum L p1
        rw [hp1_x, hp1_t, fin3_sum_split r, hp1_yi _ (comp_fin3_other_two r).1, hp1_yi _ (comp_fin3_other_two r).2.1] at hm
        linarith
      have hW := D_oppX_on_t0 T L j p1 hp1_t
      rw [hlen, hp1_x, fin3_sum_split r, hp1_yi _ (comp_fin3_other_two r).1,
        hp1_yi _ (comp_fin3_other_two r).2.1, hp1_yr] at hW
      have hWnn := hp1_inP W
      have hpos : 1 ≤ T.a L + T.b := by linarith [T.a_pos L]
      nlinarith
  have hiff : ∀ r : Fin 3, r ≠ j → (β r = 0 ↔ sameAxisXGroup T L j r) := by
    intro r hrj
    constructor
    · intro hβ0
      dsimp only [β] at hβ0
      set τ := F.adj (T.baseCone r) (T.xIdx r)
      have hτ_t : D L T.tRay (L.vertex τ) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.tIdx r) (T.xIdx_ne_tIdx r).symm
        rw [← hm.trans (T.coneRays_tIdx r), D_tight]
      have hτ_yi : ∀ i : Fin 3, i ≠ r → D L (T.yRay i) (L.vertex τ) = 0 := fun i hir => by
        obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.yIdx r i) (T.yIdx_ne_xIdx r i)
        rw [← hm.trans (T.coneRays_yIdx r i hir), D_tight]
      have hτ_x : D L T.xRay (L.vertex τ) = L.edgeLength (T.baseCone r) (T.xIdx r) := by
        rw [L.vertex_adj_eq, D_add, T.D_xRay_baseCone, E_smul, ← T.coneRays_xIdx r]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.xIdx r) (T.xIdx r)
        simp only [ite_true] at he; change 0 - _ * intPairing _ _ = _; rw [he]; ring
      have hW_τ := D_oppX_on_t0 T L j (L.vertex τ) hτ_t
      rw [hlen, hτ_x, fin3_sum_split r, hτ_yi _ (comp_fin3_other_two r).1,
        hτ_yi _ (comp_fin3_other_two r).2.1, hβ0] at hW_τ
      have hW_τ_nn := InP.vert L τ W
      dsimp only [W] at hW_τ_nn
      have hlen_r_pos := L.edgeLength_pos (T.baseCone r) (T.xIdx r)
      have hlen_r : L.edgeLength (T.baseCone r) (T.xIdx r) = 1 := by omega
      have hW_τ0 : D L W (L.vertex τ) = 0 := by dsimp only [W]; omega
      have hW_base : D L W (L.vertex (T.baseCone r)) = 1 := by
        have hW := D_oppX_on_t0 T L j (L.vertex (T.baseCone r)) (T.D_tRay_baseCone L r)
        rw [hlen, T.D_xRay_baseCone, fin3_sum_split r, T.D_yRay_baseCone_ne L r _ (comp_fin3_other_two r).1,
          T.D_yRay_baseCone_ne L r _ (comp_fin3_other_two r).2.1, hβ0] at hW
        dsimp only [W]; omega
      have hopp_eq : W = oppRay F (T.baseCone r) (T.xIdx r) :=
        eq_oppRay_of_tight_adj (by omega) hW_τ0
      exact Or.inr ⟨hlen, hlen_r, hopp_eq⟩
    · rintro (heq | ⟨_, hlen_r, hopp_eq⟩)
      · exact (hrj heq.symm).elim
      · set τ := F.adj (T.baseCone r) (T.xIdx r)
        have hW0 : D L W (L.vertex τ) = 0 := by
          dsimp only [W]; rw [hopp_eq]; exact D_tight L τ (oppIdx F (T.baseCone r) (T.xIdx r))
        have hτ_t : D L T.tRay (L.vertex τ) = 0 := by
          obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.tIdx r) (T.xIdx_ne_tIdx r).symm
          rw [← hm.trans (T.coneRays_tIdx r), D_tight]
        have hτ_yi : ∀ i : Fin 3, i ≠ r → D L (T.yRay i) (L.vertex τ) = 0 := fun i hir => by
          obtain ⟨m, hm⟩ := F.adj_shares (T.baseCone r) (T.xIdx r) (T.yIdx r i) (T.yIdx_ne_xIdx r i)
          rw [← hm.trans (T.coneRays_yIdx r i hir), D_tight]
        have hτ_x : D L T.xRay (L.vertex τ) = 1 := by
          rw [L.vertex_adj_eq, hlen_r, one_smul, D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx r]
          have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.xIdx r) (T.xIdx r)
          simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
        have hτ_yr : D L (T.yRay r) (L.vertex τ) = T.a L + T.b := by
          have hm := T.mass_sum L (L.vertex τ)
          rw [hτ_x, hτ_t, fin3_sum_split r, hτ_yi _ (comp_fin3_other_two r).1,
            hτ_yi _ (comp_fin3_other_two r).2.1] at hm
          linarith
        have hW := D_oppX_on_t0 T L j (L.vertex τ) hτ_t
        rw [hW0, hlen, hτ_x, fin3_sum_split r, hτ_yi _ (comp_fin3_other_two r).1,
          hτ_yi _ (comp_fin3_other_two r).2.1, hτ_yr] at hW
        have hpos : 1 ≤ T.a L + T.b := by linarith [T.a_pos L]
        nlinarith
  have hex : ∃ r : Fin 3, r ≠ j ∧ 1 ≤ β r := by
    by_contra hnot
    push Not at hnot
    have hβ0 : ∀ r : Fin 3, β r = 0 := fun r => by
      by_cases hrj : r = j
      · subst hrj; simp [β]
      · have := hβ_nn r; have := hnot r hrj; omega
    obtain ⟨σ, ⟨l, hl⟩, hx2⟩ := hmax2
    have hσ_t : D L T.tRay (L.vertex σ) = 0 := by rw [← hl, D_tight]
    have hW := D_oppX_on_t0 T L j (L.vertex σ) hσ_t
    rw [hlen] at hW
    dsimp only [β] at hβ0
    have hsum0 : ∑ r : Fin 3, triOppBeta T j r * D L (T.yRay r) (L.vertex σ) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hβ0 r, zero_mul]
    rw [hsum0, add_zero] at hW
    have hWnn := InP.vert L σ W
    dsimp only [W] at hWnn
    omega
  exact ⟨hβ_nn, hiff, hex⟩

/-- **Reservation rule at `(x, t) = (2, 0)`** (Lemma `onestep` on `{t = 0}`, Sec. 4.2):
    When `1 ≤ T.b` and `max_{t=0} x ≥ 2` on `L`, any nonnegative integer mass vector `Y`
    summing to `a_L + 2*b` with `Y k₁ ≥ 1, Y k₂ ≥ 1` in different `sameAxisXGroup` classes
    occurs at `(2, 0)` in `L`. -/
lemma axis_x2_transfer (T : TriFace4D F) (L : SmoothPolytopeD F) (hb : 1 ≤ T.b)
    (hmax2 : ∃ σ : F.ConeIdx, (∃ l : Fin 4, F.coneRays σ l = T.tRay) ∧ 2 ≤ D L T.xRay (L.vertex σ))
    (Y : Fin 3 → ℤ) (hY0 : ∀ j, 0 ≤ Y j)
    (hYsum : ∑ j : Fin 3, Y j = T.a L + 2 * T.b)
    {k₁ k₂ : Fin 3} (hYk₁ : 1 ≤ Y k₁) (hYk₂ : 1 ≤ Y k₂)
    (hdiff : ¬ sameAxisXGroup T L k₁ k₂) :
    ∃ p : Fin 4 → ℤ, InP L p ∧ D L T.xRay p = 2 ∧ D L T.tRay p = 0 ∧
      ∀ j : Fin 3, D L (T.yRay j) p = Y j := by
  refine T.exists_int_of_real_slice L ?_
  let Φ : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun pt j => DR L (T.yRay j) pt
  let slice20 : Set (Fin 4 → ℝ) := {pt ∈ L.toSet | DR L T.xRay pt = 2 ∧ DR L T.tRay pt = 0}
  let S : Set (Fin 3 → ℝ) := Φ '' slice20
  have hslice_comp : IsCompact slice20 := by
    refine L.isCompact_toSet.of_isClosed_subset ?_ (fun _ h => h.1)
    exact L.isCompact_toSet.isClosed.inter
      ((isClosed_eq (continuous_DR L T.xRay) continuous_const).inter
       (isClosed_eq (continuous_DR L T.tRay) continuous_const))
  have hΦ_cont : Continuous Φ := continuous_pi fun j => continuous_DR L (T.yRay j)
  have hS_closed : IsClosed S := (hslice_comp.image hΦ_cont).isClosed
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨x, ⟨hxL, hxx, hxt⟩, rfl⟩ _ ⟨y, ⟨hyL, hyx, hyt⟩, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, ⟨L.convex_toSet hxL hyL ha hb hab, ?_, ?_⟩, ?_⟩
    · rw [DR_convex_comb L _ hab, hxx, hyx]; linarith
    · rw [DR_convex_comb L _ hab, hxt, hyt]; ring
    · ext j; simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact DR_convex_comb L (T.yRay j) hab x y
  have hS_sim : ∀ u ∈ S, (∀ j, 0 ≤ u j) ∧ ∑ j : Fin 3, u j = (T.a L : ℝ) + 2 * (T.b : ℝ) := by
    rintro _ ⟨pt, ⟨hptL, hptx, hptt⟩, rfl⟩
    refine ⟨fun j => mem_toSet_iff_DR.mp hptL _, ?_⟩
    have hm := T.mass_sum_real L pt
    rw [hptx, hptt, mul_zero, add_zero] at hm; linarith
  have hYsum_r : ∑ j : Fin 3, (Y j : ℝ) = (T.a L : ℝ) + 2 * (T.b : ℝ) := by
    have h : ((∑ j : Fin 3, Y j : ℤ) : ℝ) = ((T.a L + 2 * T.b : ℤ) : ℝ) := by exact_mod_cast hYsum
    simpa [Int.cast_sum] using h
  have hY_mem : (fun j => (Y j : ℝ)) ∈ S := by
    refine transfer_test hS_conv hS_closed hS_sim (fun j => (Y j : ℝ))
      (fun j => by exact_mod_cast hY0 j) hYsum_r ⟨k₁, by exact_mod_cast (by omega : (0 : ℤ) < Y k₁)⟩ ?_
    intro j _
    by_cases hlen2 : 2 ≤ L.edgeLength (T.baseCone j) (T.xIdx j)
    · let pt := toReal (L.vertex (T.baseCone j)) + (2 : ℝ) • toReal (F.edgeStep (T.baseCone j) (T.xIdx j))
      have hptL : pt ∈ L.toSet := edge_point_mem L (T.baseCone j) (T.xIdx j) (by norm_num) (by exact_mod_cast hlen2)
      have hpt_x : DR L T.xRay pt = 2 := by
        dsimp only [pt]; rw [DR_add_smul_int, ← T.coneRays_xIdx j, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
      have hpt_t : DR L T.tRay pt = 0 := by
        dsimp only [pt]; rw [DR_add_smul_int, ← T.coneRays_tIdx j, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep, ite_eq_right (T.xIdx_ne_tIdx j).symm]; simp
      refine ⟨Φ pt, ⟨pt, ⟨hptL, hpt_x, hpt_t⟩, rfl⟩, ?_⟩
      intro i hij
      dsimp only [Φ, pt]
      rw [DR_add_smul_int, ← T.coneRays_yIdx j i hij, DR_tight]
      dsimp only [E]; rw [F.intPairing_coneRay_edgeStep, ite_eq_right (T.yIdx_ne_xIdx j i)]
      simp; exact_mod_cast hY0 i
    · have hlen1 : L.edgeLength (T.baseCone j) (T.xIdx j) = 1 := by
        have := L.edgeLength_pos (T.baseCone j) (T.xIdx j); omega
      obtain ⟨hβnn, hiff, _⟩ := axis_x1_beta_props T L hb j hlen1 hmax2
      have heq := sameAxisXGroup_equiv T L
      have hex_r : ∃ r : Fin 3, r ≠ j ∧ 1 ≤ triOppBeta T j r ∧ 1 ≤ Y r := by
        by_cases h1 : sameAxisXGroup T L j k₁
        · have h2 : ¬ sameAxisXGroup T L j k₂ := fun h => hdiff (heq.trans (heq.symm h1) h)
          have hne : k₂ ≠ j := fun h => h2 (h ▸ heq.refl j)
          have hβne : triOppBeta T j k₂ ≠ 0 := fun h0 => h2 ((hiff k₂ hne).mp h0)
          have := hβnn k₂
          exact ⟨k₂, hne, by omega, hYk₂⟩
        · have hne : k₁ ≠ j := fun h => h1 (h ▸ heq.refl j)
          have hβne : triOppBeta T j k₁ ≠ 0 := fun h0 => h1 ((hiff k₁ hne).mp h0)
          have := hβnn k₁
          exact ⟨k₁, hne, by omega, hYk₁⟩
      obtain ⟨r, hrj, hβr, hYr⟩ := hex_r
      set W := oppRay F (T.baseCone j) (T.xIdx j)
      set τx := F.adj (T.baseCone j) (T.xIdx j)
      obtain ⟨mr, hmr⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j r) (T.yIdx_ne_xIdx j r)
      rw [T.coneRays_yIdx j r hrj] at hmr
      have hβ_pos : (0 : ℝ) < (triOppBeta T j r : ℝ) := by
        have h1 : (1 : ℝ) ≤ (triOppBeta T j r : ℝ) := by exact_mod_cast hβr
        linarith
      let s : ℝ := 1 / (triOppBeta T j r : ℝ)
      have hs0 : 0 ≤ s := div_nonneg zero_le_one (le_of_lt hβ_pos)
      have hs1 : s ≤ 1 := (div_le_one hβ_pos).mpr (by exact_mod_cast hβr)
      let pt := toReal (L.vertex τx) + s • toReal (F.edgeStep τx mr)
      have hptL : pt ∈ L.toSet :=
        edge_point_mem L τx mr hs0 (hs1.trans (by exact_mod_cast L.edgeLength_pos τx mr))
      have hpt_yr : DR L (T.yRay r) pt = s := by
        dsimp only [pt]; rw [DR_add_smul_int, ← hmr, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp
      have hpt_t : DR L T.tRay pt = 0 := by
        obtain ⟨mt, hmt⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
        rw [T.coneRays_tIdx j] at hmt
        have hne : mt ≠ mr := fun e => T.yRay_ne_tRay r (hmr.symm.trans (e ▸ hmt))
        dsimp only [pt]; rw [DR_add_smul_int, ← hmt, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
      have hpt_W : DR L W pt = 0 := by
        have hne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ mr := by
          intro e
          have h1 : W = T.yRay r := by unfold W oppRay; rw [e]; exact hmr
          exact oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j r)
            (by rw [T.coneRays_yIdx j r hrj, ← h1])
        dsimp only [pt, W, oppRay]; rw [DR_add_smul_int, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
      have hpt_yk : ∀ k : Fin 3, k ≠ j → k ≠ r → DR L (T.yRay k) pt = 0 := by
        intro k hkj hkr
        obtain ⟨mk, hmk⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j k) (T.yIdx_ne_xIdx j k)
        rw [T.coneRays_yIdx j k hkj] at hmk
        have hne : mk ≠ mr := fun e => hkr (T.yRay_injective (hmk.symm.trans (e ▸ hmr)))
        dsimp only [pt]; rw [DR_add_smul_int, ← hmk, DR_tight]
        dsimp only [E]; rw [F.intPairing_coneRay_edgeStep]; simp [hne]
      have hpt_x : DR L T.xRay pt = 2 := by
        -- Compute `E F T.xRay (F.edgeStep τx mr) = -triOppBeta T j r` via `D_oppX_on_t0` at `L.vertex τx + F.edgeStep τx mr`.
        let p1 := L.vertex τx + F.edgeStep τx mr
        have hp1_t : D L T.tRay p1 = 0 := by
          obtain ⟨mt, hmt⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
          rw [T.coneRays_tIdx j] at hmt
          have hne : mt ≠ mr := fun e => T.yRay_ne_tRay r (hmr.symm.trans (e ▸ hmt))
          dsimp only [p1]; rw [D_add, ← hmt, D_tight]
          have he := F.intPairing_coneRay_edgeStep τx mt mr
          simp only [ite_eq_right hne] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
        have hp1_W : D L W p1 = 0 := by
          have hne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ mr := by
            intro e
            have h1 : W = T.yRay r := by unfold W oppRay; rw [e]; exact hmr
            exact oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.yIdx j r)
              (by rw [T.coneRays_yIdx j r hrj, ← h1])
          dsimp only [p1, W, oppRay]; rw [D_add, D_tight]
          have he := F.intPairing_coneRay_edgeStep τx (oppIdx F (T.baseCone j) (T.xIdx j)) mr
          simp only [ite_eq_right hne] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
        have hp1_yr : D L (T.yRay r) p1 = 1 := by
          dsimp only [p1]; rw [D_add, ← hmr, D_tight]
          have he := F.intPairing_coneRay_edgeStep τx mr mr
          simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
        have hp1_yk : ∀ k : Fin 3, k ≠ j → k ≠ r → D L (T.yRay k) p1 = 0 := by
          intro k hkj hkr
          obtain ⟨mk, hmk⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j k) (T.yIdx_ne_xIdx j k)
          rw [T.coneRays_yIdx j k hkj] at hmk
          have hne : mk ≠ mr := fun e => hkr (T.yRay_injective (hmk.symm.trans (e ▸ hmr)))
          dsimp only [p1]; rw [D_add, ← hmk, D_tight]
          have he := F.intPairing_coneRay_edgeStep τx mk mr
          simp only [ite_eq_right hne] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
        have hp1_x : D L T.xRay p1 = 1 + triOppBeta T j r := by
          have hW := D_oppX_on_t0 T L j p1 hp1_t
          rw [hp1_W, hlen1] at hW
          have hsum : ∑ i : Fin 3, triOppBeta T j i * D L (T.yRay i) p1 = triOppBeta T j r := by
            have hterm : ∀ i : Fin 3, triOppBeta T j i * D L (T.yRay i) p1 = if i = r then triOppBeta T j r else 0 := by
              intro i; by_cases hij : i = j
              · subst hij; simp [hrj.symm]
              · by_cases hir : i = r
                · subst hir; simp [hp1_yr]
                · simp [hir, hp1_yk i hij hir]
            rw [Finset.sum_congr rfl fun i _ => hterm i]; simp
          rw [hsum] at hW; linarith
        have hτx_x : D L T.xRay (L.vertex τx) = 1 := by
          rw [L.vertex_adj_eq, hlen1, one_smul, D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx j]
          have he := F.intPairing_coneRay_edgeStep (T.baseCone j) (T.xIdx j) (T.xIdx j)
          simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
        have hEx : E F T.xRay (F.edgeStep τx mr) = -triOppBeta T j r := by
          dsimp only [p1] at hp1_x; rw [D_add, hτx_x] at hp1_x; linarith
        dsimp only [pt]
        rw [DR_add_smul_int, DR_toReal, hτx_x, hEx]
        push_cast
        have hmul : s * (triOppBeta T j r : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hβ_pos)
        linarith
      refine ⟨Φ pt, ⟨pt, ⟨hptL, hpt_x, hpt_t⟩, rfl⟩, ?_⟩
      intro i hij
      dsimp only [Φ]
      by_cases hir : i = r
      · subst hir; rw [hpt_yr]
        have hYr_r : (1 : ℝ) ≤ (Y i : ℝ) := by exact_mod_cast hYr
        linarith
      · rw [hpt_yk i hij hir]; exact_mod_cast hY0 i
  rcases hY_mem with ⟨pt, ⟨hptL, hptx, hptt⟩, hpty⟩
  exact ⟨pt, hptL, hptx, hptt, fun j => congrFun hpty j⟩

/-- **Small-max split for `(H_x, H_t) = (3, 1)`** (Sec. 4.2):
    If `1 ≤ T.b`, `0 ≤ T.c`, `(H_x, H_t) = (3, 1)`, and `max_{t=0} x = 1` on `P`,
    then `Split P Q z`. -/
lemma marked_tri_smallmax_x1_split {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (T : MarkedTri4D P Q) (hb : 1 ≤ T.b) (hc : 0 ≤ T.c)
    (hHx : D (P.add Q) T.xRay z = 3) (hHt : D (P.add Q) T.tRay z = 1)
    (hmax1 : ∀ σ : F.ConeIdx, (∃ l : Fin 4, F.coneRays σ l = T.tRay) →
      D P T.xRay (P.vertex σ) ≤ 1) :
    Split P Q z := by
  have hlen1 : ∀ j : Fin 3, P.edgeLength (T.baseCone j) (T.xIdx j) = 1 := fun j => by
    set τ := F.adj (T.baseCone j) (T.xIdx j)
    obtain ⟨mt, hmt⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
    have hle := hmax1 τ ⟨mt, hmt.trans (T.coneRays_tIdx j)⟩
    have hτx : D P T.xRay (P.vertex τ) = P.edgeLength (T.baseCone j) (T.xIdx j) := by
      rw [P.vertex_adj_eq, D_add, T.D_xRay_baseCone, E_smul, ← T.coneRays_xIdx j]
      have he := F.intPairing_coneRay_edgeStep (T.baseCone j) (T.xIdx j) (T.xIdx j)
      simp only [ite_true] at he; change 0 - _ * intPairing _ _ = _; rw [he]; ring
    have hpos := P.edgeLength_pos (T.baseCone j) (T.xIdx j)
    omega
  set W := oppRay F (T.baseCone 0) (T.xIdx 0)
  -- Show `triOppBeta T 0 r = 0` for all `r : Fin 3`.
  have hβ0 : ∀ r : Fin 3, triOppBeta T.toTriFace4D 0 r = 0 := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; simp
    · -- Nonnegative from `pure_x1` at `r`.
      have hβnn : 0 ≤ triOppBeta T.toTriFace4D 0 r := by
        let p1 := P.vertex (T.baseCone r) + F.edgeStep (T.baseCone r) (T.xIdx r)
        have hp1_inP : InP P p1 := InP.step P (T.baseCone r) (T.xIdx r)
        have hp1_x : D P T.xRay p1 = 1 := by
          dsimp only [p1]; rw [D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx r]
          have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.xIdx r) (T.xIdx r)
          simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
        have hp1_t : D P T.tRay p1 = 0 := by
          dsimp only [p1]; rw [D_add, T.D_tRay_baseCone, ← T.coneRays_tIdx r]
          have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.tIdx r) (T.xIdx r)
          simp only [ite_eq_right (T.xIdx_ne_tIdx r).symm] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
        have hp1_yi : ∀ i : Fin 3, i ≠ r → D P (T.yRay i) p1 = 0 := fun i hir => by
          dsimp only [p1]; rw [D_add, T.D_yRay_baseCone_ne P r i hir, ← T.coneRays_yIdx r i hir]
          have he := F.intPairing_coneRay_edgeStep (T.baseCone r) (T.yIdx r i) (T.xIdx r)
          simp only [ite_eq_right (T.yIdx_ne_xIdx r i)] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
        have hp1_yr : D P (T.yRay r) p1 = T.toTriFace4D.a P + T.b := by
          have hm := T.toTriFace4D.mass_sum P p1
          rw [hp1_x, hp1_t, fin3_sum_split r, hp1_yi _ (comp_fin3_other_two r).1, hp1_yi _ (comp_fin3_other_two r).2.1] at hm
          linarith
        have hW := D_oppX_on_t0 T.toTriFace4D P 0 p1 hp1_t
        rw [hlen1 0, hp1_x, fin3_sum_split r, hp1_yi _ (comp_fin3_other_two r).1,
          hp1_yi _ (comp_fin3_other_two r).2.1, hp1_yr] at hW
        have hWnn := hp1_inP W
        have hpos : 1 ≤ T.toTriFace4D.a P + T.b := by linarith [T.toTriFace4D.a_pos P]
        nlinarith
      -- Nonpositive because releasing `y_r` at `τ0 = F.adj (T.baseCone 0) (T.xIdx 0)` stays in `{t = 0}`!
      set τ0 := F.adj (T.baseCone 0) (T.xIdx 0)
      obtain ⟨mr, hmr⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 r) (T.yIdx_ne_xIdx 0 r)
      rw [T.coneRays_yIdx 0 r hr0] at hmr
      obtain ⟨mt, hmt⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.tIdx 0) (T.xIdx_ne_tIdx 0).symm
      rw [T.coneRays_tIdx 0] at hmt
      have hmt_ne : mt ≠ mr := fun e => T.yRay_ne_tRay r (hmr.symm.trans (e ▸ hmt))
      obtain ⟨mt', hmt'⟩ := F.adj_shares τ0 mr mt hmt_ne
      set ρ := F.adj τ0 mr
      have hρ_t : D P T.tRay (P.vertex ρ) = 0 := by rw [← hmt'.trans hmt, D_tight]
      have hρ_x_le : D P T.xRay (P.vertex ρ) ≤ 1 := hmax1 ρ ⟨mt', hmt'.trans hmt⟩
      have hρ_W : D P W (P.vertex ρ) = 0 := by
        have hne : oppIdx F (T.baseCone 0) (T.xIdx 0) ≠ mr := by
          intro e
          have h1 : W = T.yRay r := by unfold W oppRay; rw [e]; exact hmr
          exact oppRay_ne_coneRays F (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 r)
            (by rw [T.coneRays_yIdx 0 r hr0, ← h1])
        obtain ⟨mW, hmW⟩ := F.adj_shares τ0 mr (oppIdx F (T.baseCone 0) (T.xIdx 0)) hne
        dsimp only [W, oppRay]; rw [← hmW]; exact D_tight P ρ mW
      have hρ_yk : ∀ k : Fin 3, k ≠ 0 → k ≠ r → D P (T.yRay k) (P.vertex ρ) = 0 := fun k hk0 hkr => by
        obtain ⟨mk, hmk⟩ := F.adj_shares (T.baseCone 0) (T.xIdx 0) (T.yIdx 0 k) (T.yIdx_ne_xIdx 0 k)
        rw [T.coneRays_yIdx 0 k hk0] at hmk
        have hne : mk ≠ mr := fun e => hkr (T.yRay_injective (hmk.symm.trans (e ▸ hmr)))
        obtain ⟨mk', hmk'⟩ := F.adj_shares τ0 mr mk hne
        rw [← hmk'.trans hmk, D_tight]
      have hρ_yr : 1 ≤ D P (T.yRay r) (P.vertex ρ) := by
        rw [P.vertex_adj_eq τ0 mr, D_add, E_smul, ← hmr, D_tight]
        have he := F.intPairing_coneRay_edgeStep τ0 mr mr
        simp only [ite_true] at he
        have hpos := P.edgeLength_pos τ0 mr
        change 1 ≤ 0 - P.edgeLength τ0 mr * intPairing _ _; rw [he]; linarith
      have hW_ρ := D_oppX_on_t0 T.toTriFace4D P 0 (P.vertex ρ) hρ_t
      rw [hρ_W, hlen1 0] at hW_ρ
      have hsum : ∑ i : Fin 3, triOppBeta T.toTriFace4D 0 i * D P (T.yRay i) (P.vertex ρ)
          = triOppBeta T.toTriFace4D 0 r * D P (T.yRay r) (P.vertex ρ) := by
        have hterm : ∀ i : Fin 3, triOppBeta T.toTriFace4D 0 i * D P (T.yRay i) (P.vertex ρ)
            = if i = r then triOppBeta T.toTriFace4D 0 r * D P (T.yRay r) (P.vertex ρ) else 0 := by
          intro i; by_cases hi0 : i = 0
          · subst hi0; simp [Ne.symm hr0]
          · by_cases hir : i = r
            · subst hir; simp
            · simp [hir, hρ_yk i hi0 hir]
        rw [Finset.sum_congr rfl fun i _ => hterm i]; simp
      rw [hsum] at hW_ρ
      have hτ0_x : 1 ≤ D P T.xRay (P.vertex ρ) := by nlinarith
      nlinarith
  -- Expand `D P W q = 1 - x + p * t` globally!
  set p_sl : ℤ := -E F W (F.edgeStep (T.baseCone 0) (T.tIdx 0))
  have hW_glob : ∀ q : Fin 4 → ℤ, D P W q = 1 - D P T.xRay q + p_sl * D P T.tRay q := by
    intro q
    rw [D_oppRay_eq P (T.baseCone 0) (T.xIdx 0) q, hlen1 0, T.coneRays_xIdx 0]
    have herase : Finset.univ.erase (T.xIdx 0) = {T.tIdx 0, T.yIdx 0 1, T.yIdx 0 2} := by
      ext l
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, T.basePerm 0 k = l := ⟨(T.basePerm 0).symm l, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · simp [TriFace4D.xIdx, TriFace4D.tIdx, TriFace4D.yIdx]
      · simp [TriFace4D.xIdx, TriFace4D.tIdx]
      · have h2 : T.basePerm 0 2 = T.yIdx 0 1 := by simp [TriFace4D.yIdx]
        rw [h2]; simp [T.yIdx_ne_xIdx 0 1]
      · have h3 : T.basePerm 0 3 = T.yIdx 0 2 := by unfold TriFace4D.yIdx; simp
        rw [h3]; simp [T.yIdx_ne_xIdx 0 2]
    rw [herase, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have h1 : -E F W (F.edgeStep (T.baseCone 0) (T.yIdx 0 1)) = 0 := by
        have := hβ0 1; dsimp only [triOppBeta, W] at this ⊢; simpa using this
      have h2 : -E F W (F.edgeStep (T.baseCone 0) (T.yIdx 0 2)) = 0 := by
        have := hβ0 2; dsimp only [triOppBeta, W] at this ⊢; simpa using this
      rw [T.coneRays_tIdx 0, h1, h2]; dsimp only [p_sl, W]; ring
    · simp [T.yIdx_ne_yIdx (j := 0) (i₁ := 1) (i₂ := 2) (by decide) (by decide) (by decide)]
    · simp [(T.yIdx_ne_tIdx 0 1).symm, (T.yIdx_ne_tIdx 0 2).symm]
  -- If `p_sl ≤ 0`, then `x ≤ 1` globally → `TwoPlanes4D P T.xRay` → `Split P Q z`.
  by_cases hp : 1 ≤ p_sl
  · -- `p_sl ≥ 1`: every pure label `j` lifts to `(1 + p_sl, 1)`, hence interpolates to `(2, 1)`!
    have hpure21 : ∀ j : Fin 3, ∃ pt ∈ P.toSet,
        DR P T.xRay pt = 2 ∧ DR P T.tRay pt = 1 ∧
        ∀ i : Fin 3, i ≠ j → DR P (T.yRay i) pt = 0 := by
      intro j
      set τj := F.adj (T.baseCone j) (T.xIdx j)
      have hτj_x : D P T.xRay (P.vertex τj) = 1 := by
        rw [P.vertex_adj_eq, hlen1 j, one_smul, D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx j]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone j) (T.xIdx j) (T.xIdx j)
        simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
      have hτj_t : D P T.tRay (P.vertex τj) = 0 := by
        obtain ⟨mt, hmt⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
        rw [← hmt.trans (T.coneRays_tIdx j), D_tight]
      have hW_pos_j : 0 < D P W (P.vertex (T.baseCone j)) := by
        rw [hW_glob, T.D_xRay_baseCone, T.D_tRay_baseCone]; omega
      have hW_τj0 : D P W (P.vertex τj) = 0 := by rw [hW_glob, hτj_x, hτj_t]; ring
      have hopp_j : oppRay F (T.baseCone j) (T.xIdx j) = W :=
        (eq_oppRay_of_tight_adj hW_pos_j hW_τj0).symm
      obtain ⟨mt, hmt⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.tIdx j) (T.xIdx_ne_tIdx j).symm
      rw [T.coneRays_tIdx j] at hmt
      let q_hi := P.vertex τj + F.edgeStep τj mt
      have hqhi_inP : InP P q_hi := InP.step P τj mt
      have hqhi_t : D P T.tRay q_hi = 1 := by
        dsimp only [q_hi]; rw [D_add, ← hmt, D_tight]
        have he := F.intPairing_coneRay_edgeStep τj mt mt
        simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
      have hqhi_W : D P W q_hi = 0 := by
        have hne : oppIdx F (T.baseCone j) (T.xIdx j) ≠ mt := by
          intro e
          have h1 : oppRay F (T.baseCone j) (T.xIdx j) = T.tRay := by unfold oppRay; rw [e]; exact hmt
          exact oppRay_ne_coneRays F (T.baseCone j) (T.xIdx j) (T.tIdx j) (by rw [T.coneRays_tIdx j, ← h1])
        rw [← hopp_j]; dsimp only [q_hi, oppRay]; rw [D_add, D_tight]
        have he := F.intPairing_coneRay_edgeStep τj (oppIdx F (T.baseCone j) (T.xIdx j)) mt
        simp only [ite_eq_right hne] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
      have hqhi_x : D P T.xRay q_hi = 1 + p_sl := by
        have hW := hW_glob q_hi; rw [hqhi_W, hqhi_t] at hW; linarith
      have hqhi_yi : ∀ i : Fin 3, i ≠ j → D P (T.yRay i) q_hi = 0 := fun i hij => by
        obtain ⟨mi, hmi⟩ := F.adj_shares (T.baseCone j) (T.xIdx j) (T.yIdx j i) (T.yIdx_ne_xIdx j i)
        rw [T.coneRays_yIdx j i hij] at hmi
        have hne : mi ≠ mt := fun e => T.yRay_ne_tRay i (hmi.symm.trans (e ▸ hmt))
        dsimp only [q_hi]; rw [D_add, ← hmi, D_tight]
        have he := F.intPairing_coneRay_edgeStep τj mi mt
        simp only [ite_eq_right hne] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
      -- Pure `(0, 1)` on label `j`.
      let q_lo := P.vertex (T.baseCone j) + F.edgeStep (T.baseCone j) (T.tIdx j)
      have hqlo_inP : InP P q_lo := InP.step P (T.baseCone j) (T.tIdx j)
      have hqlo_x : D P T.xRay q_lo = 0 := by
        dsimp only [q_lo]; rw [D_add, T.D_xRay_baseCone, ← T.coneRays_xIdx j]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone j) (T.xIdx j) (T.tIdx j)
        simp only [ite_eq_right (T.xIdx_ne_tIdx j)] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
      have hqlo_t : D P T.tRay q_lo = 1 := by
        dsimp only [q_lo]; rw [D_add, T.D_tRay_baseCone, ← T.coneRays_tIdx j]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone j) (T.tIdx j) (T.tIdx j)
        simp only [ite_true] at he; change 0 - intPairing _ _ = 1; rw [he]; ring
      have hqlo_yi : ∀ i : Fin 3, i ≠ j → D P (T.yRay i) q_lo = 0 := fun i hij => by
        dsimp only [q_lo]; rw [D_add, T.D_yRay_baseCone_ne P j i hij, ← T.coneRays_yIdx j i hij]
        have he := F.intPairing_coneRay_edgeStep (T.baseCone j) (T.yIdx j i) (T.tIdx j)
        simp only [ite_eq_right (T.yIdx_ne_tIdx j i)] at he; change 0 - intPairing _ _ = 0; rw [he]; ring
      have hden_ge : (2 : ℝ) ≤ (1 + p_sl : ℤ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ 1 + p_sl)
      have hden_pos : (0 : ℝ) < ((1 + p_sl : ℤ) : ℝ) := by linarith
      let lam : ℝ := 2 / ((1 + p_sl : ℤ) : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg (by norm_num) (le_of_lt hden_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr hden_ge
      let pt := (1 - lam) • toReal q_lo + lam • toReal q_hi
      refine ⟨pt, P.convex_toSet (inP_iff.mp hqlo_inP) (inP_iff.mp hqhi_inP) (by linarith) hlam0 (by ring),
        ?_, ?_, ?_⟩
      · rw [DR_convex_comb P _ (by ring), DR_toReal, DR_toReal, hqlo_x, hqhi_x]
        simp only [Int.cast_zero, mul_zero, zero_add, lam]
        exact div_mul_cancel₀ _ (ne_of_gt hden_pos)
      · rw [DR_convex_comb P _ (by ring), DR_toReal, DR_toReal, hqlo_t, hqhi_t]; simp
      · intro i hij
        rw [DR_convex_comb P _ (by ring), DR_toReal, DR_toReal, hqlo_yi i hij, hqhi_yi i hij]; simp
    -- Split masses greedily between full `(2, 1)` on `P` and full `(1, 0)` on `Q`!
    let H : Fin 3 → ℤ := fun j => D (P.add Q) (T.yRay j) z
    have hH0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ H j := fun j _ => hz (T.yRay j)
    have hHsum : ∑ j : Fin 3, H j = (T.toTriFace4D.a P + 2 * T.b + T.c) + (T.toTriFace4D.a Q + T.b) := by
      have hm := T.toTriFace4D.mass_sum (P.add Q) z
      rw [T.toTriFace4D.a_add, hHx, hHt] at hm; dsimp only [H]; linarith
    have hMP0 : 0 ≤ T.toTriFace4D.a P + 2 * T.b + T.c := by linarith [T.toTriFace4D.a_pos P]
    have hMQ0 : 0 ≤ T.toTriFace4D.a Q + T.b := by linarith [T.toTriFace4D.a_pos Q]
    obtain ⟨yP, hyP_bd, hyP_sum⟩ :=
      greedy_int_alloc Finset.univ H hH0 (T.toTriFace4D.a P + 2 * T.b + T.c) hMP0 (by linarith)
    let yQ : Fin 3 → ℤ := fun j => H j - yP j
    have hyP0 : ∀ j, 0 ≤ yP j := fun j => (hyP_bd j (Finset.mem_univ j)).1
    have hyQ0 : ∀ j, 0 ≤ yQ j := fun j => by dsimp only [yQ]; linarith [(hyP_bd j (Finset.mem_univ j)).2]
    have hyQ_sum : ∑ j : Fin 3, yQ j = T.toTriFace4D.a Q + T.b := by
      dsimp only [yQ]; rw [Finset.sum_sub_distrib, hHsum, hyP_sum]; ring
    have htotP : (0 : ℝ) < (T.toTriFace4D.a P : ℝ) + (T.b : ℝ) * 2 + (T.c : ℝ) * 1 := by
      have : (1 : ℤ) ≤ T.toTriFace4D.a P + 2 * T.b + T.c := by linarith [T.toTriFace4D.a_pos P]
      have : (1 : ℝ) ≤ ((T.toTriFace4D.a P + 2 * T.b + T.c : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hyP_sum_r : ∑ j : Fin 3, (yP j : ℝ) = (T.toTriFace4D.a P : ℝ) + (T.b : ℝ) * 2 + (T.c : ℝ) * 1 := by
      have h : ((∑ j : Fin 3, yP j : ℤ) : ℝ) = ((T.toTriFace4D.a P + 2 * T.b + T.c : ℤ) : ℝ) := by
        exact_mod_cast hyP_sum
      simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h; linarith
    obtain ⟨p, hpP, hpx, hpt, hpy⟩ := T.toTriFace4D.exists_int_of_real_slice P (x := 2) (t := 1)
      (by simpa using (T.toTriFace4D.full_layer_of_pure_pts P htotP hpure21 (fun j => (yP j : ℝ))
        (fun j => by exact_mod_cast hyP0 j) hyP_sum_r))
    obtain ⟨q, hqQ, hqx, hqt, hqy⟩ := T.toTriFace4D.full_layer_x1 Q (by omega) yQ hyQ0 hyQ_sum
    refine ⟨p, q, hpP, hqQ, T.toTriFace4D.eq_of_slacks_eq (P.add Q) ?_ ?_ fun j => ?_⟩
    · rw [D_add_pt_comp, hpx, hqx, hHx]; norm_num
    · rw [D_add_pt_comp, hpt, hqt, hHt]; norm_num
    · rw [D_add_pt_comp, hpy j, hqy j]; dsimp only [yQ, H]; ring
  · refine two_planes_split_4d P Q P T.xRay (twoPlanes4D_of_thin T.xRay ?_) z hz
    rintro ⟨σ, hσ⟩
    have hW := hW_glob (P.vertex σ)
    have hWnn := InP.vert P σ W
    have htnn := InP.vert P σ T.tRay
    have hple : p_sl ≤ 0 := by omega
    nlinarith

/-- **Common-singleton `pairs` exception split** (Sec. 4.2):
    When `H_x + H_t = 4`, `H_i = 1`, `j, k` are in the same `sameMixGroup` on `P`, and
    `Q.edgeLength (T.baseCone j) (T.xIdx j) = 1`, interior slack forces `β ≥ 3`, and putting
    `(H_x, H_t, y_i = 1)` on `P` and `(0, 0, y_i = 0)` on `Q` splits `z`. -/
lemma marked_tri_pairs_exception_split {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (T : MarkedTri4D P Q) (hb : 0 ≤ T.b) (hc : 0 ≤ T.c)
    (hsum4 : D (P.add Q) T.xRay z + D (P.add Q) T.tRay z = 4)
    (i : Fin 3) (hHi : D (P.add Q) (T.yRay i) z = 1)
    (hP_same : sameMixGroup T.toTriFace4D P (i.succAbove 0) (i.succAbove 1))
    (hQ_len : Q.edgeLength (T.baseCone (i.succAbove 0)) (T.xIdx (i.succAbove 0)) = 1) :
    Split P Q z := by
  set j := i.succAbove 0
  set k := i.succAbove 1
  have hji : j ≠ i := (comp_fin3_other_two i).1
  have hki : k ≠ i := (comp_fin3_other_two i).2.1
  have hjk : j ≠ k := (comp_fin3_other_two i).2.2
  have hmiss_jk : ¬ InP P (triPurePt T.toTriFace4D P j 1 1) ∧
      ¬ InP P (triPurePt T.toTriFace4D P k 1 1) ∧
      oppRay F (T.baseCone j) (T.xIdx j) = oppRay F (T.baseCone k) (T.xIdx k) := by
    rcases hP_same with h | h
    · exact (hjk h).elim
    · exact h
  obtain ⟨hmiss_j, hmiss_k, hopp_jk⟩ := hmiss_jk
  obtain ⟨hlen_Px, _, _, hform_j, _, _⟩ := marked_tri_missing_one_one hz T P (Or.inl rfl) j hmiss_j
  obtain ⟨hlen_Pkx, _, _, hform_k, _, _⟩ := marked_tri_missing_one_one hz T P (Or.inl rfl) k hmiss_k
  have hβk0 : triOppBeta T.toTriFace4D j k = 0 :=
    (triOppBeta_zero_iff_sameMixGroup hz T P (Or.inl rfl) j hmiss_j k hjk.symm).mpr hP_same
  have hβj0 : triOppBeta T.toTriFace4D k j = 0 :=
    (triOppBeta_zero_iff_sameMixGroup hz T P (Or.inl rfl) k hmiss_k j hjk).mpr
      ((sameMixGroup_equiv T.toTriFace4D P).symm hP_same)
  set W := oppRay F (T.baseCone j) (T.xIdx j)
  set β := triOppBeta T.toTriFace4D j i
  have hβ_eq_k : triOppBeta T.toTriFace4D k i = β := by
    -- Evaluate `D P W` at `P.vertex (T.baseCone i)` using both `hform_j` and `hform_k`.
    have h1 := hform_j P (P.vertex (T.baseCone i))
    have h2 := hform_k P (P.vertex (T.baseCone i))
    rw [← hopp_jk] at h2
    rw [hlen_Px, T.D_xRay_baseCone, T.D_tRay_baseCone, fin3_sum_split i,
      T.D_yRay_baseCone_self, T.D_yRay_baseCone_ne P i j hji, T.D_yRay_baseCone_ne P i k hki] at h1
    rw [hlen_Pkx, T.D_xRay_baseCone, T.D_tRay_baseCone, fin3_sum_split i,
      T.D_yRay_baseCone_self, T.D_yRay_baseCone_ne P i j hji, T.D_yRay_baseCone_ne P i k hki] at h2
    have haP := T.toTriFace4D.a_pos P
    dsimp only [β]; nlinarith
  -- Compute `D (P.add Q) W z = β - 2`, hence `3 ≤ β`!
  have hβ3 : 3 ≤ β := by
    have hW := hform_j (P.add Q) z
    have hlen_add : (P.add Q).edgeLength (T.baseCone j) (T.xIdx j) = 2 := by
      simp only [SmoothPolytopeD.edgeLength, SmoothPolytopeD.add, intPairing_add_right]
      have hP1 : P.h (F.coneRays (T.baseCone j) (T.xIdx j)) -
          intPairing (F.ray (F.coneRays (T.baseCone j) (T.xIdx j))) (P.vertex (F.adj (T.baseCone j) (T.xIdx j))) = 1 :=
        hlen_Px
      have hQ1 : Q.h (F.coneRays (T.baseCone j) (T.xIdx j)) -
          intPairing (F.ray (F.coneRays (T.baseCone j) (T.xIdx j))) (Q.vertex (F.adj (T.baseCone j) (T.xIdx j))) = 1 :=
        hQ_len
      linarith
    rw [hlen_add, fin3_sum_split i, hHi, hβk0] at hW
    have hβj_self : triOppBeta T.toTriFace4D j j = 0 := triOppBeta_self _ j
    rw [hβj_self] at hW
    have hW1 := hpos W
    dsimp only [β] at hW ⊢
    linarith
  set Hx := D (P.add Q) T.xRay z
  set Ht := D (P.add Q) T.tRay z
  have hHx0 : 0 ≤ Hx := hz T.xRay
  have hHt0 : 0 ≤ Ht := hz T.tRay
  -- Helper: for `m ∈ {j, k}` (with other label `other`), construct `pt_m ∈ P.toSet` at `(Hx, Ht)`
  -- with `y_i = 1`, `y_other = 0`, `y_m = a_P + b*Hx + c*Ht - 1`.
  have hbuild : ∀ (m other : Fin 3), m ≠ i → other ≠ i → m ≠ other →
      ¬ InP P (triPurePt T.toTriFace4D P m 1 1) →
      triOppBeta T.toTriFace4D m i = β →
      ∃ pt ∈ P.toSet, DR P T.xRay pt = (Hx : ℝ) ∧ DR P T.tRay pt = (Ht : ℝ) ∧
        DR P (T.yRay i) pt = 1 ∧ DR P (T.yRay other) pt = 0 := by
    intro m other hmi hoi hmo hmiss_m hβm
    have hβm1 : 1 ≤ triOppBeta T.toTriFace4D m i := by omega
    obtain ⟨⟨px, hpxL, hpx_x, hpx_t, hpx_yi, hpx_yk⟩,
            ⟨pt, hptL, hpt_x, hpt_t, hpt_yi, hpt_yk⟩⟩ :=
      tri_release_endpoints hz T P (Or.inl rfl) hmiss_m hβm1 zero_le_one le_rfl
    -- Base point `(0, 0)` with `y_i = 1, y_other = 0, y_m = a_P - 1`.
    let y0 : Fin 3 → ℤ := fun r => if r = i then 1 else if r = m then T.toTriFace4D.a P - 1 else 0
    have hy0_nn : ∀ r : Fin 3, 0 ≤ y0 r := fun r => by
      dsimp only [y0]; split_ifs <;> linarith [T.toTriFace4D.a_pos P]
    have hy0_sum : ∑ r : Fin 3, y0 r = T.toTriFace4D.a P := by
      have h3 : ∑ r : Fin 3, y0 r = y0 i + y0 m + y0 other := by
        rw [fin3_sum_split i]
        rcases fin3_exhaust i m with h | hm0 | hm1
        · exact (hmi h).elim
        · have ho1 : other = i.succAbove 1 := by
            rcases fin3_exhaust i other with h | h | h
            · exact (hoi h).elim
            · exact (hmo (hm0.trans h.symm)).elim
            · exact h
          rw [hm0, ho1]
        · have ho0 : other = i.succAbove 0 := by
            rcases fin3_exhaust i other with h | h | h
            · exact (hoi h).elim
            · exact h
            · exact (hmo (hm1.trans h.symm)).elim
          rw [hm1, ho0]; ring
      rw [h3]; simp [y0, hmi, hoi, hmo.symm]
    obtain ⟨p0, hp0P, hp0_x, hp0_t, hp0_y⟩ := T.toTriFace4D.full_layer_zero P y0 hy0_nn hy0_sum
    have hden_ge : (4 : ℝ) ≤ (1 + (β : ℝ)) := by
      have : (3 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ3
      linarith
    have hden_pos : (0 : ℝ) < 1 + (β : ℝ) := by linarith
    have hden_ne : 1 + (β : ℝ) ≠ 0 := ne_of_gt hden_pos
    let lx : ℝ := (Hx : ℝ) / (1 + (β : ℝ))
    let lt : ℝ := (Ht : ℝ) / (1 + (β : ℝ))
    let l0 : ℝ := 1 - lx - lt
    have hlx0 : 0 ≤ lx := div_nonneg (by exact_mod_cast hHx0) (le_of_lt hden_pos)
    have hlt0 : 0 ≤ lt := div_nonneg (by exact_mod_cast hHt0) (le_of_lt hden_pos)
    have hl00 : 0 ≤ l0 := by
      dsimp only [l0, lx, lt]
      have hsum_r : (Hx : ℝ) + (Ht : ℝ) = 4 := by exact_mod_cast hsum4
      have hle : ((Hx : ℝ) + (Ht : ℝ)) / (1 + (β : ℝ)) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      rw [add_div] at hle; linarith
    let w : Fin 3 → ℝ := ![l0, lx, lt]
    let pts : Fin 3 → Fin 4 → ℝ := ![toReal p0, px, pt]
    have hw0 : ∀ a ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w a := fun a _ => by
      fin_cases a
      · exact hl00
      · exact hlx0
      · exact hlt0
    have hw1 : ∑ a : Fin 3, w a = 1 := by
      rw [Fin.sum_univ_three]; simp only [w, l0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hptsL : ∀ a ∈ (Finset.univ : Finset (Fin 3)), pts a ∈ P.toSet := fun a _ => by
      fin_cases a
      · exact inP_iff.mp hp0P
      · exact hpxL
      · exact hptL
    let qpt := ∑ a : Fin 3, w a • pts a
    refine ⟨qpt, P.convex_toSet.sum_mem hw0 hw1 hptsL, ?_, ?_, ?_, ?_⟩
    · dsimp only [qpt]; rw [DR_sum_convex Finset.univ P T.xRay w hw1, Fin.sum_univ_three]
      simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        DR_toReal, hp0_x, hpx_x, hpt_x, hβm, Int.cast_zero, mul_zero, zero_add, add_zero, one_mul]
      dsimp only [lx]; exact div_mul_cancel₀ _ hden_ne
    · dsimp only [qpt]; rw [DR_sum_convex Finset.univ P T.tRay w hw1, Fin.sum_univ_three]
      simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        DR_toReal, hp0_t, hpx_t, hpt_t, hβm, Int.cast_zero, mul_zero, zero_add, one_mul]
      dsimp only [lt]; exact div_mul_cancel₀ _ hden_ne
    · dsimp only [qpt]; rw [DR_sum_convex Finset.univ P (T.yRay i) w hw1, Fin.sum_univ_three]
      simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        DR_toReal, hp0_y i, y0, ite_true, hpx_yi, hpt_yi, Int.cast_one, mul_one, l0]
      ring
    · dsimp only [qpt]; rw [DR_sum_convex Finset.univ P (T.yRay other) w hw1, Fin.sum_univ_three]
      simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        DR_toReal, hp0_y other, y0, hoi, hmo.symm, ite_false,
        hpx_yk other hmo.symm hoi, hpt_yk other hmo.symm hoi, Int.cast_zero, mul_zero, add_zero]
  obtain ⟨pt_j, hptjL, hptj_x, hptj_t, hptj_yi, hptj_yk⟩ := hbuild j k hji hki hjk hmiss_j rfl
  obtain ⟨pt_k, hptkL, hptk_x, hptk_t, hptk_yi, hptk_yj⟩ := hbuild k j hki hji hjk.symm hmiss_k hβ_eq_k
  -- Split remaining target masses `(H_j, H_k)` between `P` (`M_P = a_P + b*Hx + c*Ht - 1`) and `Q` (`a_Q`).
  set Hj := D (P.add Q) (T.yRay j) z
  set Hk := D (P.add Q) (T.yRay k) z
  set MP := T.toTriFace4D.a P + T.b * Hx + T.c * Ht - 1
  have hHj0 : 0 ≤ Hj := hz (T.yRay j)
  have hHk0 : 0 ≤ Hk := hz (T.yRay k)
  have hMP0 : 0 ≤ MP := by dsimp only [MP]; nlinarith [T.toTriFace4D.a_pos P]
  have hHjk_sum : Hj + Hk = MP + T.toTriFace4D.a Q := by
    have hm := T.toTriFace4D.mass_sum (P.add Q) z
    rw [T.toTriFace4D.a_add, fin3_sum_split i, hHi] at hm
    dsimp only [Hj, Hk, MP, Hx, Ht]; linarith
  let yPj : ℤ := min Hj MP
  let yPk : ℤ := MP - yPj
  let yQj : ℤ := Hj - yPj
  let yQk : ℤ := Hk - yPk
  have hyPj0 : 0 ≤ yPj := le_min hHj0 hMP0
  have hyPk0 : 0 ≤ yPk := by dsimp only [yPk, yPj]; omega
  have hyQj0 : 0 ≤ yQj := by dsimp only [yQj, yPj]; omega
  have hyQk0 : 0 ≤ yQk := by dsimp only [yQk, yPk, yPj]; have := T.toTriFace4D.a_pos Q; omega
  -- Construct real point in `P.toSet` with `y_i = 1, y_j = yPj, y_k = yPk`.
  have hptP_ex : ∃ pt ∈ P.toSet, DR P T.xRay pt = (Hx : ℝ) ∧ DR P T.tRay pt = (Ht : ℝ) ∧
      ∀ r : Fin 3, DR P (T.yRay r) pt =
        ((if r = i then (1 : ℤ) else if r = j then yPj else yPk : ℤ) : ℝ) := by
    have hptj_yj : DR P (T.yRay j) pt_j = (MP : ℝ) := by
      have hm := T.toTriFace4D.mass_sum_real P pt_j
      rw [fin3_sum_split i, hptj_x, hptj_t, hptj_yi, hptj_yk] at hm
      dsimp only [MP]; push_cast; linarith
    have hptk_yk : DR P (T.yRay k) pt_k = (MP : ℝ) := by
      have hm := T.toTriFace4D.mass_sum_real P pt_k
      rw [fin3_sum_split i, hptk_x, hptk_t, hptk_yi, hptk_yj] at hm
      dsimp only [MP]; push_cast; linarith
    rcases hMP0.eq_or_lt with hMPzero | hMPpos
    · have hyPj0' : yPj = 0 := by omega
      have hyPk0' : yPk = 0 := by omega
      refine ⟨pt_j, hptjL, hptj_x, hptj_t, fun r => ?_⟩
      rcases fin3_exhaust i r with rfl | hr | hr
      · simp [hptj_yi]
      · have hrj : r = j := hr; subst hrj; simp [hji, hyPj0', hptj_yj, ← hMPzero]
      · have hrk : r = k := hr; subst hrk; simp [hki, hjk.symm, hyPk0', hptj_yk]
    · have hMPr : (0 : ℝ) < (MP : ℝ) := by exact_mod_cast hMPpos
      have hMPne : (MP : ℝ) ≠ 0 := ne_of_gt hMPr
      let lam : ℝ := (yPj : ℝ) / (MP : ℝ)
      have hlam0 : 0 ≤ lam := div_nonneg (by exact_mod_cast hyPj0) (le_of_lt hMPr)
      have hlam1 : 0 ≤ 1 - lam := by
        have : lam ≤ 1 := (div_le_one hMPr).mpr (by exact_mod_cast (by omega : yPj ≤ MP))
        linarith
      let pt := lam • pt_j + (1 - lam) • pt_k
      refine ⟨pt, P.convex_toSet hptjL hptkL hlam0 hlam1 (by ring),
        by rw [DR_convex_comb P _ (by ring), hptj_x, hptk_x]; ring,
        by rw [DR_convex_comb P _ (by ring), hptj_t, hptk_t]; ring, fun r => ?_⟩
      rcases fin3_exhaust i r with rfl | hr | hr
      · rw [DR_convex_comb P _ (by ring), hptj_yi, hptk_yi]; simp
      · have hrj : r = j := hr; subst hrj
        rw [DR_convex_comb P _ (by ring), hptj_yj, hptk_yj]
        simp only [hji, ite_false, ite_true, mul_zero, add_zero, lam]
        exact div_mul_cancel₀ _ hMPne
      · have hrk : r = k := hr; subst hrk
        rw [DR_convex_comb P _ (by ring), hptj_yk, hptk_yk]
        simp only [hki, hjk.symm, ite_false, mul_zero, zero_add, lam]
        have hyPk_r : (yPk : ℝ) = (MP : ℝ) - (yPj : ℝ) := by exact_mod_cast (rfl : yPk = MP - yPj)
        rw [hyPk_r]; field_simp [hMPne]
  obtain ⟨p, hpP, hpx, hpt, hpy⟩ := T.toTriFace4D.exists_int_of_real_slice P hptP_ex
  let yQ : Fin 3 → ℤ := fun r => if r = i then 0 else if r = j then yQj else yQk
  have hyQ0 : ∀ r : Fin 3, 0 ≤ yQ r := fun r => by dsimp only [yQ]; split_ifs <;> omega
  have hyQ_sum : ∑ r : Fin 3, yQ r = T.toTriFace4D.a Q := by
    rw [fin3_sum_split i]
    change yQ i + yQ j + yQ k = T.toTriFace4D.a Q
    simp only [yQ, ite_true, hji, hki, hjk.symm, ite_false]
    dsimp only [yQj, yQk, yPk]; linarith
  obtain ⟨q, hqQ, hqx, hqt, hqy⟩ := T.toTriFace4D.full_layer_zero Q yQ hyQ0 hyQ_sum
  refine ⟨p, q, hpP, hqQ, T.toTriFace4D.eq_of_slacks_eq (P.add Q) ?_ ?_ fun r => ?_⟩
  · rw [D_add_pt_comp, hpx, hqx, add_zero]
  · rw [D_add_pt_comp, hpt, hqt, add_zero]
  · rw [D_add_pt_comp, hpy r, hqy r]
    rcases fin3_exhaust i r with rfl | hr | hr
    · simp [yQ, hHi]
    · have hrj : r = j := hr; subst hrj
      change (if j = i then (1 : ℤ) else if j = j then yPj else yPk) + yQ j = Hj
      simp only [yQ, hji, ite_false, ite_true, yQj]; ring
    · have hrk : r = k := hr; subst hrk
      change (if k = i then (1 : ℤ) else if k = j then yPj else yPk) + yQ k = Hk
      simp only [yQ, hki, hjk.symm, ite_false, yQk]; ring

/-- **Reusable two-reservation combinatorics (via `disjoint_crossing_pairs`, Sec. 4.2):**
    Given positive integer target masses `H : Fin 3 → ℤ`, budgets `M_P, M_Q ≥ 2` with
    `∑ H = M_P + M_Q`, and two nontrivial equivalence relations `rP, rQ` on `Fin 3`,
    either we split `H = yP + yQ` integrally with a crossing pair on each side, OR there is
    a common singleton `i` with `H i = 1` and the other two labels equivalent in both `rP, rQ`. -/
lemma two_reservation_alloc (H : Fin 3 → ℤ) (hH1 : ∀ j : Fin 3, 1 ≤ H j)
    (MP MQ : ℤ) (hMP : 2 ≤ MP) (hMQ : 2 ≤ MQ)
    (hsum : ∑ j : Fin 3, H j = MP + MQ)
    (rP rQ : Fin 3 → Fin 3 → Prop)
    (heqP : Equivalence rP) (heqQ : Equivalence rQ)
    (hntP : ∃ a b : Fin 3, ¬ rP a b) (hntQ : ∃ a b : Fin 3, ¬ rQ a b) :
    (∃ yP yQ : Fin 3 → ℤ,
      (∀ j : Fin 3, 0 ≤ yP j ∧ 0 ≤ yQ j ∧ yP j + yQ j = H j) ∧
      (∑ j : Fin 3, yP j = MP) ∧ (∑ j : Fin 3, yQ j = MQ) ∧
      (∃ a b : Fin 3, 1 ≤ yP a ∧ 1 ≤ yP b ∧ ¬ rP a b) ∧
      (∃ c d : Fin 3, 1 ≤ yQ c ∧ 1 ≤ yQ d ∧ ¬ rQ c d)) ∨
    (∃ i : Fin 3, H i = 1 ∧ rP (i.succAbove 0) (i.succAbove 1) ∧ rQ (i.succAbove 0) (i.succAbove 1)) := by
  classical
  let α := Σ j : Fin 3, Fin (H j).toNat
  let S : Finset α := Finset.univ
  have hHnat : ∀ j : Fin 3, ((H j).toNat : ℤ) = H j := fun j => Int.toNat_of_nonneg (by linarith [hH1 j])
  have hHpos : ∀ j : Fin 3, 0 < (H j).toNat := fun j => by have := hH1 j; omega
  have hcard : 4 ≤ S.card := by
    have hceq : (S.card : ℤ) = ∑ j : Fin 3, H j := by
      simp only [S, α, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => hHnat j
    omega
  let R₁ : α → α → Prop := fun u v => rP u.1 v.1
  let R₂ : α → α → Prop := fun u v => rQ u.1 v.1
  have hR₁ : Equivalence R₁ :=
    ⟨fun u => heqP.refl u.1, fun h => heqP.symm h, fun h1 h2 => heqP.trans h1 h2⟩
  have hR₂ : Equivalence R₂ :=
    ⟨fun u => heqQ.refl u.1, fun h => heqQ.symm h, fun h1 h2 => heqQ.trans h1 h2⟩
  have hnt₁ : ∃ u ∈ S, ∃ v ∈ S, ¬ R₁ u v := by
    obtain ⟨a, b, hab⟩ := hntP
    exact ⟨⟨a, ⟨0, hHpos a⟩⟩, Finset.mem_univ _, ⟨b, ⟨0, hHpos b⟩⟩, Finset.mem_univ _, hab⟩
  have hnt₂ : ∃ u ∈ S, ∃ v ∈ S, ¬ R₂ u v := by
    obtain ⟨a, b, hab⟩ := hntQ
    exact ⟨⟨a, ⟨0, hHpos a⟩⟩, Finset.mem_univ _, ⟨b, ⟨0, hHpos b⟩⟩, Finset.mem_univ _, hab⟩
  rcases disjoint_crossing_pairs S hcard R₁ R₂ hR₁ hR₂ hnt₁ hnt₂ with
    ⟨a, _, b, _, c, _, d, _, hab, hac, had, hbc, hbd, hcd, hab1, hcd2⟩ |
    ⟨u, _, hux1, hxy1, hux2, hxy2⟩
  · left
    let resP : Fin 3 → ℤ := fun j => (if a.1 = j then 1 else 0) + (if b.1 = j then 1 else 0)
    let resQ : Fin 3 → ℤ := fun j => (if c.1 = j then 1 else 0) + (if d.1 = j then 1 else 0)
    have hresP_sum : ∑ j : Fin 3, resP j = 2 := by
      simp [resP, Finset.sum_add_distrib]
    have hresQ_sum : ∑ j : Fin 3, resQ j = 2 := by
      simp [resQ, Finset.sum_add_distrib]
    have hres_le : ∀ j : Fin 3, resP j + resQ j ≤ H j := by
      intro j
      let T4 : Finset α := {a, b, c, d}
      let Tj : Finset α := T4.filter fun x => x.1 = j
      have hcard_le : Tj.card ≤ (H j).toNat := by
        have hsub : Tj ⊆ Finset.univ.filter fun x : α => x.1 = j :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hfib : (Finset.univ.filter fun x : α => x.1 = j).card = (H j).toNat := by
          have hbij : (Finset.univ.filter fun x : α => x.1 = j)
              = Finset.univ.image (fun n : Fin (H j).toNat => (⟨j, n⟩ : α)) := by
            ext ⟨j', n⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro rfl; exact ⟨n, rfl⟩
            · rintro ⟨n', h⟩; exact (Sigma.mk.inj h).1.symm
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),
            Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_le_card hsub).trans_eq hfib
      have hTj_eq : (Tj.card : ℤ) = resP j + resQ j := by
        dsimp only [Tj, T4]
        rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
        have hnot_a : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
        have hnot_b : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
        have hnot_c : c ∉ ({d} : Finset α) := by simp [hcd]
        have hfa : a ∉ ({b, c, d} : Finset α).filter (fun x => x.1 = j) := fun h => hnot_a (Finset.mem_filter.mp h).1
        have hfb : b ∉ ({c, d} : Finset α).filter (fun x => x.1 = j) := fun h => hnot_b (Finset.mem_filter.mp h).1
        have hfc : c ∉ ({d} : Finset α).filter (fun x => x.1 = j) := fun h => hnot_c (Finset.mem_filter.mp h).1
        dsimp only [resP, resQ]
        split_ifs <;> simp_all [Finset.card_insert_of_notMem]
      have hle_z : (Tj.card : ℤ) ≤ ((H j).toNat : ℤ) := by exact_mod_cast hcard_le
      rw [hTj_eq, hHnat j] at hle_z
      exact hle_z
    let rem : Fin 3 → ℤ := fun j => H j - resP j - resQ j
    have hrem0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ rem j := fun j _ => by
      dsimp only [rem]; linarith [hres_le j]
    have hrem_sum : ∑ j : Fin 3, rem j = (MP - 2) + (MQ - 2) := by
      dsimp only [rem]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, hresP_sum, hresQ_sum]; ring
    obtain ⟨rP_v, hrP_bd, hrP_sum⟩ :=
      greedy_int_alloc Finset.univ rem hrem0 (MP - 2) (by omega) (by linarith)
    let yP : Fin 3 → ℤ := fun j => resP j + rP_v j
    let yQ : Fin 3 → ℤ := fun j => H j - yP j
    have hrP0 : ∀ j, 0 ≤ rP_v j := fun j => (hrP_bd j (Finset.mem_univ j)).1
    have hrPle : ∀ j, rP_v j ≤ rem j := fun j => (hrP_bd j (Finset.mem_univ j)).2
    have hresP0 : ∀ j, 0 ≤ resP j := fun j => by dsimp only [resP]; split_ifs <;> omega
    have hresQ0 : ∀ j, 0 ≤ resQ j := fun j => by dsimp only [resQ]; split_ifs <;> omega
    refine ⟨yP, yQ, fun j => ⟨by dsimp only [yP]; linarith [hresP0 j, hrP0 j],
      by dsimp only [yQ, yP]; have := hrPle j; dsimp only [rem] at this; linarith [hresQ0 j],
      by dsimp only [yQ]; ring⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only [yP]; rw [Finset.sum_add_distrib, hresP_sum, hrP_sum]; ring
    · dsimp only [yQ, yP]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, hresP_sum, hrP_sum]; ring
    · refine ⟨a.1, b.1, ?_, ?_, hab1⟩
      · dsimp only [yP, resP]; simp only [ite_true]; have := hrP0 a.1; split_ifs <;> omega
      · dsimp only [yP, resP]; simp only [ite_true]; have := hrP0 b.1; split_ifs <;> omega
    · refine ⟨c.1, d.1, ?_, ?_, hcd2⟩
      · dsimp only [yQ, yP]; have h1 := hrPle c.1; dsimp only [rem] at h1
        have h2 : 1 ≤ resQ c.1 := by dsimp only [resQ]; simp only [ite_true]; split_ifs <;> omega
        omega
      · dsimp only [yQ, yP]; have h1 := hrPle d.1; dsimp only [rem] at h1
        have h2 : 1 ≤ resQ d.1 := by dsimp only [resQ]; simp only [ite_true]; split_ifs <;> omega
        omega
  · right
    set i := u.1
    have hHi1 : H i = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (H i).toNat := by have := hH1 i; omega
      let n' : Fin (H i).toNat := if u.2.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let u' : α := ⟨i, n'⟩
      have hu'_ne : u' ≠ u := by
        intro h
        have h2 : n' = u.2 := eq_of_heq (Sigma.mk.inj h).2
        have hval := congrArg Fin.val h2
        dsimp only [n'] at hval
        split_ifs at hval with h0 <;> simp at hval <;> omega
      exact hux1 u' (Finset.mem_univ _) hu'_ne (heqP.refl i)
    let vj : α := ⟨i.succAbove 0, ⟨0, hHpos _⟩⟩
    let vk : α := ⟨i.succAbove 1, ⟨0, hHpos _⟩⟩
    have hvj_ne : vj ≠ u := fun h => (comp_fin3_other_two i).1 (Sigma.mk.inj h).1
    have hvk_ne : vk ≠ u := fun h => (comp_fin3_other_two i).2.1 (Sigma.mk.inj h).1
    exact ⟨i, hHi1, hxy1 vj (Finset.mem_univ _) vk (Finset.mem_univ _) hvj_ne hvk_ne,
      hxy2 vj (Finset.mem_univ _) vk (Finset.mem_univ _) hvj_ne hvk_ne⟩

/-- Helper for `(H_x, H_t) = (3, 1)` in Lemma `depth` (Triangle). -/
lemma marked_tri_depth_31_split {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (T : MarkedTri4D P Q)
    (hHx : D (P.add Q) T.xRay z = 3) (hHt : D (P.add Q) T.tRay z = 1) :
    Split P Q z := by
  obtain ⟨hb, hc⟩ := marked_tri_slopes_nonneg T
  by_cases hb0 : T.b = 0
  · exact marked_tri_incline_split_of_Ht_le_2 hz T hb0 (by omega)
  · have hb1 : 1 ≤ T.b := by omega
    by_cases hmaxP : ∃ σ : F.ConeIdx, (∃ l : Fin 4, F.coneRays σ l = T.tRay) ∧ 2 ≤ D P T.xRay (P.vertex σ)
    · by_cases hmaxQ : ∃ σ : F.ConeIdx, (∃ l : Fin 4, F.coneRays σ l = T.tRay) ∧ 2 ≤ D Q T.xRay (Q.vertex σ)
      · -- Try `(2, 0)` on `P` and `(1, 1)` on `Q`!
        rcases sameMixGroup_nontrivial_or_split hz T Q (Or.inr rfl) with hsp | hntQ
        · exact hsp
        · have hntP : ∃ a b : Fin 3, ¬ sameAxisXGroup T.toTriFace4D P a b := by
            by_cases hlen : 2 ≤ P.edgeLength (T.baseCone 0) (T.xIdx 0)
            · refine ⟨0, 1, ?_⟩; rintro (h | ⟨h1, _, _⟩); contradiction; omega
            · have hlen1 : P.edgeLength (T.baseCone 0) (T.xIdx 0) = 1 := by
                have := P.edgeLength_pos (T.baseCone 0) (T.xIdx 0); omega
              obtain ⟨_, hiff, ⟨r, hr0, hβr⟩⟩ := axis_x1_beta_props T.toTriFace4D P hb1 0 hlen1 hmaxP
              exact ⟨0, r, fun hs => by have := (hiff r hr0).mpr hs; omega⟩
          let H : Fin 3 → ℤ := fun j => D (P.add Q) (T.yRay j) z
          have hH1 : ∀ j, 1 ≤ H j := fun j => hpos (T.yRay j)
          set MP := T.toTriFace4D.a P + 2 * T.b
          set MQ := T.toTriFace4D.a Q + T.b + T.c
          have hMP : 2 ≤ MP := by linarith [T.toTriFace4D.a_pos P]
          have hMQ : 2 ≤ MQ := by linarith [T.toTriFace4D.a_pos Q]
          have hHsum : ∑ j : Fin 3, H j = MP + MQ := by
            have hm := T.toTriFace4D.mass_sum (P.add Q) z
            rw [T.toTriFace4D.a_add, hHx, hHt] at hm; dsimp only [H, MP, MQ]; linarith
          rcases two_reservation_alloc H hH1 MP MQ hMP hMQ hHsum
              (sameAxisXGroup T.toTriFace4D P) (sameMixGroup T.toTriFace4D Q)
              (sameAxisXGroup_equiv T.toTriFace4D P) (sameMixGroup_equiv T.toTriFace4D Q)
              hntP hntQ with
            ⟨yP, yQ, hbd, hsumP, hsumQ, ⟨a, b, haP, hbP, habP⟩, ⟨c, d, hcQ, hdQ, hcdQ⟩⟩ |
            ⟨i, hHi, hPsame, hQsame⟩
          · obtain ⟨p, hpP, hpx, hpt, hpy⟩ :=
              axis_x2_transfer T.toTriFace4D P hb1 hmaxP yP (fun j => (hbd j).1) hsumP haP hbP habP
            obtain ⟨q, hqQ, hqx, hqt, hqy⟩ :=
              mix_one_one_transfer hz T Q (Or.inr rfl) yQ (fun j => (hbd j).2.1) hsumQ hcQ hdQ hcdQ
            refine ⟨p, q, hpP, hqQ, T.toTriFace4D.eq_of_slacks_eq (P.add Q) ?_ ?_ fun j => ?_⟩
            · rw [D_add_pt_comp, hpx, hqx, hHx]; norm_num
            · rw [D_add_pt_comp, hpt, hqt, hHt]; norm_num
            · rw [D_add_pt_comp, hpy j, hqy j, (hbd j).2.2]
          · have hPlen : P.edgeLength (T.baseCone (i.succAbove 0)) (T.xIdx (i.succAbove 0)) = 1 := by
              rcases hPsame with h | ⟨h1, _, _⟩
              · exact ((comp_fin3_other_two i).2.2 h).elim
              · exact h1
            have hsp := marked_tri_pairs_exception_split (inP_add_comm_comp hz)
              (fun r => by rw [D_add_comm_comp]; exact hpos r)
              T.flip hb hc (by change D (Q.add P) T.xRay z + D (Q.add P) T.tRay z = 4
                               rw [D_add_comm_comp P Q T.xRay, D_add_comm_comp P Q T.tRay]; omega)
              i (by rw [D_add_comm_comp]; exact hHi) hQsame hPlen
            exact hsp.flip
      · push Not at hmaxQ
        have hsp := marked_tri_smallmax_x1_split (inP_add_comm_comp hz) T.flip hb1 hc
          (by change D (Q.add P) T.xRay z = 3; rw [D_add_comm_comp]; exact hHx)
          (by change D (Q.add P) T.tRay z = 1; rw [D_add_comm_comp]; exact hHt)
          (fun σ hσ => by have := hmaxQ σ hσ; change D Q T.xRay (Q.vertex σ) ≤ 1; omega)
        exact hsp.flip
    · push Not at hmaxP
      exact marked_tri_smallmax_x1_split hz T hb1 hc hHx hHt
        (fun σ hσ => by have := hmaxP σ hσ; omega)

/-- **Lemma `depth` (Triangle part, Sec. 4.2):**
    At any marked triangle `T` outside marked tetrahedra,
    either `Split P Q z` or `5 ≤ D (P.add Q) T.xRay z + D (P.add Q) T.tRay z`. -/
theorem marked_tri_depth_ge_five {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (T : MarkedTri4D P Q) :
    Split P Q z ∨ 5 ≤ D (P.add Q) T.xRay z + D (P.add Q) T.tRay z := by
  by_cases h5 : 5 ≤ D (P.add Q) T.xRay z + D (P.add Q) T.tRay z
  · exact Or.inr h5
  · left
    by_cases h0 : ∃ r : F.RayIdx, D (P.add Q) r z = 0
    · obtain ⟨r, hr⟩ := h0
      exact depth_zero_split_4d P Q r z hz hr
    · push Not at h0
      have hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z := fun r => by
        have := hz r; have := h0 r; omega
      rcases marked_tri_slopes_pos_or_split hz T with hsp | ⟨hb, hc, hbc⟩
      · exact hsp
      · set Hx := D (P.add Q) T.xRay z
        set Ht := D (P.add Q) T.tRay z
        have hHx1 : 1 ≤ Hx := hpos T.xRay
        have hHt1 : 1 ≤ Ht := hpos T.tRay
        let H : Fin 3 → ℤ := fun j => D (P.add Q) (T.yRay j) z
        have hH1 : ∀ j, 1 ≤ H j := fun j => hpos (T.yRay j)
        have hH0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ H j := fun j _ => hz (T.yRay j)
        -- Case split on `(Hx, Ht)` with `Hx ≥ 1, Ht ≥ 1, Hx + Ht ≤ 4`.
        by_cases h11 : Hx = 1 ∧ Ht = 1
        · -- `(1, 1) = (1, 0) + (0, 1)` (both full sections).
          dsimp only [Hx, Ht] at h11
          have hHsum : ∑ j : Fin 3, H j = (T.toTriFace4D.a P + T.b) + (T.toTriFace4D.a Q + T.c) := by
            have hm := T.toTriFace4D.mass_sum (P.add Q) z
            rw [T.toTriFace4D.a_add, h11.1, h11.2] at hm; dsimp only [H]; linarith
          have hMP0 : 0 ≤ T.toTriFace4D.a P + T.b := by linarith [T.toTriFace4D.a_pos P]
          have hMQ0 : 0 ≤ T.toTriFace4D.a Q + T.c := by linarith [T.toTriFace4D.a_pos Q]
          obtain ⟨yP, hyP_bd, hyP_sum⟩ :=
            greedy_int_alloc Finset.univ H hH0 (T.toTriFace4D.a P + T.b) hMP0 (by linarith)
          let yQ : Fin 3 → ℤ := fun j => H j - yP j
          have hyP0 : ∀ j, 0 ≤ yP j := fun j => (hyP_bd j (Finset.mem_univ j)).1
          have hyQ0 : ∀ j, 0 ≤ yQ j := fun j => by dsimp only [yQ]; linarith [(hyP_bd j (Finset.mem_univ j)).2]
          have hyQ_sum : ∑ j : Fin 3, yQ j = T.toTriFace4D.a Q + T.c := by
            dsimp only [yQ]; rw [Finset.sum_sub_distrib, hHsum, hyP_sum]; ring
          obtain ⟨p, hpP, hpx, hpt, hpy⟩ := T.toTriFace4D.full_layer_x1 P hb yP hyP0 hyP_sum
          obtain ⟨q, hqQ, hqx, hqt, hqy⟩ := T.toTriFace4D.full_layer_t1 Q hc yQ hyQ0 hyQ_sum
          refine ⟨p, q, hpP, hqQ, T.toTriFace4D.eq_of_slacks_eq (P.add Q) ?_ ?_ fun j => ?_⟩
          · rw [D_add_pt_comp, hpx, hqx, h11.1]; norm_num
          · rw [D_add_pt_comp, hpt, hqt, h11.2]; norm_num
          · rw [D_add_pt_comp, hpy j, hqy j]; dsimp only [yQ, H]; ring
        · by_cases h21 : Hx = 2 ∧ Ht = 1
          · -- `(2, 1) = (1, 0) + (1, 1)` (full on `P`, 1 reservation on `Q`).
            dsimp only [Hx, Ht] at h21
            rcases sameMixGroup_nontrivial_or_split hz T Q (Or.inr rfl) with hsp | ⟨k₁, k₂, hdiff⟩
            · exact hsp
            · have hk12 : k₁ ≠ k₂ := fun h => hdiff (h ▸ (sameMixGroup_equiv _ _).refl k₁)
              let res : Fin 3 → ℤ := fun j => if j = k₁ ∨ j = k₂ then 1 else 0
              have hres_sum : ∑ j : Fin 3, res j = 2 := by
                have : ∀ j : Fin 3, res j = (if j = k₁ then 1 else 0) + (if j = k₂ then 1 else 0) := fun j => by
                  dsimp only [res]; by_cases h1 : j = k₁
                  · subst h1; simp [hk12]
                  · by_cases h2 : j = k₂
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]; simp
              have hHsum : ∑ j : Fin 3, H j = (T.toTriFace4D.a P + T.b) + (T.toTriFace4D.a Q + T.b + T.c) := by
                have hm := T.toTriFace4D.mass_sum (P.add Q) z
                rw [T.toTriFace4D.a_add, h21.1, h21.2] at hm; dsimp only [H]; linarith
              let rem : Fin 3 → ℤ := fun j => H j - res j
              have hrem0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ rem j := fun j _ => by
                dsimp only [rem, res]; have := hH1 j; split_ifs <;> omega
              have hMQ2 : 2 ≤ T.toTriFace4D.a Q + T.b + T.c := by linarith [T.toTriFace4D.a_pos Q]
              have hMP0 : 0 ≤ T.toTriFace4D.a P + T.b := by linarith [T.toTriFace4D.a_pos P]
              have hrem_sum : ∑ j : Fin 3, rem j = (T.toTriFace4D.a P + T.b) + (T.toTriFace4D.a Q + T.b + T.c - 2) := by
                dsimp only [rem]; rw [Finset.sum_sub_distrib, hHsum, hres_sum]; ring
              obtain ⟨rQ, hrQ_bd, hrQ_sum⟩ :=
                greedy_int_alloc Finset.univ rem hrem0 (T.toTriFace4D.a Q + T.b + T.c - 2) (by omega) (by linarith)
              let yQ : Fin 3 → ℤ := fun j => res j + rQ j
              let yP : Fin 3 → ℤ := fun j => H j - yQ j
              have hrQ0 : ∀ j, 0 ≤ rQ j := fun j => (hrQ_bd j (Finset.mem_univ j)).1
              have hrQle : ∀ j, rQ j ≤ rem j := fun j => (hrQ_bd j (Finset.mem_univ j)).2
              have hyQ0 : ∀ j, 0 ≤ yQ j := fun j => by
                dsimp only [yQ, res]; have := hrQ0 j; split_ifs <;> omega
              have hyP0 : ∀ j, 0 ≤ yP j := fun j => by
                dsimp only [yP, yQ]; have := hrQle j; dsimp only [rem] at this; omega
              have hyQ_sum : ∑ j : Fin 3, yQ j = T.toTriFace4D.a Q + T.b + T.c := by
                dsimp only [yQ]; rw [Finset.sum_add_distrib, hres_sum, hrQ_sum]; ring
              have hyP_sum : ∑ j : Fin 3, yP j = T.toTriFace4D.a P + T.b := by
                dsimp only [yP]; rw [Finset.sum_sub_distrib, hHsum, hyQ_sum]; ring
              have hYk1 : 1 ≤ yQ k₁ := by dsimp only [yQ, res]; simp [hrQ0 k₁]
              have hYk2 : 1 ≤ yQ k₂ := by dsimp only [yQ, res]; simp [hrQ0 k₂]
              obtain ⟨p, hpP, hpx, hpt, hpy⟩ := T.toTriFace4D.full_layer_x1 P hb yP hyP0 hyP_sum
              obtain ⟨q, hqQ, hqx, hqt, hqy⟩ :=
                mix_one_one_transfer hz T Q (Or.inr rfl) yQ hyQ0 hyQ_sum hYk1 hYk2 hdiff
              refine ⟨p, q, hpP, hqQ, T.toTriFace4D.eq_of_slacks_eq (P.add Q) ?_ ?_ fun j => ?_⟩
              · rw [D_add_pt_comp, hpx, hqx, h21.1]; norm_num
              · rw [D_add_pt_comp, hpt, hqt, h21.2]; norm_num
              · rw [D_add_pt_comp, hpy j, hqy j]; dsimp only [yP, H]; ring
          · by_cases h12 : Hx = 1 ∧ Ht = 2
            · -- `(1, 2) = (0, 1) + (1, 1)` (full on `P`, 1 reservation on `Q`).
              dsimp only [Hx, Ht] at h12
              rcases sameMixGroup_nontrivial_or_split hz T Q (Or.inr rfl) with hsp | ⟨k₁, k₂, hdiff⟩
              · exact hsp
              · have hk12 : k₁ ≠ k₂ := fun h => hdiff (h ▸ (sameMixGroup_equiv _ _).refl k₁)
                let res : Fin 3 → ℤ := fun j => if j = k₁ ∨ j = k₂ then 1 else 0
                have hres_sum : ∑ j : Fin 3, res j = 2 := by
                  have : ∀ j : Fin 3, res j = (if j = k₁ then 1 else 0) + (if j = k₂ then 1 else 0) := fun j => by
                    dsimp only [res]; by_cases h1 : j = k₁
                    · subst h1; simp [hk12]
                    · by_cases h2 : j = k₂
                      · subst h2; simp [h1]
                      · simp [h1, h2]
                  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]; simp
                have hHsum : ∑ j : Fin 3, H j = (T.toTriFace4D.a P + T.c) + (T.toTriFace4D.a Q + T.b + T.c) := by
                  have hm := T.toTriFace4D.mass_sum (P.add Q) z
                  rw [T.toTriFace4D.a_add, h12.1, h12.2] at hm; dsimp only [H]; linarith
                let rem : Fin 3 → ℤ := fun j => H j - res j
                have hrem0 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ rem j := fun j _ => by
                  dsimp only [rem, res]; have := hH1 j; split_ifs <;> omega
                have hMQ2 : 2 ≤ T.toTriFace4D.a Q + T.b + T.c := by linarith [T.toTriFace4D.a_pos Q]
                have hMP0 : 0 ≤ T.toTriFace4D.a P + T.c := by linarith [T.toTriFace4D.a_pos P]
                have hrem_sum : ∑ j : Fin 3, rem j = (T.toTriFace4D.a P + T.c) + (T.toTriFace4D.a Q + T.b + T.c - 2) := by
                  dsimp only [rem]; rw [Finset.sum_sub_distrib, hHsum, hres_sum]; ring
                obtain ⟨rQ, hrQ_bd, hrQ_sum⟩ :=
                  greedy_int_alloc Finset.univ rem hrem0 (T.toTriFace4D.a Q + T.b + T.c - 2) (by omega) (by linarith)
                let yQ : Fin 3 → ℤ := fun j => res j + rQ j
                let yP : Fin 3 → ℤ := fun j => H j - yQ j
                have hrQ0 : ∀ j, 0 ≤ rQ j := fun j => (hrQ_bd j (Finset.mem_univ j)).1
                have hrQle : ∀ j, rQ j ≤ rem j := fun j => (hrQ_bd j (Finset.mem_univ j)).2
                have hyQ0 : ∀ j, 0 ≤ yQ j := fun j => by
                  dsimp only [yQ, res]; have := hrQ0 j; split_ifs <;> omega
                have hyP0 : ∀ j, 0 ≤ yP j := fun j => by
                  dsimp only [yP, yQ]; have := hrQle j; dsimp only [rem] at this; omega
                have hyQ_sum : ∑ j : Fin 3, yQ j = T.toTriFace4D.a Q + T.b + T.c := by
                  dsimp only [yQ]; rw [Finset.sum_add_distrib, hres_sum, hrQ_sum]; ring
                have hyP_sum : ∑ j : Fin 3, yP j = T.toTriFace4D.a P + T.c := by
                  dsimp only [yP]; rw [Finset.sum_sub_distrib, hHsum, hyQ_sum]; ring
                have hYk1 : 1 ≤ yQ k₁ := by dsimp only [yQ, res]; simp [hrQ0 k₁]
                have hYk2 : 1 ≤ yQ k₂ := by dsimp only [yQ, res]; simp [hrQ0 k₂]
                obtain ⟨p, hpP, hpx, hpt, hpy⟩ := T.toTriFace4D.full_layer_t1 P hc yP hyP0 hyP_sum
                obtain ⟨q, hqQ, hqx, hqt, hqy⟩ :=
                  mix_one_one_transfer hz T Q (Or.inr rfl) yQ hyQ0 hyQ_sum hYk1 hYk2 hdiff
                refine ⟨p, q, hpP, hqQ, T.toTriFace4D.eq_of_slacks_eq (P.add Q) ?_ ?_ fun j => ?_⟩
                · rw [D_add_pt_comp, hpx, hqx, h12.1]; norm_num
                · rw [D_add_pt_comp, hpt, hqt, h12.2]; norm_num
                · rw [D_add_pt_comp, hpy j, hqy j]; dsimp only [yP, H]; ring
            · by_cases h22 : Hx = 2 ∧ Ht = 2
              · -- `(2, 2) = (1, 1) + (1, 1)` via `two_reservation_alloc`!
                dsimp only [Hx, Ht] at h22
                rcases sameMixGroup_nontrivial_or_split hz T P (Or.inl rfl) with hsp | hntP
                · exact hsp
                · rcases sameMixGroup_nontrivial_or_split hz T Q (Or.inr rfl) with hsp | hntQ
                  · exact hsp
                  · set MP := T.toTriFace4D.a P + T.b + T.c
                    set MQ := T.toTriFace4D.a Q + T.b + T.c
                    have hMP : 2 ≤ MP := by linarith [T.toTriFace4D.a_pos P]
                    have hMQ : 2 ≤ MQ := by linarith [T.toTriFace4D.a_pos Q]
                    have hHsum : ∑ j : Fin 3, H j = MP + MQ := by
                      have hm := T.toTriFace4D.mass_sum (P.add Q) z
                      rw [T.toTriFace4D.a_add, h22.1, h22.2] at hm; dsimp only [H, MP, MQ]; linarith
                    rcases two_reservation_alloc H hH1 MP MQ hMP hMQ hHsum
                        (sameMixGroup T.toTriFace4D P) (sameMixGroup T.toTriFace4D Q)
                        (sameMixGroup_equiv T.toTriFace4D P) (sameMixGroup_equiv T.toTriFace4D Q)
                        hntP hntQ with
                      ⟨yP, yQ, hbd, hsumP, hsumQ, ⟨a, b, haP, hbP, habP⟩, ⟨c, d, hcQ, hdQ, hcdQ⟩⟩ |
                      ⟨i, hHi, hPsame, hQsame⟩
                    · obtain ⟨p, hpP, hpx, hpt, hpy⟩ :=
                        mix_one_one_transfer hz T P (Or.inl rfl) yP (fun j => (hbd j).1) hsumP haP hbP habP
                      obtain ⟨q, hqQ, hqx, hqt, hqy⟩ :=
                        mix_one_one_transfer hz T Q (Or.inr rfl) yQ (fun j => (hbd j).2.1) hsumQ hcQ hdQ hcdQ
                      refine ⟨p, q, hpP, hqQ, T.toTriFace4D.eq_of_slacks_eq (P.add Q) ?_ ?_ fun j => ?_⟩
                      · rw [D_add_pt_comp, hpx, hqx, h22.1]; norm_num
                      · rw [D_add_pt_comp, hpt, hqt, h22.2]; norm_num
                      · rw [D_add_pt_comp, hpy j, hqy j, (hbd j).2.2]
                    · have hQmiss : ¬ InP Q (triPurePt T.toTriFace4D Q (i.succAbove 0) 1 1) := by
                        rcases hQsame with h | ⟨hm, _, _⟩
                        · exact ((comp_fin3_other_two i).2.2 h).elim
                        · exact hm
                      have hQlen : Q.edgeLength (T.baseCone (i.succAbove 0)) (T.xIdx (i.succAbove 0)) = 1 :=
                        (marked_tri_missing_one_one hz T Q (Or.inr rfl) (i.succAbove 0) hQmiss).1
                      exact marked_tri_pairs_exception_split hz hpos T hb hc (by omega) i hHi hPsame hQlen
              · by_cases h31 : Hx = 3 ∧ Ht = 1
                · exact marked_tri_depth_31_split hz hpos T h31.1 h31.2
                · have h13 : Hx = 1 ∧ Ht = 3 := by omega
                  exact marked_tri_depth_31_split hz hpos T.swapXT h13.2 h13.1

end TriDepth

/-! ### 5. Section 8: Proposition `common` (Two Complementary Marked Triangles) -/

section ComplementaryMarks

variable {F : SmoothFanD 4}

/-- **Complementary marked triangles at a vertex `σ`** (Section 8, Eq. `(eqmeet)`):
    Two marked triangular 2-faces outside marked tetrahedra meeting at maximal cone `σ`
    with complementary edge pairs `(x₁, x₂) = (π 0, π 1)` and `(y₁, y₂) = (π 2, π 3)`,
    opposite facets `U = oppRay(σ, y₁) = oppRay(σ, y₂)` and `V = oppRay(σ, x₁) = oppRay(σ, x₂)`,
    and ray relations
    `U + y₁ + y₂ = b₁ x₁ + b₂ x₂`, `V + x₁ + x₂ = d₁ y₁ + d₂ y₂`. -/
structure ComplementaryMarks4D {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) (σ : F.ConeIdx) where
  π : Fin 4 ≃ Fin 4
  URay : F.RayIdx
  VRay : F.RayIdx
  b₁ : ℤ
  b₂ : ℤ
  d₁ : ℤ
  d₂ : ℤ
  ray_sum_U : F.ray URay + F.ray (F.coneRays σ (π 2)) + F.ray (F.coneRays σ (π 3))
    = b₁ • F.ray (F.coneRays σ (π 0)) + b₂ • F.ray (F.coneRays σ (π 1))
  ray_sum_V : F.ray VRay + F.ray (F.coneRays σ (π 0)) + F.ray (F.coneRays σ (π 1))
    = d₁ • F.ray (F.coneRays σ (π 2)) + d₂ • F.ray (F.coneRays σ (π 3))
  opp_y₁ : oppRay F σ (π 2) = URay
  opp_y₂ : oppRay F σ (π 3) = URay
  opp_x₁ : oppRay F σ (π 0) = VRay
  opp_x₂ : oppRay F σ (π 1) = VRay
  marked_U : P.edgeLength σ (π 2) = 1 ∨ Q.edgeLength σ (π 2) = 1
  marked_V : P.edgeLength σ (π 0) = 1 ∨ Q.edgeLength σ (π 0) = 1
  outside_tet_U : ∀ (S : SimplexFacet F), (S.a P = 1 ∨ S.a Q = 1) →
    ∀ τ ∈ ({σ, F.adj σ (π 2), F.adj σ (π 3)} : Finset F.ConeIdx),
      ∀ l : Fin 4, F.coneRays τ l ≠ S.xRay
  outside_tet_V : ∀ (S : SimplexFacet F), (S.a P = 1 ∨ S.a Q = 1) →
    ∀ τ ∈ ({σ, F.adj σ (π 0), F.adj σ (π 1)} : Finset F.ConeIdx),
      ∀ l : Fin 4, F.coneRays τ l ≠ S.xRay

namespace ComplementaryMarks4D

variable {P Q : SmoothPolytopeD F} {σ : F.ConeIdx} (C : ComplementaryMarks4D P Q σ)

def x₁Ray : F.RayIdx := F.coneRays σ (C.π 0)
def x₂Ray : F.RayIdx := F.coneRays σ (C.π 1)
def y₁Ray : F.RayIdx := F.coneRays σ (C.π 2)
def y₂Ray : F.RayIdx := F.coneRays σ (C.π 3)

def A (L : SmoothPolytopeD F) : ℤ := L.edgeLength σ (C.π 2)
def B (L : SmoothPolytopeD F) : ℤ := L.edgeLength σ (C.π 0)

def pt (L : SmoothPolytopeD F) (a0 a1 a2 a3 : ℤ) : Fin 4 → ℤ :=
  chartPt L σ (fun j => ![a0, a1, a2, a3] (C.π.symm j))

def ptR (L : SmoothPolytopeD F) (a0 a1 a2 a3 : ℝ) : Fin 4 → ℝ :=
  chartPtR L σ (fun j => ![a0, a1, a2, a3] (C.π.symm j))

lemma A_pos (L : SmoothPolytopeD F) : 1 ≤ C.A L := L.edgeLength_pos σ (C.π 2)
lemma B_pos (L : SmoothPolytopeD F) : 1 ≤ C.B L := L.edgeLength_pos σ (C.π 0)

lemma coneRay_ne_of_ne {i j : Fin 4} (h : i ≠ j) : F.coneRays σ (C.π i) ≠ F.coneRays σ (C.π j) :=
  fun heq => h (C.π.injective (F.coneRays_injective σ heq))

lemma x₁_ne_x₂ : C.x₁Ray ≠ C.x₂Ray := C.coneRay_ne_of_ne (by decide)
lemma x₁_ne_y₁ : C.x₁Ray ≠ C.y₁Ray := C.coneRay_ne_of_ne (by decide)
lemma x₁_ne_y₂ : C.x₁Ray ≠ C.y₂Ray := C.coneRay_ne_of_ne (by decide)
lemma x₂_ne_y₁ : C.x₂Ray ≠ C.y₁Ray := C.coneRay_ne_of_ne (by decide)
lemma x₂_ne_y₂ : C.x₂Ray ≠ C.y₂Ray := C.coneRay_ne_of_ne (by decide)
lemma y₁_ne_y₂ : C.y₁Ray ≠ C.y₂Ray := C.coneRay_ne_of_ne (by decide)

lemma U_ne_coneRay (l : Fin 4) : C.URay ≠ F.coneRays σ l := by
  rw [← C.opp_y₁]; exact (oppRay_ne_coneRays F σ (C.π 2) l).symm

lemma V_ne_coneRay (l : Fin 4) : C.VRay ≠ F.coneRays σ l := by
  rw [← C.opp_x₁]; exact (oppRay_ne_coneRays F σ (C.π 0) l).symm

lemma edgeLength_y₂_eq_A (L : SmoothPolytopeD F) : L.edgeLength σ (C.π 3) = C.A L := by
  have h2 := D_oppRay_eq_edgeLength L σ (C.π 2)
  have h3 := D_oppRay_eq_edgeLength L σ (C.π 3)
  rw [C.opp_y₁] at h2; rw [C.opp_y₂] at h3
  unfold A; omega

lemma edgeLength_x₂_eq_B (L : SmoothPolytopeD F) : L.edgeLength σ (C.π 1) = C.B L := by
  have h0 := D_oppRay_eq_edgeLength L σ (C.π 0)
  have h1 := D_oppRay_eq_edgeLength L σ (C.π 1)
  rw [C.opp_x₁] at h0; rw [C.opp_x₂] at h1
  unfold B; omega

lemma D_U (L : SmoothPolytopeD F) (q : Fin 4 → ℤ) :
    D L C.URay q = C.A L - D L C.y₁Ray q - D L C.y₂Ray q + C.b₁ * D L C.x₁Ray q + C.b₂ * D L C.x₂Ray q := by
  have hpair : ∀ p : Fin 4 → ℤ,
      D L C.URay p + D L C.y₁Ray p + D L C.y₂Ray p - C.b₁ * D L C.x₁Ray p - C.b₂ * D L C.x₂Ray p
        = L.h C.URay + L.h C.y₁Ray + L.h C.y₂Ray - C.b₁ * L.h C.x₁Ray - C.b₂ * L.h C.x₂Ray := by
    intro p
    have hr := congrArg (fun v => intPairing v p) C.ray_sum_U
    simp only [intPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hr
    unfold D intPairing x₁Ray x₂Ray y₁Ray y₂Ray
    linarith
  have hq := hpair q
  have hv := hpair (L.vertex σ)
  have hU_v : D L C.URay (L.vertex σ) = C.A L := by
    rw [← C.opp_y₁]; exact D_oppRay_eq_edgeLength L σ (C.π 2)
  have hx1_v : D L C.x₁Ray (L.vertex σ) = 0 := D_tight L σ (C.π 0)
  have hx2_v : D L C.x₂Ray (L.vertex σ) = 0 := D_tight L σ (C.π 1)
  have hy1_v : D L C.y₁Ray (L.vertex σ) = 0 := D_tight L σ (C.π 2)
  have hy2_v : D L C.y₂Ray (L.vertex σ) = 0 := D_tight L σ (C.π 3)
  rw [hU_v, hx1_v, hx2_v, hy1_v, hy2_v] at hv
  linarith

lemma D_V (L : SmoothPolytopeD F) (q : Fin 4 → ℤ) :
    D L C.VRay q = C.B L - D L C.x₁Ray q - D L C.x₂Ray q + C.d₁ * D L C.y₁Ray q + C.d₂ * D L C.y₂Ray q := by
  have hpair : ∀ p : Fin 4 → ℤ,
      D L C.VRay p + D L C.x₁Ray p + D L C.x₂Ray p - C.d₁ * D L C.y₁Ray p - C.d₂ * D L C.y₂Ray p
        = L.h C.VRay + L.h C.x₁Ray + L.h C.x₂Ray - C.d₁ * L.h C.y₁Ray - C.d₂ * L.h C.y₂Ray := by
    intro p
    have hr := congrArg (fun v => intPairing v p) C.ray_sum_V
    simp only [intPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hr
    unfold D intPairing x₁Ray x₂Ray y₁Ray y₂Ray
    linarith
  have hq := hpair q
  have hv := hpair (L.vertex σ)
  have hV_v : D L C.VRay (L.vertex σ) = C.B L := by
    rw [← C.opp_x₁]; exact D_oppRay_eq_edgeLength L σ (C.π 0)
  have hx1_v : D L C.x₁Ray (L.vertex σ) = 0 := D_tight L σ (C.π 0)
  have hx2_v : D L C.x₂Ray (L.vertex σ) = 0 := D_tight L σ (C.π 1)
  have hy1_v : D L C.y₁Ray (L.vertex σ) = 0 := D_tight L σ (C.π 2)
  have hy2_v : D L C.y₂Ray (L.vertex σ) = 0 := D_tight L σ (C.π 3)
  rw [hV_v, hx1_v, hx2_v, hy1_v, hy2_v] at hv
  linarith

lemma A_add (P₁ Q₁ : SmoothPolytopeD F) : C.A (P₁.add Q₁) = C.A P₁ + C.A Q₁ := by
  have h := D_oppRay_eq_edgeLength (P₁.add Q₁) σ (C.π 2)
  have hv : (P₁.add Q₁).vertex σ = P₁.vertex σ + Q₁.vertex σ := rfl
  rw [hv, D_add_pt_comp, D_oppRay_eq_edgeLength, D_oppRay_eq_edgeLength] at h
  exact h.symm

lemma B_add (P₁ Q₁ : SmoothPolytopeD F) : C.B (P₁.add Q₁) = C.B P₁ + C.B Q₁ := by
  have h := D_oppRay_eq_edgeLength (P₁.add Q₁) σ (C.π 0)
  have hv : (P₁.add Q₁).vertex σ = P₁.vertex σ + Q₁.vertex σ := rfl
  rw [hv, D_add_pt_comp, D_oppRay_eq_edgeLength, D_oppRay_eq_edgeLength] at h
  exact h.symm

lemma E_U_x₁ : -E F C.URay (F.edgeStep σ (C.π 0)) = C.b₁ := by
  let p1 := P.vertex σ + F.edgeStep σ (C.π 0)
  have hp1 : ∀ k : Fin 4, D P (F.coneRays σ (C.π k)) p1 = if k = 0 then 1 else 0 := fun k => by
    dsimp only [p1]; rw [D_add, D_tight]
    change 0 - intPairing (F.ray (F.coneRays σ (C.π k))) (F.edgeStep σ (C.π 0)) = _
    rw [F.intPairing_coneRay_edgeStep]
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : C.π k ≠ C.π 0 := fun h => hk (C.π.injective h)
      simp [hk, hne]
  have h1 := C.D_U P p1
  have h2 : D P C.URay p1 = C.A P - E F C.URay (F.edgeStep σ (C.π 0)) := by
    dsimp only [p1]; rw [D_add, ← C.opp_y₁, D_oppRay_eq_edgeLength]; rfl
  have hx1 : D P C.x₁Ray p1 = 1 := by simpa [x₁Ray] using hp1 0
  have hx2 : D P C.x₂Ray p1 = 0 := by simpa [x₂Ray] using hp1 1
  have hy1 : D P C.y₁Ray p1 = 0 := by simpa [y₁Ray] using hp1 2
  have hy2 : D P C.y₂Ray p1 = 0 := by simpa [y₂Ray] using hp1 3
  rw [h2, hx1, hx2, hy1, hy2] at h1; linarith

lemma E_U_x₂ : -E F C.URay (F.edgeStep σ (C.π 1)) = C.b₂ := by
  let p1 := P.vertex σ + F.edgeStep σ (C.π 1)
  have hp1 : ∀ k : Fin 4, D P (F.coneRays σ (C.π k)) p1 = if k = 1 then 1 else 0 := fun k => by
    dsimp only [p1]; rw [D_add, D_tight]
    change 0 - intPairing (F.ray (F.coneRays σ (C.π k))) (F.edgeStep σ (C.π 1)) = _
    rw [F.intPairing_coneRay_edgeStep]
    by_cases hk : k = 1
    · subst hk; simp
    · have hne : C.π k ≠ C.π 1 := fun h => hk (C.π.injective h)
      simp [hk, hne]
  have h1 := C.D_U P p1
  have h2 : D P C.URay p1 = C.A P - E F C.URay (F.edgeStep σ (C.π 1)) := by
    dsimp only [p1]; rw [D_add, ← C.opp_y₁, D_oppRay_eq_edgeLength]; rfl
  have hx1 : D P C.x₁Ray p1 = 0 := by simpa [x₁Ray] using hp1 0
  have hx2 : D P C.x₂Ray p1 = 1 := by simpa [x₂Ray] using hp1 1
  have hy1 : D P C.y₁Ray p1 = 0 := by simpa [y₁Ray] using hp1 2
  have hy2 : D P C.y₂Ray p1 = 0 := by simpa [y₂Ray] using hp1 3
  rw [h2, hx1, hx2, hy1, hy2] at h1; linarith

lemma E_V_y₁ : -E F C.VRay (F.edgeStep σ (C.π 2)) = C.d₁ := by
  let p1 := P.vertex σ + F.edgeStep σ (C.π 2)
  have hp1 : ∀ k : Fin 4, D P (F.coneRays σ (C.π k)) p1 = if k = 2 then 1 else 0 := fun k => by
    dsimp only [p1]; rw [D_add, D_tight]
    change 0 - intPairing (F.ray (F.coneRays σ (C.π k))) (F.edgeStep σ (C.π 2)) = _
    rw [F.intPairing_coneRay_edgeStep]
    by_cases hk : k = 2
    · subst hk; simp
    · have hne : C.π k ≠ C.π 2 := fun h => hk (C.π.injective h)
      simp [hk, hne]
  have h1 := C.D_V P p1
  have h2 : D P C.VRay p1 = C.B P - E F C.VRay (F.edgeStep σ (C.π 2)) := by
    dsimp only [p1]; rw [D_add, ← C.opp_x₁, D_oppRay_eq_edgeLength]; rfl
  have hx1 : D P C.x₁Ray p1 = 0 := by simpa [x₁Ray] using hp1 0
  have hx2 : D P C.x₂Ray p1 = 0 := by simpa [x₂Ray] using hp1 1
  have hy1 : D P C.y₁Ray p1 = 1 := by simpa [y₁Ray] using hp1 2
  have hy2 : D P C.y₂Ray p1 = 0 := by simpa [y₂Ray] using hp1 3
  rw [h2, hx1, hx2, hy1, hy2] at h1; linarith

lemma E_V_y₂ : -E F C.VRay (F.edgeStep σ (C.π 3)) = C.d₂ := by
  let p1 := P.vertex σ + F.edgeStep σ (C.π 3)
  have hp1 : ∀ k : Fin 4, D P (F.coneRays σ (C.π k)) p1 = if k = 3 then 1 else 0 := fun k => by
    dsimp only [p1]; rw [D_add, D_tight]
    change 0 - intPairing (F.ray (F.coneRays σ (C.π k))) (F.edgeStep σ (C.π 3)) = _
    rw [F.intPairing_coneRay_edgeStep]
    by_cases hk : k = 3
    · subst hk; simp
    · have hne : C.π k ≠ C.π 3 := fun h => hk (C.π.injective h)
      simp [hk, hne]
  have h1 := C.D_V P p1
  have h2 : D P C.VRay p1 = C.B P - E F C.VRay (F.edgeStep σ (C.π 3)) := by
    dsimp only [p1]; rw [D_add, ← C.opp_x₁, D_oppRay_eq_edgeLength]; rfl
  have hx1 : D P C.x₁Ray p1 = 0 := by simpa [x₁Ray] using hp1 0
  have hx2 : D P C.x₂Ray p1 = 0 := by simpa [x₂Ray] using hp1 1
  have hy1 : D P C.y₁Ray p1 = 0 := by simpa [y₁Ray] using hp1 2
  have hy2 : D P C.y₂Ray p1 = 1 := by simpa [y₂Ray] using hp1 3
  rw [h2, hx1, hx2, hy1, hy2] at h1; linarith

lemma pt_eq_of_slacks (L : SmoothPolytopeD F) {p : Fin 4 → ℤ} {a0 a1 a2 a3 : ℤ}
    (h0 : D L C.x₁Ray p = a0) (h1 : D L C.x₂Ray p = a1)
    (h2 : D L C.y₁Ray p = a2) (h3 : D L C.y₂Ray p = a3) :
    C.pt L a0 a1 a2 a3 = p := by
  rw [← chartPt_coords L σ p]
  unfold pt; congr 1; ext j
  obtain ⟨k, rfl⟩ : ∃ k : Fin 4, C.π k = j := ⟨C.π.symm j, Equiv.apply_symm_apply _ _⟩
  simp only [Equiv.symm_apply_apply]
  rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

lemma toReal_pt (L : SmoothPolytopeD F) (a0 a1 a2 a3 : ℤ) :
    toReal (C.pt L a0 a1 a2 a3) = C.ptR L (a0 : ℝ) (a1 : ℝ) (a2 : ℝ) (a3 : ℝ) := by
  unfold pt ptR
  rw [toReal_chartPt]
  congr 1; ext j
  rcases fin4_cases_eq (C.π.symm j) with h | h | h | h <;> simp [h]

lemma ptR_convex {L : SmoothPolytopeD F} {a0 a1 a2 a3 b0 b1 b2 b3 s t : ℝ}
    (h1 : C.ptR L a0 a1 a2 a3 ∈ L.toSet) (h2 : C.ptR L b0 b1 b2 b3 ∈ L.toSet)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    C.ptR L (s * a0 + t * b0) (s * a1 + t * b1) (s * a2 + t * b2) (s * a3 + t * b3) ∈ L.toSet := by
  have h := chartPtR_convex_comp h1 h2 hs ht hst
  convert h using 1
  unfold ptR; congr 1; ext j
  rcases fin4_cases_eq (C.π.symm j) with hk | hk | hk | hk <;> simp [hk]

/-- Swap `x₁ ↔ x₂` (`b₁ ↔ b₂`), preserving `σ` and both triangles. -/
def swapX : ComplementaryMarks4D P Q σ where
  π := (Equiv.swap (0 : Fin 4) 1).trans C.π
  URay := C.URay
  VRay := C.VRay
  b₁ := C.b₂
  b₂ := C.b₁
  d₁ := C.d₁
  d₂ := C.d₂
  ray_sum_U := by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
    rw [C.ray_sum_U, add_comm]
  ray_sum_V := by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
    rw [← C.ray_sum_V]; abel
  opp_y₁ := by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1)]
    exact C.opp_y₁
  opp_y₂ := by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
    exact C.opp_y₂
  opp_x₁ := by simp only [Equiv.trans_apply, Equiv.swap_apply_left]; exact C.opp_x₂
  opp_x₂ := by simp only [Equiv.trans_apply, Equiv.swap_apply_right]; exact C.opp_x₁
  marked_U := by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1)]
    exact C.marked_U
  marked_V := by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, C.edgeLength_x₂_eq_B P, C.edgeLength_x₂_eq_B Q]
    exact C.marked_V
  outside_tet_U := fun S hS τ hτ l => by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)] at hτ
    exact C.outside_tet_U S hS τ hτ l
  outside_tet_V := fun S hS τ hτ l => by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hτ
    refine C.outside_tet_V S hS τ ?_ l
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ ⊢; tauto

/-- Swap `y₁ ↔ y₂` (`d₁ ↔ d₂`), preserving `σ` and both triangles. -/
def swapY : ComplementaryMarks4D P Q σ where
  π := (Equiv.swap (2 : Fin 4) 3).trans C.π
  URay := C.URay
  VRay := C.VRay
  b₁ := C.b₁
  b₂ := C.b₂
  d₁ := C.d₂
  d₂ := C.d₁
  ray_sum_U := by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
    rw [← C.ray_sum_U]; abel
  ray_sum_V := by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
    rw [C.ray_sum_V, add_comm]
  opp_y₁ := by simp only [Equiv.trans_apply, Equiv.swap_apply_left]; exact C.opp_y₂
  opp_y₂ := by simp only [Equiv.trans_apply, Equiv.swap_apply_right]; exact C.opp_y₁
  opp_x₁ := by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3)]
    exact C.opp_x₁
  opp_x₂ := by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)]
    exact C.opp_x₂
  marked_U := by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, C.edgeLength_y₂_eq_A P, C.edgeLength_y₂_eq_A Q]
    exact C.marked_U
  marked_V := by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3)]
    exact C.marked_V
  outside_tet_U := fun S hS τ hτ l => by
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hτ
    refine C.outside_tet_U S hS τ ?_ l
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ ⊢; tauto
  outside_tet_V := fun S hS τ hτ l => by
    simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)] at hτ
    exact C.outside_tet_V S hS τ hτ l

/-- Swap the two complementary triangles `(x₁, x₂, V) ↔ (y₁, y₂, U)` (`(b₁, b₂) ↔ (d₁, d₂)`). -/
def swapXY : ComplementaryMarks4D P Q σ where
  π := (equivOfFour 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.π
  URay := C.VRay
  VRay := C.URay
  b₁ := C.d₁
  b₂ := C.d₂
  d₁ := C.b₁
  d₂ := C.b₂
  ray_sum_U := by simpa [Equiv.trans_apply] using C.ray_sum_V
  ray_sum_V := by simpa [Equiv.trans_apply] using C.ray_sum_U
  opp_y₁ := by simpa [Equiv.trans_apply] using C.opp_x₁
  opp_y₂ := by simpa [Equiv.trans_apply] using C.opp_x₂
  opp_x₁ := by simpa [Equiv.trans_apply] using C.opp_y₁
  opp_x₂ := by simpa [Equiv.trans_apply] using C.opp_y₂
  marked_U := by simpa [Equiv.trans_apply] using C.marked_V
  marked_V := by simpa [Equiv.trans_apply] using C.marked_U
  outside_tet_U := fun S hS τ hτ l => C.outside_tet_V S hS τ (by simpa [Equiv.trans_apply] using hτ) l
  outside_tet_V := fun S hS τ hτ l => C.outside_tet_U S hS τ (by simpa [Equiv.trans_apply] using hτ) l

/-- Swap polytopes `P ↔ Q`. -/
def flip : ComplementaryMarks4D Q P σ where
  π := C.π
  URay := C.URay
  VRay := C.VRay
  b₁ := C.b₁
  b₂ := C.b₂
  d₁ := C.d₁
  d₂ := C.d₂
  ray_sum_U := C.ray_sum_U
  ray_sum_V := C.ray_sum_V
  opp_y₁ := C.opp_y₁
  opp_y₂ := C.opp_y₂
  opp_x₁ := C.opp_x₁
  opp_x₂ := C.opp_x₂
  marked_U := C.marked_U.symm
  marked_V := C.marked_V.symm
  outside_tet_U := fun S hS => C.outside_tet_U S hS.symm
  outside_tet_V := fun S hS => C.outside_tet_V S hS.symm

@[simp] lemma swapX_b₁ : C.swapX.b₁ = C.b₂ := rfl
@[simp] lemma swapX_b₂ : C.swapX.b₂ = C.b₁ := rfl
@[simp] lemma swapX_d₁ : C.swapX.d₁ = C.d₁ := rfl
@[simp] lemma swapX_d₂ : C.swapX.d₂ = C.d₂ := rfl
@[simp] lemma swapY_b₁ : C.swapY.b₁ = C.b₁ := rfl
@[simp] lemma swapY_b₂ : C.swapY.b₂ = C.b₂ := rfl
@[simp] lemma swapY_d₁ : C.swapY.d₁ = C.d₂ := rfl
@[simp] lemma swapY_d₂ : C.swapY.d₂ = C.d₁ := rfl
@[simp] lemma swapXY_b₁ : C.swapXY.b₁ = C.d₁ := rfl
@[simp] lemma swapXY_b₂ : C.swapXY.b₂ = C.d₂ := rfl
@[simp] lemma swapXY_d₁ : C.swapXY.d₁ = C.b₁ := rfl
@[simp] lemma swapXY_d₂ : C.swapXY.d₂ = C.b₂ := rfl

/-- Extract the `U`-triangle (`xRay = x₁, tRay = x₂, yRay = ![U, y₁, y₂]`) as a `MarkedTri4D P Q`. -/
def triU : MarkedTri4D P Q :=
  let τ1 := F.adj σ (C.π 2)
  let τ2 := F.adj σ (C.π 3)
  have hU_x1 : C.URay ≠ C.x₁Ray := C.U_ne_coneRay (C.π 0)
  have hU_x2 : C.URay ≠ C.x₂Ray := C.U_ne_coneRay (C.π 1)
  have hU_y1 : C.URay ≠ C.y₁Ray := C.U_ne_coneRay (C.π 2)
  have hU_y2 : C.URay ≠ C.y₂Ray := C.U_ne_coneRay (C.π 3)
  have hτ1_x1 : ∃ m, F.coneRays τ1 m = C.x₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 2) (C.π 0) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hτ1_x2 : ∃ m, F.coneRays τ1 m = C.x₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 2) (C.π 1) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hτ1_U : ∃ m, F.coneRays τ1 m = C.URay := ⟨oppIdx F σ (C.π 2), C.opp_y₁⟩
  have hτ1_y2 : ∃ m, F.coneRays τ1 m = C.y₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 2) (C.π 3) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hτ2_x1 : ∃ m, F.coneRays τ2 m = C.x₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 3) (C.π 0) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hτ2_x2 : ∃ m, F.coneRays τ2 m = C.x₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 3) (C.π 1) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hτ2_U : ∃ m, F.coneRays τ2 m = C.URay := ⟨oppIdx F σ (C.π 3), C.opp_y₂⟩
  have hτ2_y1 : ∃ m, F.coneRays τ2 m = C.y₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 3) (C.π 2) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  let p1 := conePermOfFour τ1 C.x₁Ray C.x₂Ray C.URay C.y₂Ray hτ1_x1 hτ1_x2 hτ1_U hτ1_y2
    C.x₁_ne_x₂ hU_x1.symm C.x₁_ne_y₂ hU_x2.symm C.x₂_ne_y₂ hU_y2
  let p2 := conePermOfFour τ2 C.x₁Ray C.x₂Ray C.URay C.y₁Ray hτ2_x1 hτ2_x2 hτ2_U hτ2_y1
    C.x₁_ne_x₂ hU_x1.symm C.x₁_ne_y₁ hU_x2.symm C.x₂_ne_y₁ hU_y1
  { xRay := C.x₁Ray
    tRay := C.x₂Ray
    yRay := ![C.URay, C.y₁Ray, C.y₂Ray]
    b := C.b₁
    c := C.b₂
    ray_sum := by rw [Fin.sum_univ_three]; exact C.ray_sum_U
    baseCone := ![σ, τ1, τ2]
    basePerm := ![C.π, p1, p2]
    baseCone_ray := fun j => by
      have hp1 := conePermOfFour_apply τ1 C.x₁Ray C.x₂Ray C.URay C.y₂Ray hτ1_x1 hτ1_x2 hτ1_U hτ1_y2
        C.x₁_ne_x₂ hU_x1.symm C.x₁_ne_y₂ hU_x2.symm C.x₂_ne_y₂ hU_y2
      have hp2 := conePermOfFour_apply τ2 C.x₁Ray C.x₂Ray C.URay C.y₁Ray hτ2_x1 hτ2_x2 hτ2_U hτ2_y1
        C.x₁_ne_x₂ hU_x1.symm C.x₁_ne_y₁ hU_x2.symm C.x₂_ne_y₁ hU_y1
      fin_cases j
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2⟩
      · exact ⟨hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2⟩
    yRay_not_mem := fun j l => by
      fin_cases j
      · exact (C.U_ne_coneRay l).symm
      · exact F.adj_not_mem σ (C.π 2) l
      · exact F.adj_not_mem σ (C.π 3) l
    marked := by
      have ha : ∀ L : SmoothPolytopeD F,
          (∑ j : Fin 3, L.h (![C.URay, C.y₁Ray, C.y₂Ray] j)) - C.b₁ * L.h C.x₁Ray - C.b₂ * L.h C.x₂Ray
            = C.A L := by
        intro L
        have h := C.D_U L (L.vertex σ)
        have h0 := C.D_U L 0
        simp only [D, intPairing, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h0
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      change (∑ j : Fin 3, P.h (![C.URay, C.y₁Ray, C.y₂Ray] j)) - C.b₁ * P.h C.x₁Ray - C.b₂ * P.h C.x₂Ray = 1 ∨
             (∑ j : Fin 3, Q.h (![C.URay, C.y₁Ray, C.y₂Ray] j)) - C.b₁ * Q.h C.x₁Ray - C.b₂ * Q.h C.x₂Ray = 1
      rw [ha P, ha Q]; exact C.marked_U
    outside_tet := fun S hS j l => by
      fin_cases j
      · exact C.outside_tet_U S hS σ (by simp) l
      · exact C.outside_tet_U S hS τ1 (by simp [τ1]) l
      · exact C.outside_tet_U S hS τ2 (by simp [τ2]) l }

/-- Extract the `V`-triangle (`xRay = y₁, tRay = y₂, yRay = ![V, x₁, x₂]`) via `C.swapXY.triU`. -/
def triV : MarkedTri4D P Q := C.swapXY.triU

@[simp] lemma triU_xRay : C.triU.xRay = C.x₁Ray := rfl
@[simp] lemma triU_tRay : C.triU.tRay = C.x₂Ray := rfl
@[simp] lemma triU_b : C.triU.b = C.b₁ := rfl
@[simp] lemma triU_c : C.triU.c = C.b₂ := rfl

@[simp] lemma triV_xRay : C.triV.xRay = C.y₁Ray := rfl
@[simp] lemma triV_tRay : C.triV.tRay = C.y₂Ray := rfl
@[simp] lemma triV_b : C.triV.b = C.d₁ := rfl
@[simp] lemma triV_c : C.triV.c = C.d₂ := rfl

lemma triV_baseCone_0 : C.triV.baseCone 0 = σ := rfl
lemma triV_baseCone_1 : C.triV.baseCone 1 = F.adj σ (C.π 0) := rfl
lemma triV_baseCone_2 : C.triV.baseCone 2 = F.adj σ (C.π 1) := rfl

end ComplementaryMarks4D

/-- **Lemma `strip` for `ComplementaryMarks4D` (Sec. 8):**
    When `d₁ = 0`, `1 ≤ d₂`, and `0 ≤ b₁, 0 ≤ b₂`:
    1. There exist upper cones `hi1, hi2` on `{U = 0, r = 0}` with ray sets `{V, x₂, U, r}` and
       `{x₁, V, U, r}` and vertices `(B_L, 0, A_L + b₁*B_L, 0)` and `(0, B_L, A_L + b₂*B_L, 0)`,
    2. For every `L`, the real (and integer) strip `0 ≤ r ≤ 1, 0 ≤ x₁, x₂, x₁ + x₂ ≤ B_L + d₂*r,
       0 ≤ y₁ ≤ A_L - r + b₁*x₁ + b₂*x₂` lies in `L`,
    3. Either `Split P Q z` or `3 ≤ D (P.add Q) C.y₂Ray z`. -/
lemma comp_strip_of_d1_zero {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (C : ComplementaryMarks4D P Q σ)
    (hb1 : 0 ≤ C.b₁) (hb2 : 0 ≤ C.b₂) (hd1 : C.d₁ = 0) (hd2 : 1 ≤ C.d₂) :
    ∃ (hi1 hi2 : F.ConeIdx),
      ((∃ m, F.coneRays hi1 m = C.VRay) ∧ (∃ m, F.coneRays hi1 m = C.x₂Ray) ∧
       (∃ m, F.coneRays hi1 m = C.URay) ∧ (∃ m, F.coneRays hi1 m = C.y₂Ray)) ∧
      ((∃ m, F.coneRays hi2 m = C.x₁Ray) ∧ (∃ m, F.coneRays hi2 m = C.VRay) ∧
       (∃ m, F.coneRays hi2 m = C.URay) ∧ (∃ m, F.coneRays hi2 m = C.y₂Ray)) ∧
      (∀ L : SmoothPolytopeD F, L.vertex hi1 = C.pt L (C.B L) 0 (C.A L + C.b₁ * C.B L) 0) ∧
      (∀ L : SmoothPolytopeD F, L.vertex hi2 = C.pt L 0 (C.B L) (C.A L + C.b₂ * C.B L) 0) ∧
      (∀ (L : SmoothPolytopeD F) (x₁ x₂ y₁ r : ℝ),
        0 ≤ r → r ≤ 1 → 0 ≤ x₁ → 0 ≤ x₂ → x₁ + x₂ ≤ (C.B L : ℝ) + (C.d₂ : ℝ) * r →
        0 ≤ y₁ → y₁ ≤ (C.A L : ℝ) - r + (C.b₁ : ℝ) * x₁ + (C.b₂ : ℝ) * x₂ →
        C.ptR L x₁ x₂ y₁ r ∈ L.toSet) ∧
      (∀ (L : SmoothPolytopeD F) (x₁ x₂ y₁ r : ℤ),
        0 ≤ r → r ≤ 1 → 0 ≤ x₁ → 0 ≤ x₂ → x₁ + x₂ ≤ C.B L + C.d₂ * r →
        0 ≤ y₁ → y₁ ≤ C.A L - r + C.b₁ * x₁ + C.b₂ * x₂ →
        InP L (C.pt L x₁ x₂ y₁ r)) ∧
      (InP (P.add Q) z → Split P Q z ∨ 3 ≤ D (P.add Q) C.y₂Ray z) := by
  -- Apply Lemma `incline` (`marked_tri_incline_far_facet`) to `C.triV` (`b = d₁ = 0`).
  obtain ⟨hopp_all, _, _, _, _⟩ := marked_tri_incline_far_facet C.triV hd1
  have hx0_eq : C.triV.xIdx 0 = C.π 2 := by
    apply F.coneRays_injective σ
    have h1 := C.triV.coneRays_xIdx 0
    simpa [ComplementaryMarks4D.triV_baseCone_0, ComplementaryMarks4D.y₁Ray] using h1
  have hopp0 : oppRay F (C.triV.baseCone 0) (C.triV.xIdx 0) = C.URay := by
    rw [C.triV_baseCone_0, hx0_eq]; exact C.opp_y₁
  let lo0 := σ
  let lo1 := F.adj σ (C.π 0)
  let lo2 := F.adj σ (C.π 1)
  let hi0 := F.adj σ (C.π 2)
  let hi1 := F.adj (C.triV.baseCone 1) (C.triV.xIdx 1)
  let hi2 := F.adj (C.triV.baseCone 2) (C.triV.xIdx 2)
  -- Ray incidences of `hi1` and `hi2`.
  have hhi1_U : ∃ m, F.coneRays hi1 m = C.URay :=
    ⟨oppIdx F (C.triV.baseCone 1) (C.triV.xIdx 1), (hopp_all 1).trans hopp0⟩
  have hhi1_r : ∃ m, F.coneRays hi1 m = C.y₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares (C.triV.baseCone 1) (C.triV.xIdx 1) (C.triV.tIdx 1)
      (C.triV.xIdx_ne_tIdx 1).symm
    exact ⟨m, hm.trans (C.triV.coneRays_tIdx 1)⟩
  have hhi1_V : ∃ m, F.coneRays hi1 m = C.VRay := by
    obtain ⟨m, hm⟩ := F.adj_shares (C.triV.baseCone 1) (C.triV.xIdx 1) (C.triV.yIdx 1 0)
      (C.triV.yIdx_ne_xIdx 1 0)
    exact ⟨m, hm.trans (C.triV.coneRays_yIdx 1 0 (by decide))⟩
  have hhi1_x2 : ∃ m, F.coneRays hi1 m = C.x₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares (C.triV.baseCone 1) (C.triV.xIdx 1) (C.triV.yIdx 1 2)
      (C.triV.yIdx_ne_xIdx 1 2)
    exact ⟨m, hm.trans (C.triV.coneRays_yIdx 1 2 (by decide))⟩
  have hhi2_U : ∃ m, F.coneRays hi2 m = C.URay :=
    ⟨oppIdx F (C.triV.baseCone 2) (C.triV.xIdx 2), (hopp_all 2).trans hopp0⟩
  have hhi2_r : ∃ m, F.coneRays hi2 m = C.y₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares (C.triV.baseCone 2) (C.triV.xIdx 2) (C.triV.tIdx 2)
      (C.triV.xIdx_ne_tIdx 2).symm
    exact ⟨m, hm.trans (C.triV.coneRays_tIdx 2)⟩
  have hhi2_V : ∃ m, F.coneRays hi2 m = C.VRay := by
    obtain ⟨m, hm⟩ := F.adj_shares (C.triV.baseCone 2) (C.triV.xIdx 2) (C.triV.yIdx 2 0)
      (C.triV.yIdx_ne_xIdx 2 0)
    exact ⟨m, hm.trans (C.triV.coneRays_yIdx 2 0 (by decide))⟩
  have hhi2_x1 : ∃ m, F.coneRays hi2 m = C.x₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares (C.triV.baseCone 2) (C.triV.xIdx 2) (C.triV.yIdx 2 1)
      (C.triV.yIdx_ne_xIdx 2 1)
    exact ⟨m, hm.trans (C.triV.coneRays_yIdx 2 1 (by decide))⟩
  -- Ray incidences of `lo1, lo2, hi0`.
  have hlo1_r : ∃ m, F.coneRays lo1 m = C.y₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 0) (C.π 3) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hlo1_V : ∃ m, F.coneRays lo1 m = C.VRay := ⟨oppIdx F σ (C.π 0), C.opp_x₁⟩
  have hlo1_x2 : ∃ m, F.coneRays lo1 m = C.x₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 0) (C.π 1) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hlo1_y1 : ∃ m, F.coneRays lo1 m = C.y₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 0) (C.π 2) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hlo2_r : ∃ m, F.coneRays lo2 m = C.y₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 1) (C.π 3) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hlo2_V : ∃ m, F.coneRays lo2 m = C.VRay := ⟨oppIdx F σ (C.π 1), C.opp_x₂⟩
  have hlo2_x1 : ∃ m, F.coneRays lo2 m = C.x₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 1) (C.π 0) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hlo2_y1 : ∃ m, F.coneRays lo2 m = C.y₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 1) (C.π 2) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hhi0_r : ∃ m, F.coneRays hi0 m = C.y₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 2) (C.π 3) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hhi0_U : ∃ m, F.coneRays hi0 m = C.URay := ⟨oppIdx F σ (C.π 2), C.opp_y₁⟩
  have hhi0_x1 : ∃ m, F.coneRays hi0 m = C.x₁Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 2) (C.π 0) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  have hhi0_x2 : ∃ m, F.coneRays hi0 m = C.x₂Ray := by
    obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 2) (C.π 1) (fun h => by have := C.π.injective h; contradiction)
    exact ⟨m, hm⟩
  -- Helper: evaluate `D L ray (L.vertex τ + k • F.edgeStep τ m_r)` for any ray of `τ`.
  have hlift : ∀ (L : SmoothPolytopeD F) (τ : F.ConeIdx) (m_r : Fin 4) (hmr : F.coneRays τ m_r = C.y₂Ray)
      (k : ℤ), (k = 0 ∨ k = 1) →
      let q := L.vertex τ + k • F.edgeStep τ m_r
      InP L q ∧ D L C.y₂Ray q = k ∧
        ∀ ray : F.RayIdx, ray ≠ C.y₂Ray → (∃ m, F.coneRays τ m = ray) → D L ray q = 0 := by
    intro L τ m_r hmr k hk q
    refine ⟨?_, ?_, ?_⟩
    · rcases hk with rfl | rfl
      · simpa [q] using InP.vert L τ
      · simpa [q] using InP.step L τ m_r
    · dsimp only [q]; rw [D_add, E_smul, ← hmr, D_tight]
      have he := F.intPairing_coneRay_edgeStep τ m_r m_r
      simp only [ite_true] at he
      change 0 - k * intPairing _ _ = k; rw [he]; ring
    · rintro ray hne ⟨m, hm⟩
      have hne_m : m ≠ m_r := fun e => hne (hm.symm.trans (e ▸ hmr))
      dsimp only [q]; rw [D_add, E_smul, ← hm, D_tight]
      have he := F.intPairing_coneRay_edgeStep τ m m_r
      simp only [ite_eq_right hne_m] at he
      change 0 - k * intPairing _ _ = 0; rw [he]; ring
  -- Compute exact `σ`-coordinates of `L.vertex hi1` and `L.vertex hi2`.
  have hhi1_vert : ∀ L : SmoothPolytopeD F, L.vertex hi1 = C.pt L (C.B L) 0 (C.A L + C.b₁ * C.B L) 0 := by
    intro L
    obtain ⟨mV, hmV⟩ := hhi1_V; obtain ⟨mx2, hmx2⟩ := hhi1_x2
    obtain ⟨mU, hmU⟩ := hhi1_U; obtain ⟨mr, hmr⟩ := hhi1_r
    have hV0 : D L C.VRay (L.vertex hi1) = 0 := by rw [← hmV, D_tight]
    have hx20 : D L C.x₂Ray (L.vertex hi1) = 0 := by rw [← hmx2, D_tight]
    have hU0 : D L C.URay (L.vertex hi1) = 0 := by rw [← hmU, D_tight]
    have hr0 : D L C.y₂Ray (L.vertex hi1) = 0 := by rw [← hmr, D_tight]
    have hx1 : D L C.x₁Ray (L.vertex hi1) = C.B L := by
      have hV := C.D_V L (L.vertex hi1); rw [hV0, hx20, hr0, hd1] at hV; linarith
    have hy1 : D L C.y₁Ray (L.vertex hi1) = C.A L + C.b₁ * C.B L := by
      have hU := C.D_U L (L.vertex hi1); rw [hU0, hx1, hx20, hr0] at hU; linarith
    exact (C.pt_eq_of_slacks L hx1 hx20 hy1 hr0).symm
  have hhi2_vert : ∀ L : SmoothPolytopeD F, L.vertex hi2 = C.pt L 0 (C.B L) (C.A L + C.b₂ * C.B L) 0 := by
    intro L
    obtain ⟨mx1, hmx1⟩ := hhi2_x1; obtain ⟨mV, hmV⟩ := hhi2_V
    obtain ⟨mU, hmU⟩ := hhi2_U; obtain ⟨mr, hmr⟩ := hhi2_r
    have hx10 : D L C.x₁Ray (L.vertex hi2) = 0 := by rw [← hmx1, D_tight]
    have hV0 : D L C.VRay (L.vertex hi2) = 0 := by rw [← hmV, D_tight]
    have hU0 : D L C.URay (L.vertex hi2) = 0 := by rw [← hmU, D_tight]
    have hr0 : D L C.y₂Ray (L.vertex hi2) = 0 := by rw [← hmr, D_tight]
    have hx2 : D L C.x₂Ray (L.vertex hi2) = C.B L := by
      have hV := C.D_V L (L.vertex hi2); rw [hV0, hx10, hr0, hd1] at hV; linarith
    have hy1 : D L C.y₁Ray (L.vertex hi2) = C.A L + C.b₂ * C.B L := by
      have hU := C.D_U L (L.vertex hi2); rw [hU0, hx10, hx2, hr0] at hU; linarith
    exact (C.pt_eq_of_slacks L hx10 hx2 hy1 hr0).symm
  -- Build the 12 strip vertices for any `L` and apply `strip_mem_of_vertices` via `permuteFan`.
  let perm : F.ConeIdx → Equiv.Perm (Fin 4) := fun τ => if τ = σ then C.π else Equiv.refl (Fin 4)
  let F' := permuteFan F perm
  have hptR_eq : ∀ (L : SmoothPolytopeD F) (a0 a1 a2 a3 : ℝ),
      chartPtR (permutePolytope L perm) σ ![a0, a1, a2, a3] = C.ptR L a0 a1 a2 a3 := by
    intro L a0 a1 a2 a3
    rw [chartPtR_permutePolytope]
    unfold ComplementaryMarks4D.ptR
    simp only [perm, ite_true]
  have hpt_eq : ∀ (L : SmoothPolytopeD F) (a0 a1 a2 a3 : ℤ),
      chartPt (permutePolytope L perm) σ ![a0, a1, a2, a3] = C.pt L a0 a1 a2 a3 := by
    intro L a0 a1 a2 a3
    rw [chartPt_permutePolytope]
    unfold ComplementaryMarks4D.pt
    simp only [perm, ite_true]
  have hstrip_real : ∀ (L : SmoothPolytopeD F) (x₁ x₂ y₁ r : ℝ),
      0 ≤ r → r ≤ 1 → 0 ≤ x₁ → 0 ≤ x₂ → x₁ + x₂ ≤ (C.B L : ℝ) + (C.d₂ : ℝ) * r →
      0 ≤ y₁ → y₁ ≤ (C.A L : ℝ) - r + (C.b₁ : ℝ) * x₁ + (C.b₂ : ℝ) * x₂ →
      C.ptR L x₁ x₂ y₁ r ∈ L.toSet := by
    intro L x₁ x₂ y₁ r hr0 hr1 hx1 hx2 hXle hy10 hy1le
    let L' := permutePolytope L perm
    have hmem_of_int : ∀ a0 a1 a2 a3 : ℤ, InP L (C.pt L a0 a1 a2 a3) →
        chartPtR L' σ ![(a0 : ℝ), (a1 : ℝ), (a2 : ℝ), (a3 : ℝ)] ∈ L'.toSet := by
      intro a0 a1 a2 a3 h
      rw [hptR_eq, ← C.toReal_pt]
      exact (mem_toSet_permutePolytope perm).mpr (inP_iff.mp h)
    have h6 : ∀ k : ℤ, (k = 0 ∨ k = 1) →
        InP L (C.pt L 0 0 0 k) ∧
        InP L (C.pt L (C.B L + C.d₂ * k) 0 0 k) ∧
        InP L (C.pt L 0 (C.B L + C.d₂ * k) 0 k) ∧
        InP L (C.pt L 0 0 (C.A L - k) k) ∧
        InP L (C.pt L (C.B L + C.d₂ * k) 0 (C.A L - k + C.b₁ * (C.B L + C.d₂ * k)) k) ∧
        InP L (C.pt L 0 (C.B L + C.d₂ * k) (C.A L - k + C.b₂ * (C.B L + C.d₂ * k)) k) := by
      intro k hk
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨hq, hr, ho⟩ := hlift L lo0 (C.π 3) rfl k hk
        rw [C.pt_eq_of_slacks L (ho _ C.x₁_ne_y₂ ⟨C.π 0, rfl⟩) (ho _ C.x₂_ne_y₂ ⟨C.π 1, rfl⟩)
          (ho _ C.y₁_ne_y₂ ⟨C.π 2, rfl⟩) hr]; exact hq
      · obtain ⟨mr, hmr⟩ := hlo1_r
        obtain ⟨hq, hr, ho⟩ := hlift L lo1 mr hmr k hk
        have hV0 := ho _ (C.V_ne_coneRay (C.π 3)) hlo1_V
        have hx20 := ho _ C.x₂_ne_y₂ hlo1_x2
        have hy10' := ho _ C.y₁_ne_y₂ hlo1_y1
        have hx1' : D L C.x₁Ray (L.vertex lo1 + k • F.edgeStep lo1 mr) = C.B L + C.d₂ * k := by
          have hV := C.D_V L (L.vertex lo1 + k • F.edgeStep lo1 mr)
          rw [hV0, hx20, hy10', hr, hd1] at hV; linarith
        rw [C.pt_eq_of_slacks L hx1' hx20 hy10' hr]; exact hq
      · obtain ⟨mr, hmr⟩ := hlo2_r
        obtain ⟨hq, hr, ho⟩ := hlift L lo2 mr hmr k hk
        have hV0 := ho _ (C.V_ne_coneRay (C.π 3)) hlo2_V
        have hx10 := ho _ C.x₁_ne_y₂ hlo2_x1
        have hy10' := ho _ C.y₁_ne_y₂ hlo2_y1
        have hx2' : D L C.x₂Ray (L.vertex lo2 + k • F.edgeStep lo2 mr) = C.B L + C.d₂ * k := by
          have hV := C.D_V L (L.vertex lo2 + k • F.edgeStep lo2 mr)
          rw [hV0, hx10, hy10', hr, hd1] at hV; linarith
        rw [C.pt_eq_of_slacks L hx10 hx2' hy10' hr]; exact hq
      · obtain ⟨mr, hmr⟩ := hhi0_r
        obtain ⟨hq, hr, ho⟩ := hlift L hi0 mr hmr k hk
        have hU0 := ho _ (C.U_ne_coneRay (C.π 3)) hhi0_U
        have hx10 := ho _ C.x₁_ne_y₂ hhi0_x1
        have hx20 := ho _ C.x₂_ne_y₂ hhi0_x2
        have hy1' : D L C.y₁Ray (L.vertex hi0 + k • F.edgeStep hi0 mr) = C.A L - k := by
          have hU := C.D_U L (L.vertex hi0 + k • F.edgeStep hi0 mr)
          rw [hU0, hx10, hx20, hr] at hU; linarith
        rw [C.pt_eq_of_slacks L hx10 hx20 hy1' hr]; exact hq
      · obtain ⟨mr, hmr⟩ := hhi1_r
        obtain ⟨hq, hr, ho⟩ := hlift L hi1 mr hmr k hk
        have hV0 := ho _ (C.V_ne_coneRay (C.π 3)) hhi1_V
        have hx20 := ho _ C.x₂_ne_y₂ hhi1_x2
        have hU0 := ho _ (C.U_ne_coneRay (C.π 3)) hhi1_U
        have hx1' : D L C.x₁Ray (L.vertex hi1 + k • F.edgeStep hi1 mr) = C.B L + C.d₂ * k := by
          have hV := C.D_V L (L.vertex hi1 + k • F.edgeStep hi1 mr)
          rw [hV0, hx20, hr, hd1] at hV; linarith
        have hy1' : D L C.y₁Ray (L.vertex hi1 + k • F.edgeStep hi1 mr) = C.A L - k + C.b₁ * (C.B L + C.d₂ * k) := by
          have hU := C.D_U L (L.vertex hi1 + k • F.edgeStep hi1 mr)
          rw [hU0, hx1', hx20, hr] at hU; linarith
        rw [C.pt_eq_of_slacks L hx1' hx20 hy1' hr]; exact hq
      · obtain ⟨mr, hmr⟩ := hhi2_r
        obtain ⟨hq, hr, ho⟩ := hlift L hi2 mr hmr k hk
        have hx10 := ho _ C.x₁_ne_y₂ hhi2_x1
        have hV0 := ho _ (C.V_ne_coneRay (C.π 3)) hhi2_V
        have hU0 := ho _ (C.U_ne_coneRay (C.π 3)) hhi2_U
        have hx2' : D L C.x₂Ray (L.vertex hi2 + k • F.edgeStep hi2 mr) = C.B L + C.d₂ * k := by
          have hV := C.D_V L (L.vertex hi2 + k • F.edgeStep hi2 mr)
          rw [hV0, hx10, hr, hd1] at hV; linarith
        have hy1' : D L C.y₁Ray (L.vertex hi2 + k • F.edgeStep hi2 mr) = C.A L - k + C.b₂ * (C.B L + C.d₂ * k) := by
          have hU := C.D_U L (L.vertex hi2 + k • F.edgeStep hi2 mr)
          rw [hU0, hx10, hx2', hr] at hU; linarith
        rw [C.pt_eq_of_slacks L hx10 hx2' hy1' hr]; exact hq
    obtain ⟨v00, v01, v02, w00, w01, w02⟩ := h6 0 (Or.inl rfl)
    obtain ⟨v10, v11, v12, w10, w11, w12⟩ := h6 1 (Or.inr rfl)
    have hsm := strip_mem_of_vertices (F := F') L' σ
      (A_L := C.A L) (B_L := C.B L) (b₁ := C.b₁) (b₂ := C.b₂) (d := C.d₂)
      (C.B_pos L) (by omega)
      (by simpa using hmem_of_int _ _ _ _ v00)
      (by simpa using hmem_of_int _ _ _ _ v01)
      (by simpa using hmem_of_int _ _ _ _ v02)
      (by simpa using hmem_of_int _ _ _ _ w00)
      (by simpa using hmem_of_int _ _ _ _ w01)
      (by simpa using hmem_of_int _ _ _ _ w02)
      (by simpa using hmem_of_int _ _ _ _ v10)
      (by simpa using hmem_of_int _ _ _ _ v11)
      (by simpa using hmem_of_int _ _ _ _ v12)
      (by simpa using hmem_of_int _ _ _ _ w10)
      (by simpa [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one] using hmem_of_int _ _ _ _ w11)
      (by simpa [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one] using hmem_of_int _ _ _ _ w12)
      hr0 hr1 hx1 hx2 hXle hy10 hy1le
    rw [hptR_eq] at hsm
    exact (mem_toSet_permutePolytope perm).mp hsm
  have hstrip_int : ∀ (L : SmoothPolytopeD F) (x₁ x₂ y₁ r : ℤ),
      0 ≤ r → r ≤ 1 → 0 ≤ x₁ → 0 ≤ x₂ → x₁ + x₂ ≤ C.B L + C.d₂ * r →
      0 ≤ y₁ → y₁ ≤ C.A L - r + C.b₁ * x₁ + C.b₂ * x₂ →
      InP L (C.pt L x₁ x₂ y₁ r) := by
    intro L x₁ x₂ y₁ r hr0 hr1 hx1 hx2 hXle hy10 hy1le
    rw [inP_iff, C.toReal_pt]
    exact hstrip_real L _ _ _ _ (by exact_mod_cast hr0) (by exact_mod_cast hr1)
      (by exact_mod_cast hx1) (by exact_mod_cast hx2) (by exact_mod_cast hXle)
      (by exact_mod_cast hy10) (by exact_mod_cast hy1le)
  refine ⟨hi1, hi2, ⟨hhi1_V, hhi1_x2, hhi1_U, hhi1_r⟩, ⟨hhi2_x1, hhi2_V, hhi2_U, hhi2_r⟩,
    hhi1_vert, hhi2_vert, hstrip_real, hstrip_int, fun hz => ?_⟩
  by_cases h3 : 3 ≤ D (P.add Q) C.y₂Ray z
  · exact Or.inr h3
  · left
    let P' := permutePolytope P perm
    let Q' := permutePolytope Q perm
    have hF'0 : F'.coneRays σ 0 = C.x₁Ray := by
      change F.coneRays σ (perm σ 0) = C.x₁Ray; simp only [perm, ite_true]; rfl
    have hF'1 : F'.coneRays σ 1 = C.x₂Ray := by
      change F.coneRays σ (perm σ 1) = C.x₂Ray; simp only [perm, ite_true]; rfl
    have hF'2 : F'.coneRays σ 2 = C.y₁Ray := by
      change F.coneRays σ (perm σ 2) = C.y₁Ray; simp only [perm, ite_true]; rfl
    have hF'3 : F'.coneRays σ 3 = C.y₂Ray := by
      change F.coneRays σ (perm σ 3) = C.y₂Ray; simp only [perm, ite_true]; rfl
    have hsp' : Split P' Q' z :=
      strip_split_of_Hr_le_2 (F := F') P' Q' σ z
        (by dsimp only [P', Q']; rw [permutePolytope_add]; exact (inP_permutePolytope perm).mpr hz)
        (A_P := C.A P) (A_Q := C.A Q) (B_P := C.B P) (B_Q := C.B Q) (b₁ := C.b₁) (b₂ := C.b₂) (d := C.d₂)
        (C.A_pos P) (C.A_pos Q) (C.B_pos P) (C.B_pos Q) hb1 hb2 (by omega)
        (fun r hr x₁ x₂ y₁ hx1 hx2 hX hy1 hy1le => by
          rw [hpt_eq]; exact (inP_permutePolytope perm).mpr
            (hstrip_int P x₁ x₂ y₁ r (by omega) (by omega) hx1 hx2 hX hy1 hy1le))
        (fun r hr x₁ x₂ y₁ hx1 hx2 hX hy1 hy1le => by
          rw [hpt_eq]; exact (inP_permutePolytope perm).mpr
            (hstrip_int Q x₁ x₂ y₁ r (by omega) (by omega) hx1 hx2 hX hy1 hy1le))
        (by
          rw [hF'0, hF'1, hF'3]
          dsimp only [P', Q']; rw [permutePolytope_add, D_permutePolytope, D_permutePolytope, D_permutePolytope]
          have hV := C.D_V (P.add Q) z
          have hVnn := hz C.VRay
          rw [C.B_add, hd1] at hV
          linarith)
        (by
          rw [hF'0, hF'1, hF'2, hF'3]
          dsimp only [P', Q']; rw [permutePolytope_add, D_permutePolytope, D_permutePolytope, D_permutePolytope, D_permutePolytope]
          have hU := C.D_U (P.add Q) z
          have hUnn := hz C.URay
          rw [C.A_add] at hU
          linarith)
        (by
          rw [hF'3]; dsimp only [P', Q']; rw [permutePolytope_add, D_permutePolytope]; omega)
    exact (split_permutePolytope perm).mp hsp'

/-- **Proposition `common`, Case 1 (No zero slope, `b₁, b₂, d₁, d₂ ≥ 1`):**
    Uses `compNoZero` with `smooth_twoface_polysq` and `marked_tri_depth_ge_five`. -/
lemma comp_no_zero_box {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (C : ComplementaryMarks4D P Q σ)
    (hb1 : 1 ≤ C.b₁) (hb2 : 1 ≤ C.b₂) (hd1 : 1 ≤ C.d₁) (hd2 : 1 ≤ C.d₂) :
    Split P Q z ∨ CompBoxAt P Q z σ := by
  have hbuild : ∀ (C' : ComplementaryMarks4D P Q σ),
      1 ≤ C'.b₁ → 1 ≤ C'.b₂ → 1 ≤ C'.d₁ → 1 ≤ C'.d₂ →
      2 ≤ D (P.add Q) C'.x₁Ray z → 2 ≤ D (P.add Q) C'.y₁Ray z →
      CompBoxAt P Q z σ := by
    intro C' hb1' hb2' hd1' hd2' hHx1 hHy1
    have hmem_L : ∀ (L : SmoothPolytopeD F) (S : Finset (Fin 4)),
        InP L (chartPt L σ (fun j => compNoZero.pCorner S (C'.π.symm j))) := by
      intro L S
      set c := corner compNoZero.p_sh compNoZero.steps S
      obtain ⟨hc00, hc02, hc1, hX1, hX2, hc20, hc22, hc3, hY1, hY2⟩ := compNoZero_corners S
      change 0 ≤ c 0 at hc00; change c 0 ≤ 2 at hc02; change c 1 = 0 ∨ c 1 = 1 at hc1
      change 1 ≤ c 0 + c 1 at hX1; change c 0 + c 1 ≤ 2 at hX2
      change 0 ≤ c 2 at hc20; change c 2 ≤ 2 at hc22; change c 3 = 0 ∨ c 3 = 1 at hc3
      change 1 ≤ c 2 + c 3 at hY1; change c 2 + c 3 ≤ 2 at hY2
      -- Four pure 2-faces `(x_i, y_j)` all contain `[1, 2]^2` by `smooth_twoface_polysq`.
      have hpure : ∀ (i j : Fin 2) (X Y : ℤ), 1 ≤ X → X ≤ 2 → 1 ≤ Y → Y ≤ 2 →
          C'.ptR L (if i = 0 then (X : ℝ) else 0) (if i = 1 then (X : ℝ) else 0)
                   (if j = 0 then (Y : ℝ) else 0) (if j = 1 then (Y : ℝ) else 0) ∈ L.toSet := by
        intro i j X Y hX1' hX2' hY1' hY2'
        let ix : Fin 4 := if i = 0 then 0 else 1
        let jy : Fin 4 := if j = 0 then 2 else 3
        have hne_ij : C'.π ix ≠ C'.π jy := fun h => by
          have := C'.π.injective h
          rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
            simp [ix, jy] at this
        have hhd : 1 ≤ -E F (oppRay F σ (C'.π ix)) (F.edgeStep σ (C'.π jy)) := by
          rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
            simp only [ix, jy, ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0)]
          · rw [C'.opp_x₁, C'.E_V_y₁]; exact hd1'
          · rw [C'.opp_x₁, C'.E_V_y₂]; exact hd2'
          · rw [C'.opp_x₂, C'.E_V_y₁]; exact hd1'
          · rw [C'.opp_x₂, C'.E_V_y₂]; exact hd2'
        have hhc : 1 ≤ -E F (oppRay F σ (C'.π jy)) (F.edgeStep σ (C'.π ix)) := by
          rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
            simp only [ix, jy, ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0)]
          · rw [C'.opp_y₁, C'.E_U_x₁]; exact hb1'
          · rw [C'.opp_y₂, C'.E_U_x₁]; exact hb1'
          · rw [C'.opp_y₁, C'.E_U_x₂]; exact hb2'
          · rw [C'.opp_y₂, C'.E_U_x₂]; exact hb2'
        have hsq := (smooth_twoface_polysq L σ hne_ij hhd hhc).2.2.2.2.1
          (X : ℝ) (Y : ℝ) (by exact_mod_cast hX1') (by exact_mod_cast hX2')
          (by exact_mod_cast hY1') (by exact_mod_cast hY2')
        convert hsq using 1
        unfold ComplementaryMarks4D.ptR twoFacePtR
        congr 1; ext l
        obtain ⟨k, rfl⟩ : ∃ k : Fin 4, C'.π k = l := ⟨C'.π.symm l, Equiv.apply_symm_apply _ _⟩
        simp only [Equiv.symm_apply_apply]
        rcases fin2_cases_eq i with rfl | rfl <;> rcases fin2_cases_eq j with rfl | rfl <;>
          rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;> simp [ix, jy]
      set X : ℤ := c 0 + c 1
      set Y : ℤ := c 2 + c 3
      have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hYr_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      have hXr_ne : (X : ℝ) ≠ 0 := ne_of_gt hXr_pos
      have hYr_ne : (Y : ℝ) ≠ 0 := ne_of_gt hYr_pos
      have hmixY : ∀ i : Fin 2,
          C'.ptR L (if i = 0 then (X : ℝ) else 0) (if i = 1 then (X : ℝ) else 0)
                   (c 2 : ℝ) (c 3 : ℝ) ∈ L.toSet := fun i => by
        have h0 := hpure i 0 X Y hX1 hX2 hY1 hY2
        have h1 := hpure i 1 X Y hX1 hX2 hY1 hY2
        have hc2_r : (0 : ℝ) ≤ (c 2 : ℝ) := by exact_mod_cast hc20
        have hc3_r : (0 : ℝ) ≤ (c 3 : ℝ) := by exact_mod_cast (by omega : 0 ≤ c 3)
        have hYeq : (c 2 : ℝ) + (c 3 : ℝ) = (Y : ℝ) := by exact_mod_cast (rfl : c 2 + c 3 = Y)
        have hcomb := C'.ptR_convex h0 h1
          (div_nonneg hc2_r (le_of_lt hYr_pos)) (div_nonneg hc3_r (le_of_lt hYr_pos))
          (by rw [← add_div, hYeq, div_self hYr_ne])
        convert hcomb using 1
        simp only [ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1)]
        congr 1
        · split_ifs
          · rw [← add_mul, ← add_div, hYeq, div_self hYr_ne, one_mul]
          · ring
        · split_ifs
          · rw [← add_mul, ← add_div, hYeq, div_self hYr_ne, one_mul]
          · ring
        · rw [mul_zero, add_zero, div_mul_cancel₀ _ hYr_ne]
        · rw [mul_zero, zero_add, div_mul_cancel₀ _ hYr_ne]
      have hc0_r : (0 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast hc00
      have hc1_r : (0 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ c 1)
      have hXeq : (c 0 : ℝ) + (c 1 : ℝ) = (X : ℝ) := by exact_mod_cast (rfl : c 0 + c 1 = X)
      have hfinal := C'.ptR_convex (hmixY 0) (hmixY 1)
        (div_nonneg hc0_r (le_of_lt hXr_pos)) (div_nonneg hc1_r (le_of_lt hXr_pos))
        (by rw [← add_div, hXeq, div_self hXr_ne])
      have hpt_mem : C'.ptR L (c 0 : ℝ) (c 1 : ℝ) (c 2 : ℝ) (c 3 : ℝ) ∈ L.toSet := by
        convert hfinal using 1
        simp only [ite_true, ite_false, (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1)]
        congr 1
        · rw [mul_zero, add_zero, div_mul_cancel₀ _ hXr_ne]
        · rw [mul_zero, zero_add, div_mul_cancel₀ _ hXr_ne]
        · rw [← add_mul, ← add_div, hXeq, div_self hXr_ne, one_mul]
        · rw [← add_mul, ← add_div, hXeq, div_self hXr_ne, one_mul]
      have hpt_inP : InP L (C'.pt L (c 0) (c 1) (c 2) (c 3)) := by
        rw [inP_iff, C'.toReal_pt]; exact hpt_mem
      convert hpt_inP using 1
      unfold ComplementaryMarks4D.pt; congr 1; ext j
      rcases fin4_cases_eq (C'.π.symm j) with h | h | h | h <;> simp [h, c, BoxTemplate4.pCorner]
    refine ⟨compNoZero, C'.π, hmem_L P, hmem_L Q, fun k => ?_⟩
    rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
    · change 2 ≤ D (P.add Q) C'.x₁Ray z; exact hHx1
    · change 1 ≤ D (P.add Q) C'.x₂Ray z; exact hpos C'.x₂Ray
    · change 2 ≤ D (P.add Q) C'.y₁Ray z; exact hHy1
    · change 1 ≤ D (P.add Q) C'.y₂Ray z; exact hpos C'.y₂Ray
  rcases marked_tri_depth_ge_five hz C.triU with hsp | h5x
  · exact Or.inl hsp
  · rcases marked_tri_depth_ge_five hz C.triV with hsp | h5y
    · exact Or.inl hsp
    · right
      change 5 ≤ D (P.add Q) C.x₁Ray z + D (P.add Q) C.x₂Ray z at h5x
      change 5 ≤ D (P.add Q) C.y₁Ray z + D (P.add Q) C.y₂Ray z at h5y
      by_cases hx1 : 2 ≤ D (P.add Q) C.x₁Ray z
      · by_cases hy1 : 2 ≤ D (P.add Q) C.y₁Ray z
        · exact hbuild C hb1 hb2 hd1 hd2 hx1 hy1
        · exact hbuild C.swapY hb1 hb2 hd2 hd1 hx1 (by change 2 ≤ D (P.add Q) C.y₂Ray z; omega)
      · by_cases hy1 : 2 ≤ D (P.add Q) C.y₁Ray z
        · exact hbuild C.swapX hb2 hb1 hd1 hd2 (by change 2 ≤ D (P.add Q) C.x₂Ray z; omega) hy1
        · exact hbuild C.swapX.swapY hb2 hb1 hd2 hd1
            (by change 2 ≤ D (P.add Q) C.x₂Ray z; omega)
            (by change 2 ≤ D (P.add Q) C.y₂Ray z; omega)

/-- Helper for Case 2 (`compOneZero`): when `1 ≤ b₁, b₂`, `d₁ = 0`, `1 ≤ d₂`, for any `L`
    and `y₁ ∈ {0, 1}`, `(x₁ = 2, x₂ = 0, y₁, r = 2)` lies in `L.toSet` (using `smooth_twoface_polysq`
    on `{x₂ = 0, y₁ = 0}` at `σ` and `{x₂ = 0, U = 0}` at `F.adj σ (C.π 2)`). -/
lemma comp_one_zero_top_20 {P Q : SmoothPolytopeD F} {σ : F.ConeIdx}
    (C : ComplementaryMarks4D P Q σ)
    (hb1 : 1 ≤ C.b₁) (hb2 : 1 ≤ C.b₂) (hd1 : C.d₁ = 0) (hd2 : 1 ≤ C.d₂)
    (L : SmoothPolytopeD F) (y₁ : ℤ) (hy1 : y₁ = 0 ∨ y₁ = 1) :
    C.ptR L 2 0 (y₁ : ℝ) 2 ∈ L.toSet := by
  -- Bottom point `(2, 0, 0, 2)` from `smooth_twoface_polysq` at `σ` in `(x₁, r)`.
  have hne03 : C.π 0 ≠ C.π 3 := fun h => by have := C.π.injective h; contradiction
  have hbot_inP : InP L (twoFacePt L σ (C.π 0) (C.π 3) 2 2) :=
    (smooth_twoface_polysq L σ hne03
      (by change 1 ≤ -E F (oppRay F σ (C.π 0)) (F.edgeStep σ (C.π 3)); rw [C.opp_x₁, C.E_V_y₂]; exact hd2)
      (by change 1 ≤ -E F (oppRay F σ (C.π 3)) (F.edgeStep σ (C.π 0)); rw [C.opp_y₂, C.E_U_x₁]; exact hb1)).2.2.2.2.2.1
      2 2 (by omega) le_rfl (by omega) le_rfl
  have hbot : C.ptR L 2 0 0 2 ∈ L.toSet := by
    change C.ptR L ((2 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((2 : ℤ) : ℝ) ∈ L.toSet
    rw [← C.toReal_pt]
    have heq : C.pt L 2 0 0 2 = twoFacePt L σ (C.π 0) (C.π 3) 2 2 := by
      unfold ComplementaryMarks4D.pt twoFacePt; congr 1; ext j
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, C.π k = j := ⟨C.π.symm j, Equiv.apply_symm_apply _ _⟩
      simp only [Equiv.symm_apply_apply]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;> simp
    rw [heq]; exact inP_iff.mp hbot_inP
  -- Top point `(2, 0, A_L + 2*b₁ - 2, 2)` from `smooth_twoface_polysq` at `hi0 = F.adj σ (C.π 2)` in `(x₁, r)`.
  obtain ⟨hi1, _, _, _, hhi1_vert, _, _, _, _⟩ :=
    comp_strip_of_d1_zero (z := 0) C (by omega) (by omega) hd1 hd2
  let hi0 := F.adj σ (C.π 2)
  obtain ⟨mx1, hmx1⟩ := F.adj_shares σ (C.π 2) (C.π 0) (fun h => by have := C.π.injective h; contradiction)
  obtain ⟨mx2, hmx2⟩ := F.adj_shares σ (C.π 2) (C.π 1) (fun h => by have := C.π.injective h; contradiction)
  obtain ⟨mr, hmr⟩ := F.adj_shares σ (C.π 2) (C.π 3) (fun h => by have := C.π.injective h; contradiction)
  let mU := oppIdx F σ (C.π 2)
  have hmU : F.coneRays hi0 mU = C.URay := C.opp_y₁
  have hne_x1_r : mx1 ≠ mr := fun e => C.x₁_ne_y₂ (hmx1.symm.trans (e ▸ hmr))
  have hne_x1_x2 : mx1 ≠ mx2 := fun e => C.x₁_ne_x₂ (hmx1.symm.trans (e ▸ hmx2))
  have hne_x1_U : mx1 ≠ mU := fun e => C.U_ne_coneRay (C.π 0) (hmU.symm.trans (e.symm ▸ hmx1))
  have hne_r_x2 : mr ≠ mx2 := fun e => C.x₂_ne_y₂.symm (hmr.symm.trans (e ▸ hmx2))
  have hne_r_U : mr ≠ mU := fun e => C.U_ne_coneRay (C.π 3) (hmU.symm.trans (e.symm ▸ hmr))
  have hne_x2_U : mx2 ≠ mU := fun e => C.U_ne_coneRay (C.π 1) (hmU.symm.trans (e.symm ▸ hmx2))
  have hhi0_exhaust : ∀ l : Fin 4, l = mx1 ∨ l = mx2 ∨ l = mU ∨ l = mr := fun l => by
    let e := equivOfFour mx1 mx2 mU mr hne_x1_x2 hne_x1_U hne_x1_r hne_x2_U hne_r_x2.symm hne_r_U.symm
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, e k = l := ⟨e.symm l, Equiv.apply_symm_apply _ _⟩
    rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;> simp [e]
  have hhi0_chart : ∀ (q : Fin 4 → ℤ) (a1 a2 aU ar : ℤ),
      D L C.x₁Ray q = a1 → D L C.x₂Ray q = a2 → D L C.URay q = aU → D L C.y₂Ray q = ar →
      chartPt L hi0 (fun l => if l = mx1 then a1 else if l = mx2 then a2 else if l = mU then aU else ar) = q := by
    intro q a1 a2 aU ar ha1 ha2 haU har
    rw [← chartPt_coords L hi0 q]; congr 1; ext l
    rcases hhi0_exhaust l with rfl | rfl | rfl | rfl
    · simp only [ite_true]; rw [hmx1]; exact ha1.symm
    · simp only [hne_x1_x2.symm, ite_false, ite_true]; rw [hmx2]; exact ha2.symm
    · simp only [hne_x1_U.symm, hne_x2_U.symm, ite_false, ite_true]; rw [hmU]; exact haU.symm
    · simp only [hne_x1_r.symm, hne_r_x2, hne_r_U, ite_false]; rw [hmr]; exact har.symm
  -- Identify opposite ray along `mx1` (`V`, length `B_L`, slope `d₂`).
  have hopp_x1 := identify_twoface_opp_comp L hi0 hne_x1_r C.VRay (C.B L) C.d₂ (C.B_pos L)
    (fun q hq => by
      have hx20 : D L C.x₂Ray q = 0 := by
        change D L (F.coneRays σ (C.π 1)) q = 0; rw [← hmx2]; exact hq mx2 hne_x1_x2.symm hne_r_x2.symm
      rw [hmx1, hmr]; have hV := C.D_V L q; rw [hx20, hd1] at hV
      change D L C.VRay q = C.B L + C.d₂ * D L C.y₂Ray q - D L C.x₁Ray q; linarith)
    (by
      have hv1 := hhi1_vert L
      have hx1 : D L C.x₁Ray (L.vertex hi1) = C.B L := by
        rw [hv1]; simp [ComplementaryMarks4D.pt, ComplementaryMarks4D.x₁Ray]
      have hx2 : D L C.x₂Ray (L.vertex hi1) = 0 := by
        rw [hv1]; simp [ComplementaryMarks4D.pt, ComplementaryMarks4D.x₂Ray]
      have hy1 : D L C.y₁Ray (L.vertex hi1) = C.A L + C.b₁ * C.B L := by
        rw [hv1]; simp [ComplementaryMarks4D.pt, ComplementaryMarks4D.y₁Ray]
      have hr : D L C.y₂Ray (L.vertex hi1) = 0 := by
        rw [hv1]; simp [ComplementaryMarks4D.pt, ComplementaryMarks4D.y₂Ray]
      have hU : D L C.URay (L.vertex hi1) = 0 := by rw [C.D_U, hx1, hx2, hy1, hr]; ring
      have heq : chartPt L hi0 (fun l => if l = mx1 then C.B L else 0) = L.vertex hi1 := by
        convert hhi0_chart (L.vertex hi1) (C.B L) 0 0 0 hx1 hx2 hU hr using 2
        ext l; split_ifs <;> rfl
      rw [heq]; exact InP.vert L hi1)
  -- Identify opposite ray along `mr` (`y₁`, length `A_L`, slope `b₁`).
  have hopp_r := identify_twoface_opp_comp L hi0 hne_x1_r.symm C.y₁Ray (C.A L) C.b₁ (C.A_pos L)
    (fun q hq => by
      have hx20 : D L C.x₂Ray q = 0 := by
        change D L (F.coneRays σ (C.π 1)) q = 0; rw [← hmx2]; exact hq mx2 hne_r_x2.symm hne_x1_x2.symm
      have hU0 : D L C.URay q = 0 := by rw [← hmU]; exact hq mU hne_r_U.symm hne_x1_U.symm
      rw [hmx1, hmr]; have hU := C.D_U L q; rw [hU0, hx20] at hU
      change D L C.y₁Ray q = C.A L + C.b₁ * D L C.x₁Ray q - D L C.y₂Ray q; linarith)
    (by
      let τr := F.adj σ (C.π 3)
      have hx1 : D L C.x₁Ray (L.vertex τr) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 3) (C.π 0) (fun h => by have := C.π.injective h; contradiction)
        change D L (F.coneRays σ (C.π 0)) (L.vertex τr) = 0; rw [← hm]; exact D_tight L τr m
      have hx2 : D L C.x₂Ray (L.vertex τr) = 0 := by
        obtain ⟨m, hm⟩ := F.adj_shares σ (C.π 3) (C.π 1) (fun h => by have := C.π.injective h; contradiction)
        change D L (F.coneRays σ (C.π 1)) (L.vertex τr) = 0; rw [← hm]; exact D_tight L τr m
      have hU : D L C.URay (L.vertex τr) = 0 := by
        rw [← C.opp_y₂]; exact D_tight L τr (oppIdx F σ (C.π 3))
      have hr : D L C.y₂Ray (L.vertex τr) = C.A L := by
        rw [L.vertex_adj_eq σ (C.π 3), D_add, E_smul, C.edgeLength_y₂_eq_A]
        change D L (F.coneRays σ (C.π 3)) (L.vertex σ) - C.A L * intPairing (F.ray (F.coneRays σ (C.π 3))) (F.edgeStep σ (C.π 3)) = C.A L
        rw [D_tight, F.intPairing_coneRay_edgeStep]; simp
      have heq : chartPt L hi0 (fun l => if l = mr then C.A L else 0) = L.vertex τr := by
        convert hhi0_chart (L.vertex τr) 0 0 0 (C.A L) hx1 hx2 hU hr using 2
        ext l; rcases hhi0_exhaust l with rfl | rfl | rfl | rfl <;>
          simp [hne_x1_r, hne_x1_r.symm, hne_x1_x2.symm, hne_x1_U.symm, hne_x2_U.symm, hne_r_x2, hne_r_x2.symm, hne_r_U, hne_r_U.symm]
      rw [heq]; exact InP.vert L τr)
  have htop_inP : InP L (twoFacePt L hi0 mx1 mr 2 2) :=
    (smooth_twoface_polysq L hi0 hne_x1_r
      (by change 1 ≤ -E F (oppRay F hi0 mx1) (F.edgeStep hi0 mr); rw [hopp_x1.2.2]; exact hd2)
      (by change 1 ≤ -E F (oppRay F hi0 mr) (F.edgeStep hi0 mx1); rw [hopp_r.2.2]; exact hb1)).2.2.2.2.2.1
      2 2 (by omega) le_rfl (by omega) le_rfl
  set ptop := twoFacePt L hi0 mx1 mr 2 2
  have hptop_x1 : D L C.x₁Ray ptop = 2 := by
    change D L (F.coneRays σ (C.π 0)) ptop = 2; rw [← hmx1]; simp [ptop, twoFacePt, hi0]
  have hptop_r : D L C.y₂Ray ptop = 2 := by
    change D L (F.coneRays σ (C.π 3)) ptop = 2; rw [← hmr]; simp [ptop, twoFacePt, hi0, hne_x1_r.symm]
  have hptop_x2 : D L C.x₂Ray ptop = 0 := by
    change D L (F.coneRays σ (C.π 1)) ptop = 0; rw [← hmx2]; simp [ptop, twoFacePt, hi0, hne_x1_x2.symm, hne_r_x2.symm]
  have hptop_U : D L C.URay ptop = 0 := by
    rw [← hmU]; simp [ptop, twoFacePt, hne_x1_U.symm, hne_r_U.symm]
  have hptop_y1 : D L C.y₁Ray ptop = C.A L + 2 * C.b₁ - 2 := by
    have hU := C.D_U L ptop; rw [hptop_U, hptop_x1, hptop_x2, hptop_r] at hU; linarith
  have htop : C.ptR L 2 0 ((C.A L + 2 * C.b₁ - 2 : ℤ) : ℝ) 2 ∈ L.toSet := by
    change C.ptR L ((2 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((C.A L + 2 * C.b₁ - 2 : ℤ) : ℝ) ((2 : ℤ) : ℝ) ∈ L.toSet
    rw [← C.toReal_pt, C.pt_eq_of_slacks L hptop_x1 hptop_x2 hptop_y1 hptop_r]
    exact inP_iff.mp htop_inP
  -- Interpolate vertically along `y₁ ∈ [0, A_L + 2*b₁ - 2]` (since `A_L + 2*b₁ - 2 ≥ 1`).
  rcases hy1 with rfl | rfl
  · exact hbot
  · set topY : ℤ := C.A L + 2 * C.b₁ - 2
    have htopY1 : 1 ≤ topY := by have := C.A_pos L; omega
    have htopYr : (0 : ℝ) < (topY : ℝ) := by exact_mod_cast (by omega : 0 < topY)
    have htopYne : (topY : ℝ) ≠ 0 := ne_of_gt htopYr
    have h1le : (1 : ℝ) / (topY : ℝ) ≤ 1 := (div_le_one htopYr).mpr (by exact_mod_cast htopY1)
    have hcomb := C.ptR_convex hbot htop (sub_nonneg.mpr h1le) (div_nonneg zero_le_one (le_of_lt htopYr)) (by ring)
    convert hcomb using 1
    congr 1
    · ring
    · ring
    · rw [mul_zero, zero_add]; exact (one_div_mul_cancel htopYne).symm
    · ring

/-- **Proposition `common`, Case 2 (Exactly one zero slope: `b₁, b₂ ≥ 1, d₁ = 0, d₂ ≥ 1`):**
    Uses `compOneZero` with `comp_strip_of_d1_zero` (`H_r ≥ 3`), `marked_tri_depth_ge_five`,
    and `comp_one_zero_top_20`. -/
lemma comp_one_zero_box {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (C : ComplementaryMarks4D P Q σ)
    (hb1 : 1 ≤ C.b₁) (hb2 : 1 ≤ C.b₂) (hd1 : C.d₁ = 0) (hd2 : 1 ≤ C.d₂) :
    Split P Q z ∨ CompBoxAt P Q z σ := by
  have hbuild : ∀ (C' : ComplementaryMarks4D P Q σ),
      1 ≤ C'.b₁ → 1 ≤ C'.b₂ → C'.d₁ = 0 → 1 ≤ C'.d₂ →
      2 ≤ D (P.add Q) C'.x₁Ray z →
      Split P Q z ∨ CompBoxAt P Q z σ := by
    intro C' hb1' hb2' hd1' hd2' hHx1
    obtain ⟨_, _, _, _, _, _, _, hstrip_int, hHr_or⟩ :=
      comp_strip_of_d1_zero (z := z) C' (by omega) (by omega) hd1' hd2'
    rcases hHr_or hz with hsp | hHr3
    · exact Or.inl hsp
    · right
      have hmem_L : ∀ (L : SmoothPolytopeD F) (S : Finset (Fin 4)),
          InP L (chartPt L σ (fun j => compOneZero.pCorner S (C'.π.symm j))) := by
        intro L S
        set c := corner compOneZero.p_sh compOneZero.steps S
        obtain ⟨hc00, hc02, hc1, hX1, hX2, hc2, hc30, hc32, hrl, hru⟩ := compOneZero_corners S
        change 0 ≤ c 0 at hc00; change c 0 ≤ 2 at hc02; change c 1 = 0 ∨ c 1 = 1 at hc1
        change 1 ≤ c 0 + c 1 at hX1; change c 0 + c 1 ≤ 2 at hX2; change c 2 = 0 ∨ c 2 = 1 at hc2
        change 0 ≤ c 3 at hc30; change c 3 ≤ 2 at hc32
        change c 0 + c 1 - 1 ≤ c 3 at hrl; change c 3 ≤ c 0 + c 1 at hru
        have hpt_inP : InP L (C'.pt L (c 0) (c 1) (c 2) (c 3)) := by
          by_cases hr1 : c 3 ≤ 1
          · refine hstrip_int L (c 0) (c 1) (c 2) (c 3) hc30 hr1 hc00 (by omega) ?_ (by omega) ?_
            · have := C'.B_pos L; rcases hc1 with h | h <;> nlinarith
            · have := C'.A_pos L; rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> nlinarith
          · have hr2 : c 3 = 2 := by omega
            have hXeq : c 0 + c 1 = 2 := by omega
            rw [inP_iff, C'.toReal_pt, hr2]
            have h20 := comp_one_zero_top_20 C' hb1' hb2' hd1' hd2' L (c 2) hc2
            rcases hc1 with hc1_0 | hc1_1
            · have hc0_2 : c 0 = 2 := by omega
              simpa [hc0_2, hc1_0] using h20
            · have hc0_1 : c 0 = 1 := by omega
              have h02_sw := comp_one_zero_top_20 C'.swapX hb2' hb1' hd1' hd2' L (c 2) hc2
              have h02 : C'.ptR L 0 2 (c 2 : ℝ) 2 ∈ L.toSet := by
                convert h02_sw using 1
                unfold ComplementaryMarks4D.ptR; congr 1; ext j
                obtain ⟨k, rfl⟩ : ∃ k : Fin 4, C'.π k = j := ⟨C'.π.symm j, Equiv.apply_symm_apply _ _⟩
                have hsym : C'.swapX.π.symm (C'.π k) = Equiv.swap (0 : Fin 4) 1 k := by
                  change ((Equiv.swap (0 : Fin 4) 1).trans C'.π).symm (C'.π k) = _
                  rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]; rfl
                rw [Equiv.symm_apply_apply, hsym]
                rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;>
                  simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
                    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
              have hmid := C'.ptR_convex h20 h02 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
              convert hmid using 1
              simp only [hc0_1, hc1_1, Int.cast_one, Int.cast_ofNat]
              congr 1 <;> ring
        convert hpt_inP using 1
        unfold ComplementaryMarks4D.pt; congr 1; ext j
        rcases fin4_cases_eq (C'.π.symm j) with h | h | h | h <;> simp [h, c, BoxTemplate4.pCorner]
      refine ⟨compOneZero, C'.π, hmem_L P, hmem_L Q, fun k => ?_⟩
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · change 2 ≤ D (P.add Q) C'.x₁Ray z; exact hHx1
      · change 1 ≤ D (P.add Q) C'.x₂Ray z; exact hpos C'.x₂Ray
      · change 1 ≤ D (P.add Q) C'.y₁Ray z; exact hpos C'.y₁Ray
      · change 2 ≤ D (P.add Q) C'.y₂Ray z; omega
  rcases marked_tri_depth_ge_five hz C.triU with hsp | h5x
  · exact Or.inl hsp
  · change 5 ≤ D (P.add Q) C.x₁Ray z + D (P.add Q) C.x₂Ray z at h5x
    by_cases hx1 : 2 ≤ D (P.add Q) C.x₁Ray z
    · exact hbuild C hb1 hb2 hd1 hd2 hx1
    · exact hbuild C.swapX hb2 hb1 hd1 hd2 (by change 2 ≤ D (P.add Q) C.x₂Ray z; omega)

/-- **Proposition `common`, Case 3 (Two zero slopes: `b₁ = d₁ = 0, b₂ = c ≥ 1, d₂ = d ≥ 1`):**
    Uses Lemma `strip` in both directions (`H_s ≥ 3, H_r ≥ 3`), Lemma `fourpoly`
    (`fourpoly_rect_of_four_cones`), `compTwoZeroC2` (when `c ≥ 2` or `d ≥ 2`), and
    `compTwoZero11` + `hNarrow1` (when `c = d = 1`). -/
lemma comp_two_zero_box {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hNarrow1 : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) →
      (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D L r x = 2) →
      Split P Q z)
    (C : ComplementaryMarks4D P Q σ)
    (hb1 : C.b₁ = 0) (hc : 1 ≤ C.b₂) (hd1 : C.d₁ = 0) (hd : 1 ≤ C.d₂) :
    Split P Q z ∨ CompBoxAt P Q z σ := by
  -- Extract both strips, `H_r ≥ 3`, `H_s ≥ 3`, and the 4 cones for `fourpoly_rect_of_four_cones`.
  have hfour : ∀ (C' : ComplementaryMarks4D P Q σ),
      C'.b₁ = 0 → 1 ≤ C'.b₂ → C'.d₁ = 0 → 1 ≤ C'.d₂ →
      let π_db : Fin 4 ≃ Fin 4 :=
        (equivOfFour 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C'.π
      (Split P Q z ∨ (3 ≤ D (P.add Q) C'.x₂Ray z ∧ 3 ≤ D (P.add Q) C'.y₂Ray z)) ∧
      (∀ (L : SmoothPolytopeD F) (s u r v : ℤ),
        0 ≤ r → r ≤ 1 → 0 ≤ u → 0 ≤ s → u + s ≤ C'.B L + C'.d₂ * r →
        0 ≤ v → v ≤ C'.A L - r + C'.b₂ * s →
        InP L (chartPt L σ (fun j => ![s, u, r, v] (π_db.symm j)))) ∧
      (∀ (L : SmoothPolytopeD F) (s u r v : ℤ),
        1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 →
        0 ≤ u → u ≤ C'.B L + C'.d₂ * r - s →
        0 ≤ v → v ≤ C'.A L + C'.b₂ * s - r →
        InP L (chartPt L σ (fun j => ![s, u, r, v] (π_db.symm j)))) ∧
      (2 ≤ C'.b₂ → ∀ (L : SmoothPolytopeD F) (u v : ℤ),
        0 ≤ u → u ≤ C'.B L + 3 * C'.d₂ - 2 →
        0 ≤ v → v ≤ C'.A L + 2 * C'.b₂ - 3 →
        InP L (chartPt L σ (fun j => ![2, u, 3, v] (π_db.symm j)))) := by
    intro C' hb1' hc' hd1' hd' π_db
    obtain ⟨hi1_U, hi2_U, hhi1U_rays, _, hhi1U_vert, hhi2U_vert, _, hstripR, hHr_or⟩ :=
      comp_strip_of_d1_zero (z := z) C' (by omega) (by omega) hd1' hd'
    obtain ⟨_, hi2_V, _, _, _, hhi2V_vert, _, _, hHs_or⟩ :=
      comp_strip_of_d1_zero (z := z) C'.swapXY (by simp; omega) (by simp; omega) hb1' hc'
    have hpt_db : ∀ (L : SmoothPolytopeD F) (s u r v : ℤ),
        chartPt L σ (fun j => ![s, u, r, v] (π_db.symm j)) = C'.pt L u s v r := by
      intro L s u r v
      unfold ComplementaryMarks4D.pt; congr 1; ext j
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, C'.π k = j := ⟨C'.π.symm j, Equiv.apply_symm_apply _ _⟩
      have hsym : π_db.symm (C'.π k) =
          (equivOfFour 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm k := by
        dsimp only [π_db]; rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      rw [Equiv.symm_apply_apply, hsym]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;> rfl
    -- Build the 4 cones `σ00, σ10, σ01, σ11` and permute their ray order to `![s, u/V, r, v/U]`.
    let σ00 := σ
    let σ10 := F.adj σ (C'.π 0)
    let σ01 := F.adj σ (C'.π 2)
    let σ11 := hi1_U
    have hV_s : C'.VRay ≠ C'.x₂Ray := C'.V_ne_coneRay (C'.π 1)
    have hV_r : C'.VRay ≠ C'.y₂Ray := C'.V_ne_coneRay (C'.π 3)
    have hV_v : C'.VRay ≠ C'.y₁Ray := C'.V_ne_coneRay (C'.π 2)
    have hU_s : C'.URay ≠ C'.x₂Ray := C'.U_ne_coneRay (C'.π 1)
    have hU_u : C'.URay ≠ C'.x₁Ray := C'.U_ne_coneRay (C'.π 0)
    have hU_r : C'.URay ≠ C'.y₂Ray := C'.U_ne_coneRay (C'.π 3)
    have hU_ne_V : C'.URay ≠ C'.VRay := by
      intro heq
      have h1 : E F C'.URay (F.edgeStep σ (C'.π 2)) = 1 := by
        rw [← C'.opp_y₁]; exact E_oppRay_edgeStep F σ (C'.π 2)
      have h2 : -E F C'.VRay (F.edgeStep σ (C'.π 2)) = 0 := by rw [C'.E_V_y₁, hd1']
      rw [heq] at h1; omega
    have hσ10_s : ∃ m, F.coneRays σ10 m = C'.x₂Ray := by
      obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 0) (C'.π 1) (fun h => by have := C'.π.injective h; contradiction)
      exact ⟨m, hm⟩
    have hσ10_V : ∃ m, F.coneRays σ10 m = C'.VRay := ⟨oppIdx F σ (C'.π 0), C'.opp_x₁⟩
    have hσ10_r : ∃ m, F.coneRays σ10 m = C'.y₂Ray := by
      obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 0) (C'.π 3) (fun h => by have := C'.π.injective h; contradiction)
      exact ⟨m, hm⟩
    have hσ10_v : ∃ m, F.coneRays σ10 m = C'.y₁Ray := by
      obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 0) (C'.π 2) (fun h => by have := C'.π.injective h; contradiction)
      exact ⟨m, hm⟩
    have hσ01_s : ∃ m, F.coneRays σ01 m = C'.x₂Ray := by
      obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 2) (C'.π 1) (fun h => by have := C'.π.injective h; contradiction)
      exact ⟨m, hm⟩
    have hσ01_u : ∃ m, F.coneRays σ01 m = C'.x₁Ray := by
      obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 2) (C'.π 0) (fun h => by have := C'.π.injective h; contradiction)
      exact ⟨m, hm⟩
    have hσ01_r : ∃ m, F.coneRays σ01 m = C'.y₂Ray := by
      obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 2) (C'.π 3) (fun h => by have := C'.π.injective h; contradiction)
      exact ⟨m, hm⟩
    have hσ01_U : ∃ m, F.coneRays σ01 m = C'.URay := ⟨oppIdx F σ (C'.π 2), C'.opp_y₁⟩
    let p10 := conePermOfFour σ10 C'.x₂Ray C'.VRay C'.y₂Ray C'.y₁Ray hσ10_s hσ10_V hσ10_r hσ10_v
      hV_s.symm C'.x₂_ne_y₂ C'.x₂_ne_y₁ hV_r hV_v C'.y₁_ne_y₂.symm
    let p01 := conePermOfFour σ01 C'.x₂Ray C'.x₁Ray C'.y₂Ray C'.URay hσ01_s hσ01_u hσ01_r hσ01_U
      C'.x₁_ne_x₂.symm C'.x₂_ne_y₂ hU_s.symm C'.x₁_ne_y₂ hU_u.symm hU_r.symm
    let p11 := conePermOfFour σ11 C'.x₂Ray C'.VRay C'.y₂Ray C'.URay
      hhi1U_rays.2.1 hhi1U_rays.1 hhi1U_rays.2.2.2 hhi1U_rays.2.2.1
      hV_s.symm C'.x₂_ne_y₂ hU_s.symm hV_r hU_ne_V.symm hU_r.symm
    -- Pairwise distinctness of `σ00, σ10, σ01, σ11`.
    have h00_10 : σ00 ≠ σ10 := fun h => by
      have h1 : D P C'.VRay (P.vertex σ00) = C'.B P := by rw [← C'.opp_x₁]; exact D_oppRay_eq_edgeLength P σ (C'.π 0)
      have h2 : D P C'.VRay (P.vertex σ10) = 0 := by rw [← C'.opp_x₁]; exact D_tight P σ10 (oppIdx F σ (C'.π 0))
      rw [h] at h1; linarith [C'.B_pos P]
    have h00_01 : σ00 ≠ σ01 := fun h => by
      have h1 : D P C'.URay (P.vertex σ00) = C'.A P := by rw [← C'.opp_y₁]; exact D_oppRay_eq_edgeLength P σ (C'.π 2)
      have h2 : D P C'.URay (P.vertex σ01) = 0 := by rw [← C'.opp_y₁]; exact D_tight P σ01 (oppIdx F σ (C'.π 2))
      rw [h] at h1; linarith [C'.A_pos P]
    have h00_11 : σ00 ≠ σ11 := fun h => by
      have h1 : D P C'.URay (P.vertex σ00) = C'.A P := by rw [← C'.opp_y₁]; exact D_oppRay_eq_edgeLength P σ (C'.π 2)
      obtain ⟨mU, hmU⟩ := hhi1U_rays.2.2.1
      have h2 : D P C'.URay (P.vertex σ11) = 0 := by rw [← hmU]; exact D_tight P σ11 mU
      rw [h] at h1; linarith [C'.A_pos P]
    have h10_01 : σ10 ≠ σ01 := fun h => by
      obtain ⟨mv, hmv⟩ := hσ10_v
      have h1 : D P C'.y₁Ray (P.vertex σ10) = 0 := by rw [← hmv]; exact D_tight P σ10 mv
      have h2 : D P C'.y₁Ray (P.vertex σ01) = C'.A P := by
        rw [P.vertex_adj_eq σ (C'.π 2), D_add, E_smul]
        change D P (F.coneRays σ (C'.π 2)) (P.vertex σ) - C'.A P * intPairing (F.ray (F.coneRays σ (C'.π 2))) (F.edgeStep σ (C'.π 2)) = C'.A P
        rw [D_tight, F.intPairing_coneRay_edgeStep]; simp
      rw [h] at h1; linarith [C'.A_pos P]
    have h10_11 : σ10 ≠ σ11 := fun h => by
      obtain ⟨mv, hmv⟩ := hσ10_v
      have h1 : D P C'.y₁Ray (P.vertex σ10) = 0 := by rw [← hmv]; exact D_tight P σ10 mv
      have h2 : D P C'.y₁Ray (P.vertex σ11) = C'.A P := by
        rw [hhi1U_vert P, hb1', zero_mul, add_zero]
        simp [ComplementaryMarks4D.pt, ComplementaryMarks4D.y₁Ray]
      rw [h] at h1; linarith [C'.A_pos P]
    have h01_11 : σ01 ≠ σ11 := fun h => by
      obtain ⟨mu, hmu⟩ := hσ01_u
      have h1 : D P C'.x₁Ray (P.vertex σ01) = 0 := by rw [← hmu]; exact D_tight P σ01 mu
      have h2 : D P C'.x₁Ray (P.vertex σ11) = C'.B P := by
        rw [hhi1U_vert P]
        simp [ComplementaryMarks4D.pt, ComplementaryMarks4D.x₁Ray]
      rw [h] at h1; linarith [C'.B_pos P]
    let perm : F.ConeIdx → Equiv.Perm (Fin 4) := fun τ =>
      if τ = σ00 then π_db else if τ = σ10 then p10 else if τ = σ01 then p01 else if τ = σ11 then p11 else Equiv.refl (Fin 4)
    let F' := permuteFan F perm
    have hF'_00 : F'.coneRays σ00 = ![C'.x₂Ray, C'.x₁Ray, C'.y₂Ray, C'.y₁Ray] := by
      ext k; change F.coneRays σ00 (perm σ00 k) = _
      simp only [perm, ite_true, π_db]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl <;> rfl
    have hF'_10 : F'.coneRays σ10 = ![C'.x₂Ray, C'.VRay, C'.y₂Ray, C'.y₁Ray] := by
      have hp := conePermOfFour_apply σ10 C'.x₂Ray C'.VRay C'.y₂Ray C'.y₁Ray hσ10_s hσ10_V hσ10_r hσ10_v
        hV_s.symm C'.x₂_ne_y₂ C'.x₂_ne_y₁ hV_r hV_v C'.y₁_ne_y₂.symm
      ext k; change F.coneRays σ10 (perm σ10 k) = _
      simp only [perm, h00_10.symm, ite_false, ite_true]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2.1
      · exact hp.2.2.2
    have hF'_01 : F'.coneRays σ01 = ![C'.x₂Ray, C'.x₁Ray, C'.y₂Ray, C'.URay] := by
      have hp := conePermOfFour_apply σ01 C'.x₂Ray C'.x₁Ray C'.y₂Ray C'.URay hσ01_s hσ01_u hσ01_r hσ01_U
        C'.x₁_ne_x₂.symm C'.x₂_ne_y₂ hU_s.symm C'.x₁_ne_y₂ hU_u.symm hU_r.symm
      ext k; change F.coneRays σ01 (perm σ01 k) = _
      simp only [perm, h00_01.symm, h10_01.symm, ite_false, ite_true]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2.1
      · exact hp.2.2.2
    have hF'_11 : F'.coneRays σ11 = ![C'.x₂Ray, C'.VRay, C'.y₂Ray, C'.URay] := by
      have hp := conePermOfFour_apply σ11 C'.x₂Ray C'.VRay C'.y₂Ray C'.URay
        hhi1U_rays.2.1 hhi1U_rays.1 hhi1U_rays.2.2.2 hhi1U_rays.2.2.1
        hV_s.symm C'.x₂_ne_y₂ hU_s.symm hV_r hU_ne_V.symm hU_r.symm
      ext k; change F.coneRays σ11 (perm σ11 k) = _
      simp only [perm, h00_11.symm, h10_11.symm, h01_11.symm, ite_false, ite_true]
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2.1
      · exact hp.2.2.2
    have hfp_L : ∀ L : SmoothPolytopeD F,
        let L' := permutePolytope L perm
        (∀ s r u v : ℝ, 1 ≤ s → s ≤ 2 → 1 ≤ r → r ≤ 2 →
          0 ≤ u → u ≤ (C'.B L : ℝ) + (C'.d₂ : ℝ) * r - s →
          0 ≤ v → v ≤ (C'.A L : ℝ) + (C'.b₂ : ℝ) * s - r →
          chartPtR L' σ00 ![s, u, r, v] ∈ L'.toSet) ∧
        (2 ≤ C'.b₂ → ∀ u v : ℝ,
          0 ≤ u → u ≤ (C'.B L : ℝ) + 3 * (C'.d₂ : ℝ) - 2 →
          0 ≤ v → v ≤ (C'.A L : ℝ) + 2 * (C'.b₂ : ℝ) - 3 →
          chartPtR L' σ00 ![2, u, 3, v] ∈ L'.toSet) := by
      intro L L'
      have hchart_L' : ∀ a0 a1 a2 a3 : ℤ, chartPt L' σ00 ![a0, a1, a2, a3] = C'.pt L a1 a0 a3 a2 := by
        intro a0 a1 a2 a3
        rw [chartPt_permutePolytope]
        simp only [perm, ite_true]
        exact hpt_db L a0 a1 a2 a3
      refine fourpoly_rect_of_four_cones (F := F') L' σ00 σ10 σ01 σ11
        C'.x₂Ray C'.x₁Ray C'.y₂Ray C'.y₁Ray C'.URay C'.VRay
        (C'.A_pos L) (C'.B_pos L) hc' hd' hF'_00 hF'_10 hF'_01 hF'_11
        (fun p => by have h := C'.D_U L p; rw [hb1'] at h; dsimp only [L']; simp only [D_permutePolytope]; linarith)
        (fun p => by have h := C'.D_V L p; rw [hd1'] at h; dsimp only [L']; simp only [D_permutePolytope]; linarith)
        ?_ ?_ ?_ ?_
      · -- `(B, 0, 0, 0) = L.vertex (F.adj σ (C'.π 1))`
        rw [hchart_L']; refine (inP_permutePolytope perm).mpr ?_
        have hv : L.vertex (F.adj σ (C'.π 1)) = C'.pt L 0 (C'.B L) 0 0 := by
          refine (C'.pt_eq_of_slacks L ?_ ?_ ?_ ?_).symm
          · obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 1) (C'.π 0) (fun h => by have := C'.π.injective h; contradiction)
            change D L (F.coneRays σ (C'.π 0)) _ = 0; rw [← hm]; exact D_tight L _ m
          · rw [L.vertex_adj_eq σ (C'.π 1), D_add, E_smul, C'.edgeLength_x₂_eq_B]
            change D L (F.coneRays σ (C'.π 1)) (L.vertex σ) - C'.B L * intPairing (F.ray (F.coneRays σ (C'.π 1))) (F.edgeStep σ (C'.π 1)) = C'.B L
            rw [D_tight, F.intPairing_coneRay_edgeStep]; simp
          · obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 1) (C'.π 2) (fun h => by have := C'.π.injective h; contradiction)
            change D L (F.coneRays σ (C'.π 2)) _ = 0; rw [← hm]; exact D_tight L _ m
          · obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 1) (C'.π 3) (fun h => by have := C'.π.injective h; contradiction)
            change D L (F.coneRays σ (C'.π 3)) _ = 0; rw [← hm]; exact D_tight L _ m
        rw [← hv]; exact InP.vert L _
      · -- `(0, 0, A, 0) = L.vertex (F.adj σ (C'.π 3))`
        rw [hchart_L']; refine (inP_permutePolytope perm).mpr ?_
        have hv : L.vertex (F.adj σ (C'.π 3)) = C'.pt L 0 0 0 (C'.A L) := by
          refine (C'.pt_eq_of_slacks L ?_ ?_ ?_ ?_).symm
          · obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 3) (C'.π 0) (fun h => by have := C'.π.injective h; contradiction)
            change D L (F.coneRays σ (C'.π 0)) _ = 0; rw [← hm]; exact D_tight L _ m
          · obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 3) (C'.π 1) (fun h => by have := C'.π.injective h; contradiction)
            change D L (F.coneRays σ (C'.π 1)) _ = 0; rw [← hm]; exact D_tight L _ m
          · obtain ⟨m, hm⟩ := F.adj_shares σ (C'.π 3) (C'.π 2) (fun h => by have := C'.π.injective h; contradiction)
            change D L (F.coneRays σ (C'.π 2)) _ = 0; rw [← hm]; exact D_tight L _ m
          · rw [L.vertex_adj_eq σ (C'.π 3), D_add, E_smul, C'.edgeLength_y₂_eq_A]
            change D L (F.coneRays σ (C'.π 3)) (L.vertex σ) - C'.A L * intPairing (F.ray (F.coneRays σ (C'.π 3))) (F.edgeStep σ (C'.π 3)) = C'.A L
            rw [D_tight, F.intPairing_coneRay_edgeStep]; simp
        rw [← hv]; exact InP.vert L _
      · -- `(B, 0, 0, A + c*B) = L.vertex hi2_U`
        rw [hchart_L']; refine (inP_permutePolytope perm).mpr ?_
        rw [← hhi2U_vert L]; exact InP.vert L hi2_U
      · -- `(0, B + d*A, A, 0) = L.vertex hi2_V`
        rw [hchart_L']; refine (inP_permutePolytope perm).mpr ?_
        have hv : L.vertex hi2_V = C'.pt L (C'.B L + C'.d₂ * C'.A L) 0 0 (C'.A L) := by
          have h := hhi2V_vert L
          rw [h]; unfold ComplementaryMarks4D.pt; congr 1; ext j
          obtain ⟨k, rfl⟩ : ∃ k : Fin 4, C'.π k = j := ⟨C'.π.symm j, Equiv.apply_symm_apply _ _⟩
          have hsym : C'.swapXY.π.symm (C'.π k) =
              (equivOfFour 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm k := by
            change ((equivOfFour 2 3 0 1 _ _ _ _ _ _).trans C'.π).symm (C'.π k) = _
            rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
          rw [Equiv.symm_apply_apply, hsym]
          have hA : C'.swapXY.A L = C'.B L := rfl
          have hB : C'.swapXY.B L = C'.A L := rfl
          have he0 : (equivOfFour 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm 0 = 2 := by decide
          have he1 : (equivOfFour 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm 1 = 3 := by decide
          have he2 : (equivOfFour 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm 2 = 0 := by decide
          have he3 : (equivOfFour 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm 3 = 1 := by decide
          rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
          · simp [he0, hA, hB]
          · simp [he1]
          · simp [he2]
          · simp [he3, hB]
        rw [← hv]; exact InP.vert L hi2_V
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hHr_or hz with hsp | hHr3
      · exact Or.inl hsp
      · rcases hHs_or hz with hsp | hHs3
        · exact Or.inl hsp
        · exact Or.inr ⟨hHs3, hHr3⟩
    · intro L s u r v hr0 hr1 hu0 hs0 hus hv0 hvle
      rw [hpt_db]
      exact hstripR L u s v r hr0 hr1 hu0 hs0 hus hv0 (by rw [hb1', zero_mul, add_zero]; exact hvle)
    · intro L s u r v hs1 hs2 hr1 hr2 hu0 hule hv0 hvle
      have hmem := (mem_toSet_permutePolytope perm).mp ((hfp_L L).1 (s : ℝ) (r : ℝ) (u : ℝ) (v : ℝ)
        (by exact_mod_cast hs1) (by exact_mod_cast hs2) (by exact_mod_cast hr1) (by exact_mod_cast hr2)
        (by exact_mod_cast hu0) (by exact_mod_cast hule) (by exact_mod_cast hv0) (by exact_mod_cast hvle))
      rw [chartPtR_permutePolytope] at hmem
      simp only [perm, ite_true] at hmem
      rw [inP_iff, toReal_chartPt]
      convert hmem using 1; congr 1; ext j
      rcases fin4_cases_eq (π_db.symm j) with h | h | h | h <;> simp [h]
    · intro hc2 L u v hu0 hule hv0 hvle
      have hmem := (mem_toSet_permutePolytope perm).mp ((hfp_L L).2 hc2 (u : ℝ) (v : ℝ)
        (by exact_mod_cast hu0) (by exact_mod_cast hule) (by exact_mod_cast hv0) (by exact_mod_cast hvle))
      rw [chartPtR_permutePolytope] at hmem
      simp only [perm, ite_true] at hmem
      rw [inP_iff, toReal_chartPt]
      convert hmem using 1; congr 1; ext j
      rcases fin4_cases_eq (π_db.symm j) with h | h | h | h <;> simp [h]
  -- Subcase 3a: `c ≥ 2` (or symmetrically `d ≥ 2` via `C.swapXY`).
  have hcase_c2 : ∀ (C' : ComplementaryMarks4D P Q σ),
      C'.b₁ = 0 → 2 ≤ C'.b₂ → C'.d₁ = 0 → 1 ≤ C'.d₂ →
      Split P Q z ∨ CompBoxAt P Q z σ := by
    intro C' hb1' hc2' hd1' hd'
    let π_db : Fin 4 ≃ Fin 4 :=
      (equivOfFour 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C'.π
    obtain ⟨h33, hstripR, hsq, h23⟩ := hfour C' hb1' (by omega) hd1' hd'
    rcases h33 with hsp | ⟨hHs3, hHr3⟩
    · exact Or.inl hsp
    · right
      have hmem_L : ∀ (L : SmoothPolytopeD F) (S : Finset (Fin 4)),
          InP L (chartPt L σ (fun j => compTwoZeroC2.pCorner S (π_db.symm j))) := by
        intro L S
        set c := corner compTwoZeroC2.p_sh compTwoZeroC2.steps S
        obtain ⟨hu, hv, hsr⟩ := compTwoZeroC2_corners S
        change c 1 = 0 ∨ c 1 = 1 at hu; change c 3 = 0 ∨ c 3 = 1 at hv
        change (c 0 = 0 ∧ c 2 = 0) ∨ (c 0 = 1 ∧ c 2 = 1) ∨ (c 0 = 1 ∧ c 2 = 2) ∨ (c 0 = 2 ∧ c 2 = 3) at hsr
        have hA := C'.A_pos L; have hB := C'.B_pos L
        have hvec : (fun j => compTwoZeroC2.pCorner S (π_db.symm j)) = (fun j => ![c 0, c 1, c 2, c 3] (π_db.symm j)) := by
          ext j; rcases fin4_cases_eq (π_db.symm j) with h | h | h | h <;> simp [h, c, BoxTemplate4.pCorner]
        rw [hvec]
        rcases hsr with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩
        · rw [h0, h2]; exact hstripR L 0 (c 1) 0 (c 3) le_rfl zero_le_one (by omega) le_rfl (by omega) (by omega) (by omega)
        · rw [h0, h2]; exact hsq L 1 (c 1) 1 (c 3) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [h0, h2]; exact hsq L 1 (c 1) 2 (c 3) le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
        · rw [h0, h2]; exact h23 hc2' L (c 1) (c 3) (by omega) (by omega) (by omega) (by omega)
      refine ⟨compTwoZeroC2, π_db, hmem_L P, hmem_L Q, fun k => ?_⟩
      rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
      · change 2 ≤ D (P.add Q) C'.x₂Ray z; omega
      · change 1 ≤ D (P.add Q) C'.x₁Ray z; exact hpos C'.x₁Ray
      · change 3 ≤ D (P.add Q) C'.y₂Ray z; omega
      · change 1 ≤ D (P.add Q) C'.y₁Ray z; exact hpos C'.y₁Ray
  by_cases hc2 : 2 ≤ C.b₂
  · exact hcase_c2 C hb1 hc2 hd1 hd
  · by_cases hd2 : 2 ≤ C.d₂
    · exact hcase_c2 C.swapXY hd1 hd2 hb1 hc
    · -- Subcase 3b: `c = 1 ∧ d = 1`.
      have hc1 : C.b₂ = 1 := by omega
      have hd1_eq : C.d₂ = 1 := by omega
      -- Exclude `A_L = B_L = 1` on either side via `hNarrow1` (`U + V + u + v = A_L + B_L`).
      have hU_ne_V : C.URay ≠ C.VRay := by
        intro heq
        have h1 : E F C.URay (F.edgeStep σ (C.π 2)) = 1 := by
          rw [← C.opp_y₁]; exact E_oppRay_edgeStep F σ (C.π 2)
        have h2 : -E F C.VRay (F.edgeStep σ (C.π 2)) = 0 := by rw [C.E_V_y₁, hd1]
        rw [heq] at h1; omega
      have hnot11 : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) → C.A L = 1 → C.B L = 1 → Split P Q z := by
        intro L hL hA1 hB1
        let M : Finset F.RayIdx := {C.URay, C.VRay, C.x₁Ray, C.y₁Ray}
        have h1 : C.URay ∉ ({C.VRay, C.x₁Ray, C.y₁Ray} : Finset F.RayIdx) := by
          simp [hU_ne_V, ComplementaryMarks4D.x₁Ray, ComplementaryMarks4D.y₁Ray,
            C.U_ne_coneRay (C.π 0), C.U_ne_coneRay (C.π 2)]
        have h2 : C.VRay ∉ ({C.x₁Ray, C.y₁Ray} : Finset F.RayIdx) := by
          simp [ComplementaryMarks4D.x₁Ray, ComplementaryMarks4D.y₁Ray,
            C.V_ne_coneRay (C.π 0), C.V_ne_coneRay (C.π 2)]
        have h3 : C.x₁Ray ∉ ({C.y₁Ray} : Finset F.RayIdx) := by simp [C.x₁_ne_y₁]
        have hcard : M.card = 4 := by
          dsimp only [M]
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
            Finset.card_insert_of_notMem h3, Finset.card_singleton]
        refine hNarrow1 L hL ⟨M, by omega, fun q => ?_⟩
        dsimp only [M]
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
        have hU := C.D_U L q; have hV := C.D_V L q
        rw [hA1, hb1, hc1] at hU; rw [hB1, hd1, hd1_eq] at hV
        linarith
      by_cases hP11 : C.A P = 1 ∧ C.B P = 1
      · exact Or.inl (hnot11 P (Or.inl rfl) hP11.1 hP11.2)
      · by_cases hQ11 : C.A Q = 1 ∧ C.B Q = 1
        · exact Or.inl (hnot11 Q (Or.inr rfl) hQ11.1 hQ11.2)
        · -- Now either `(2 ≤ A_P, B_P = 1, A_Q = 1, 2 ≤ B_Q)` (use `compTwoZero11`)
          -- or `(A_P = 1, 2 ≤ B_P, 2 ≤ A_Q, B_Q = 1)` (use `compTwoZero11.swap`).
          let π_db : Fin 4 ≃ Fin 4 :=
            (equivOfFour 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans C.π
          obtain ⟨h33, hstripR, hsq, _⟩ := hfour C hb1 hc hd1 hd
          rcases h33 with hsp | ⟨hHs3, hHr3⟩
          · exact Or.inl hsp
          · right
            have hmem_pBox : ∀ (L : SmoothPolytopeD F), 2 ≤ C.A L → C.B L = 1 →
                ∀ S : Finset (Fin 4),
                  InP L (chartPt L σ (fun j => compTwoZero11.pCorner S (π_db.symm j))) := by
              intro L hAL2 hBL1 S
              set c := corner compTwoZero11.p_sh compTwoZero11.steps S
              obtain ⟨hu, hv, hsr⟩ := compTwoZero11_pCorners S
              change c 1 = 0 ∨ c 1 = 1 at hu; change c 3 = 0 ∨ c 3 = 1 at hv
              change (c 0 = 0 ∧ c 2 = 0) ∨ (c 0 = 0 ∧ c 2 = 1) ∨ (c 0 = 1 ∧ c 2 = 1) ∨ (c 0 = 1 ∧ c 2 = 2) at hsr
              have hvec : (fun j => compTwoZero11.pCorner S (π_db.symm j)) = (fun j => ![c 0, c 1, c 2, c 3] (π_db.symm j)) := by
                ext j; rcases fin4_cases_eq (π_db.symm j) with h | h | h | h <;> simp [h, c, BoxTemplate4.pCorner]
              rw [hvec]
              rcases hsr with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩
              · rw [h0, h2]; exact hstripR L 0 (c 1) 0 (c 3) le_rfl zero_le_one (by omega) le_rfl (by omega) (by omega) (by omega)
              · rw [h0, h2]; exact hstripR L 0 (c 1) 1 (c 3) zero_le_one le_rfl (by omega) le_rfl (by omega) (by omega) (by omega)
              · rw [h0, h2]; exact hsq L 1 (c 1) 1 (c 3) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
              · rw [h0, h2]; exact hsq L 1 (c 1) 2 (c 3) le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
            have hmem_qBox : ∀ (L : SmoothPolytopeD F), C.A L = 1 → 2 ≤ C.B L →
                ∀ S : Finset (Fin 4),
                  InP L (chartPt L σ (fun j => compTwoZero11.qCorner S (π_db.symm j))) := by
              intro L hAL1 hBL2 S
              set c := corner compTwoZero11.q_sh compTwoZero11.steps S
              obtain ⟨hu, hv, hsr⟩ := compTwoZero11_qCorners S
              change c 1 = 0 ∨ c 1 = 1 at hu; change c 3 = 0 ∨ c 3 = 1 at hv
              change (c 0 = 1 ∧ c 2 = 0) ∨ (c 0 = 1 ∧ c 2 = 1) ∨ (c 0 = 2 ∧ c 2 = 1) ∨ (c 0 = 2 ∧ c 2 = 2) at hsr
              have hvec : (fun j => compTwoZero11.qCorner S (π_db.symm j)) = (fun j => ![c 0, c 1, c 2, c 3] (π_db.symm j)) := by
                ext j; rcases fin4_cases_eq (π_db.symm j) with h | h | h | h <;> simp [h, c, BoxTemplate4.qCorner]
              rw [hvec]
              rcases hsr with ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h2⟩
              · rw [h0, h2]; exact hstripR L 1 (c 1) 0 (c 3) le_rfl zero_le_one (by omega) zero_le_one (by omega) (by omega) (by omega)
              · rw [h0, h2]; exact hsq L 1 (c 1) 1 (c 3) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
              · rw [h0, h2]; exact hsq L 2 (c 1) 1 (c 3) (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
              · rw [h0, h2]; exact hsq L 2 (c 1) 2 (c 3) (by omega) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
            have hcost : ∀ k : Fin 4, compTwoZero11.cost k ≤ D (P.add Q) (F.coneRays σ (π_db k)) z := by
              intro k
              rcases fin4_cases_eq k with rfl | rfl | rfl | rfl
              · change 2 ≤ D (P.add Q) C.x₂Ray z; omega
              · change 1 ≤ D (P.add Q) C.x₁Ray z; exact hpos C.x₁Ray
              · change 2 ≤ D (P.add Q) C.y₂Ray z; omega
              · change 1 ≤ D (P.add Q) C.y₁Ray z; exact hpos C.y₁Ray
            have hAP := C.A_pos P; have hAQ := C.A_pos Q
            have hBP := C.B_pos P; have hBQ := C.B_pos Q
            have hUmark : C.A P = 1 ∨ C.A Q = 1 := C.marked_U
            have hVmark : C.B P = 1 ∨ C.B Q = 1 := C.marked_V
            by_cases hAP2 : 2 ≤ C.A P
            · have hAQ1 : C.A Q = 1 := by omega
              have hBQ2 : 2 ≤ C.B Q := by omega
              have hBP1 : C.B P = 1 := by omega
              exact ⟨compTwoZero11, π_db, hmem_pBox P hAP2 hBP1, hmem_qBox Q hAQ1 hBQ2, hcost⟩
            · have hAP1 : C.A P = 1 := by omega
              have hBP2 : 2 ≤ C.B P := by omega
              have hBQ1 : C.B Q = 1 := by omega
              have hAQ2 : 2 ≤ C.A Q := by omega
              exact ⟨compTwoZero11.swap, π_db, hmem_qBox P hAP1 hBP2, hmem_pBox Q hAQ2 hBQ1, hcost⟩

/-- **Proposition `common` (Section 8 of `Oda_4D_Simplified.tex`):**
    At any maximal cone `σ` on two complementary marked triangles outside marked tetrahedra,
    assuming Proposition `narrow`(1) (`hNarrow1`), every lattice point `z ∈ (P + Q) ∩ ℤ^4`
    either splits (`Split P Q z`) or admits a local unimodular 4D box placement at `σ`
    (`CompBoxAt P Q z σ`). -/
theorem complementary_marks_box_or_split {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx}
    (hz : InP (P.add Q) z)
    (hNarrow1 : ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) →
      (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D L r x = 2) →
      Split P Q z)
    (C : ComplementaryMarks4D P Q σ) :
    Split P Q z ∨ CompBoxAt P Q z σ := by
  by_cases h0 : ∃ r : F.RayIdx, D (P.add Q) r z = 0
  · obtain ⟨r, hr⟩ := h0
    exact Or.inl (depth_zero_split_4d P Q r z hz hr)
  · push Not at h0
    have hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z := fun r => by
      have := hz r; have := h0 r; omega
    rcases marked_tri_slopes_pos_or_split hz C.triU with hsp | ⟨hb1, hb2, hbu⟩
    · exact Or.inl hsp
    · rcases marked_tri_slopes_pos_or_split hz C.triV with hsp | ⟨hd1, hd2, hdv⟩
      · exact Or.inl hsp
      · change 0 ≤ C.b₁ at hb1; change 0 ≤ C.b₂ at hb2; change 1 ≤ C.b₁ + C.b₂ at hbu
        change 0 ≤ C.d₁ at hd1; change 0 ≤ C.d₂ at hd2; change 1 ≤ C.d₁ + C.d₂ at hdv
        by_cases hb1_0 : C.b₁ = 0
        · have hb2_1 : 1 ≤ C.b₂ := by omega
          by_cases hd1_0 : C.d₁ = 0
          · exact comp_two_zero_box hz hpos hNarrow1 C hb1_0 hb2_1 hd1_0 (by omega)
          · by_cases hd2_0 : C.d₂ = 0
            · exact comp_two_zero_box hz hpos hNarrow1 C.swapY hb1_0 hb2_1 hd2_0 (by simp; omega)
            · exact comp_one_zero_box hz hpos C.swapXY (by simp; omega) (by simp; omega) hb1_0 hb2_1
        · by_cases hb2_0 : C.b₂ = 0
          · have hb1_1 : 1 ≤ C.b₁ := by omega
            by_cases hd1_0 : C.d₁ = 0
            · exact comp_two_zero_box hz hpos hNarrow1 C.swapX hb2_0 hb1_1 hd1_0 (by simp; omega)
            · by_cases hd2_0 : C.d₂ = 0
              · exact comp_two_zero_box hz hpos hNarrow1 C.swapX.swapY hb2_0 hb1_1 hd2_0 (by simp; omega)
              · exact comp_one_zero_box hz hpos C.swapX.swapXY (by simp; omega) (by simp; omega) hb2_0 hb1_1
          · by_cases hd1_0 : C.d₁ = 0
            · exact comp_one_zero_box hz hpos C (by omega) (by omega) hd1_0 (by omega)
            · by_cases hd2_0 : C.d₂ = 0
              · exact comp_one_zero_box hz hpos C.swapY (by simp; omega) (by simp; omega) hd2_0 (by simp; omega)
              · exact comp_no_zero_box hz hpos C (by omega) (by omega) (by omega) (by omega)

end ComplementaryMarks

end Oda4D

