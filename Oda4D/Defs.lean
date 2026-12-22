/-
  Oda4D/Defs.lean
  Dimension-generic smooth complete fans, smooth lattice polytopes, incident slack charts,
  arbitrary-dimension `2^d`-corner box containment, and Proposition 2.2 (`box_criterion_chart`)
  with independent translations — directly backed by `CommonFan.weighted_local_criterion`.
-/
import CommonFan.WeightedLocal
import CommonFan.Defs

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right
  latticeBox boxDiag basis_rank weighted_local_criterion
  mem_convexHull_range_iff_exists_weights)

/-- Unimodular integer inverse of a `d × d` matrix `A` with `|det A| = 1`. -/
def unimodInv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  A.det • A.adjugate

lemma mul_unimodInv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hdet : |A.det| = 1) :
    A * unimodInv A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> simp [h]
  calc A * unimodInv A = A.det • (A * A.adjugate) := by rw [unimodInv, mul_smul_comm]
    _ = A.det • (A.det • (1 : Matrix (Fin d) (Fin d) ℤ)) := by rw [Matrix.mul_adjugate]
    _ = (A.det * A.det) • (1 : Matrix (Fin d) (Fin d) ℤ) := by rw [smul_smul]
    _ = 1 := by rw [hsq, one_smul]

lemma unimodInv_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hdet : |A.det| = 1) :
    unimodInv A * A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> simp [h]
  calc unimodInv A * A = A.det • (A.adjugate * A) := by rw [unimodInv, smul_mul_assoc]
    _ = A.det • (A.det • (1 : Matrix (Fin d) (Fin d) ℤ)) := by rw [Matrix.adjugate_mul]
    _ = (A.det * A.det) • (1 : Matrix (Fin d) (Fin d) ℤ) := by rw [smul_smul]
    _ = 1 := by rw [hsq, one_smul]

lemma intPairing_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (u : Fin d → ℤ) (f : ι → Fin d → ℤ) :
    intPairing u (∑ i ∈ s, f i) = ∑ i ∈ s, intPairing u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intPairing]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, intPairing_add_right, ih, Finset.sum_insert ha]

lemma intPairing_neg_right {d : ℕ} (u x : Fin d → ℤ) :
    intPairing u (-x) = -intPairing u x := by
  simp [intPairing, Finset.sum_neg_distrib]

lemma toReal_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℤ) :
    toReal (∑ i ∈ s, f i) = ∑ i ∈ s, toReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toReal_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, toReal_add, ih, Finset.sum_insert ha]

/-- A complete smooth `d`-dimensional outer normal fan `Σ` in `N_ℝ ≃ ℝ^d`. -/
structure SmoothFanD (d : ℕ) where
  RayIdx : Type
  ConeIdx : Type
  [rayFintype : Fintype RayIdx]
  [coneFintype : Fintype ConeIdx]
  [rayDecEq : DecidableEq RayIdx]
  [coneDecEq : DecidableEq ConeIdx]
  [coneNonempty : Nonempty ConeIdx]
  ray : RayIdx → (Fin d → ℤ)
  coneRays : ConeIdx → Fin d → RayIdx
  cone_unimod : ∀ σ, |(Matrix.of (fun j k => ray (coneRays σ j) k)).det| = 1
  complete : ∀ w : Fin d → ℝ, ∃ σ : ConeIdx, ∃ c : Fin d → ℝ,
    (∀ j, 0 ≤ c j) ∧ w = ∑ j : Fin d, c j • toReal (ray (coneRays σ j))
  ray_in_cone : ∀ i : RayIdx, ∃ σ : ConeIdx, ∃ j : Fin d, coneRays σ j = i
  adj : ConeIdx → Fin d → ConeIdx
  adj_shares : ∀ σ j (l : Fin d), l ≠ j → ∃ m : Fin d, coneRays (adj σ j) m = coneRays σ l
  adj_not_mem : ∀ σ j (m : Fin d), coneRays (adj σ j) m ≠ coneRays σ j
  adj_opp_pairing : ∀ σ j, ∃ opp : Fin d,
    (∀ l, coneRays σ l ≠ coneRays (adj σ j) opp) ∧
    intPairing (ray (coneRays (adj σ j) opp))
      (fun k => -(unimodInv (Matrix.of (fun a b => ray (coneRays σ a) b)) k j)) = 1

attribute [instance] SmoothFanD.rayFintype SmoothFanD.coneFintype
  SmoothFanD.rayDecEq SmoothFanD.coneDecEq SmoothFanD.coneNonempty

namespace SmoothFanD

variable {d : ℕ}

/-- The `d × d` unimodular matrix whose rows are the rays of maximal cone `σ`. -/
def coneMatrix (F : SmoothFanD d) (σ : F.ConeIdx) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of (fun j k => F.ray (F.coneRays σ j) k)

/-- The `d` rays of a maximal cone are pairwise distinct. -/
lemma coneRays_injective (F : SmoothFanD d) (σ : F.ConeIdx) :
    Function.Injective (F.coneRays σ) := by
  intro j1 j2 h
  by_contra hne
  have hdet0 : (F.coneMatrix σ).det = 0 :=
    Matrix.det_zero_of_row_eq hne (by ext k; simp [coneMatrix, h])
  have hunim : |(F.coneMatrix σ).det| = 1 := F.cone_unimod σ
  rw [hdet0] at hunim
  norm_num at hunim

/-- Primitive inward edge step `e_{σ, j} ∈ ℤ^d` at maximal cone `σ` releasing ray `j`. -/
def edgeStep (F : SmoothFanD d) (σ : F.ConeIdx) (j : Fin d) : Fin d → ℤ :=
  fun k => -(unimodInv (F.coneMatrix σ) k j)

lemma intPairing_coneRay_edgeStep (F : SmoothFanD d) (σ : F.ConeIdx) (l j : Fin d) :
    intPairing (F.ray (F.coneRays σ l)) (F.edgeStep σ j) = if l = j then -1 else 0 := by
  have hmul := mul_unimodInv (F.cone_unimod σ)
  have hentry := congrFun (congrFun hmul l) j
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at hentry
  dsimp [intPairing, edgeStep]
  have hneg : ∑ k : Fin d, F.ray (F.coneRays σ l) k * -(unimodInv (F.coneMatrix σ) k j)
      = -(∑ k : Fin d, F.ray (F.coneRays σ l) k * unimodInv (F.coneMatrix σ) k j) := by
    simp [mul_neg, Finset.sum_neg_distrib]
  rw [hneg]
  change -(∑ k : Fin d, (F.coneMatrix σ) l k * unimodInv (F.coneMatrix σ) k j) = _
  have hentry' : ∑ k : Fin d, F.coneMatrix σ l k * unimodInv (F.coneMatrix σ) k j
      = if l = j then 1 else 0 := by
    simpa [coneMatrix] using hentry
  rw [hentry']
  split_ifs <;> norm_num

/-- Every integer vector expands uniquely in the unimodular inward edge basis at `σ`. -/
lemma expand_in_edgeBasis (F : SmoothFanD d) (σ : F.ConeIdx) (x : Fin d → ℤ) :
    x = ∑ j : Fin d, (-intPairing (F.ray (F.coneRays σ j)) x) • F.edgeStep σ j := by
  have hmul := unimodInv_mul (F.cone_unimod σ)
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeStep, intPairing]
  have h1 : ∑ j : Fin d, -(∑ m : Fin d, F.ray (F.coneRays σ j) m * x m) *
      -(unimodInv (F.coneMatrix σ) k j)
      = ∑ m : Fin d, (∑ j : Fin d, unimodInv (F.coneMatrix σ) k j * F.coneMatrix σ j m) * x m := by
    simp only [neg_mul, mul_neg, neg_neg, Finset.sum_mul, coneMatrix, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : ∀ m : Fin d,
      ∑ j : Fin d, unimodInv (F.coneMatrix σ) k j * F.coneMatrix σ j m
        = if k = m then 1 else 0 := by
    intro m
    have hm := congrFun (congrFun hmul k) m
    simpa [coneMatrix, Matrix.mul_apply, Matrix.one_apply] using hm
  simp [h2]

/-- Every real vector expands uniquely in the inward edge basis at `σ`. -/
lemma expand_real_in_edgeBasis (F : SmoothFanD d) (σ : F.ConeIdx) (x : Fin d → ℝ) :
    x = ∑ j : Fin d, (-pairing (toReal (F.ray (F.coneRays σ j))) x) • toReal (F.edgeStep σ j) := by
  have hmul := unimodInv_mul (F.cone_unimod σ)
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal, edgeStep, pairing]
  have h1 : ∑ j : Fin d, -(∑ m : Fin d, (F.ray (F.coneRays σ j) m : ℝ) * x m) *
      ((-(unimodInv (F.coneMatrix σ) k j) : ℤ) : ℝ)
      = ∑ m : Fin d, (∑ j : Fin d,
          (unimodInv (F.coneMatrix σ) k j : ℝ) * (F.coneMatrix σ j m : ℝ)) * x m := by
    simp only [Int.cast_neg, neg_mul, mul_neg, neg_neg, Finset.sum_mul, coneMatrix, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : ∀ m : Fin d,
      ∑ j : Fin d, (unimodInv (F.coneMatrix σ) k j : ℝ) * (F.coneMatrix σ j m : ℝ)
        = if k = m then 1 else 0 := by
    intro m
    have hm := congrFun (congrFun hmul k) m
    have hm' : ∑ j : Fin d, unimodInv (F.coneMatrix σ) k j * F.coneMatrix σ j m
        = if k = m then 1 else 0 := by
      simpa [coneMatrix, Matrix.mul_apply, Matrix.one_apply] using hm
    have hcast : ((∑ j : Fin d, unimodInv (F.coneMatrix σ) k j * F.coneMatrix σ j m : ℤ) : ℝ)
        = ((if k = m then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hm'
    push_cast at hcast
    split_ifs at hcast ⊢ <;> simpa using hcast
  simp [h2]

/-- The matrix whose rows are the `d` inward edge steps at `σ` is unimodular. -/
lemma edgeBasis_unimod (F : SmoothFanD d) (σ : F.ConeIdx) :
    |(Matrix.of (fun j k => F.edgeStep σ j k)).det| = 1 := by
  have hmat : Matrix.of (fun j k => F.edgeStep σ j k) = -(unimodInv (F.coneMatrix σ))ᵀ := by
    ext j k; simp [edgeStep]
  rw [hmat, Matrix.det_neg, Matrix.det_transpose]
  have hdet1 : |(F.coneMatrix σ).det| = 1 := F.cone_unimod σ
  have hmul : F.coneMatrix σ * unimodInv (F.coneMatrix σ) = 1 := mul_unimodInv hdet1
  have hdet_mul : (F.coneMatrix σ).det * (unimodInv (F.coneMatrix σ)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have habs_mul : |(F.coneMatrix σ).det| * |(unimodInv (F.coneMatrix σ)).det| = 1 := by
    rw [← abs_mul, hdet_mul]; norm_num
  rw [hdet1, one_mul] at habs_mul
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact habs_mul

/-- A linear combination of the inward edge steps at `σ` with non-singular integer
    coefficient matrix `C` gives a linearly independent lattice family in `ℝ^d`. -/
lemma chartSteps_det_ne_zero (F : SmoothFanD d) (σ : F.ConeIdx)
    (C : Matrix (Fin d) (Fin d) ℤ) (hC : C.det ≠ 0) :
    let v : Fin d → Fin d → ℤ := fun i => ∑ j : Fin d, C i j • F.edgeStep σ j
    (Matrix.of (fun i k => (v i k : ℝ))).det ≠ 0 := by
  intro v
  let Emat : Matrix (Fin d) (Fin d) ℤ := Matrix.of (fun j k => F.edgeStep σ j k)
  have hV_eq : Matrix.of (fun i k => v i k) = C * Emat := by
    ext i k
    simp [v, Emat, Matrix.mul_apply, Finset.sum_apply]
  have hdet_int : (Matrix.of (fun i k => v i k)).det ≠ 0 := by
    rw [hV_eq, Matrix.det_mul]
    have hE : Emat.det ≠ 0 := by
      have h1 : |Emat.det| = 1 := F.edgeBasis_unimod σ
      intro h0; rw [h0] at h1; norm_num at h1
    exact mul_ne_zero hC hE
  have hcast : (Matrix.of (fun i k => (v i k : ℝ))).det = ((Matrix.of (fun i k => v i k)).det : ℝ) := by
    have hm : Matrix.of (fun i k => (v i k : ℝ))
        = (Matrix.of (fun i k => v i k)).map (Int.cast : ℤ → ℝ) := by ext i k; rfl
    rw [hm]; simpa using ((Int.castRingHom ℝ).map_det (Matrix.of (fun i k => v i k))).symm
  rw [hcast]
  exact_mod_cast hdet_int

end SmoothFanD

/-- A full-dimensional smooth lattice `d`-polytope with outer normal fan `F`. -/
structure SmoothPolytopeD {d : ℕ} (F : SmoothFanD d) where
  h : F.RayIdx → ℤ
  vertex : F.ConeIdx → (Fin d → ℤ)
  vertex_le : ∀ σ i, intPairing (F.ray i) (vertex σ) ≤ h i
  vertex_tight : ∀ σ (j : Fin d),
    intPairing (F.ray (F.coneRays σ j)) (vertex σ) = h (F.coneRays σ j)
  vertex_strict : ∀ σ i, (∀ j : Fin d, F.coneRays σ j ≠ i) →
    intPairing (F.ray i) (vertex σ) < h i

namespace SmoothPolytopeD

variable {d : ℕ} {F : SmoothFanD d}

def toSet (P : SmoothPolytopeD F) : Set (Fin d → ℝ) :=
  {x | ∀ i : F.RayIdx, pairing (toReal (F.ray i)) x ≤ (P.h i : ℝ)}

lemma vertex_mem (P : SmoothPolytopeD F) (σ : F.ConeIdx) :
    toReal (P.vertex σ) ∈ P.toSet := by
  intro i; rw [pairing_toReal]; exact_mod_cast P.vertex_le σ i

lemma convex_toSet (P : SmoothPolytopeD F) : Convex ℝ P.toSet := by
  intro x hx y hy a b ha hb hab i
  rw [pairing_add_right, pairing_smul_right, pairing_smul_right]
  have ha' := mul_le_mul_of_nonneg_left (hx i) ha
  have hb' := mul_le_mul_of_nonneg_left (hy i) hb
  calc a * pairing (toReal (F.ray i)) x + b * pairing (toReal (F.ray i)) y
      ≤ a * (P.h i : ℝ) + b * (P.h i : ℝ) := add_le_add ha' hb'
    _ = (a + b) * (P.h i : ℝ) := (add_mul a b _).symm
    _ = (P.h i : ℝ) := by rw [hab, one_mul]

/-- Positive lattice length of the edge leaving `P.vertex σ` along `F.edgeStep σ j`. -/
def edgeLength (P : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) : ℤ :=
  P.h (F.coneRays σ j) - intPairing (F.ray (F.coneRays σ j)) (P.vertex (F.adj σ j))

lemma edgeLength_pos (P : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    1 ≤ P.edgeLength σ j := by
  have hlt := P.vertex_strict (F.adj σ j) (F.coneRays σ j) (F.adj_not_mem σ j)
  dsimp [edgeLength]; omega

lemma vertex_adj_eq (P : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    P.vertex (F.adj σ j) = P.vertex σ + P.edgeLength σ j • F.edgeStep σ j := by
  have hdiff := F.expand_in_edgeBasis σ (P.vertex (F.adj σ j) - P.vertex σ)
  have hcoeff : ∀ l : Fin d,
      -intPairing (F.ray (F.coneRays σ l)) (P.vertex (F.adj σ j) - P.vertex σ)
        = if l = j then P.edgeLength σ j else 0 := by
    intro l
    rw [intPairing_sub_right, P.vertex_tight σ l]
    by_cases hlj : l = j
    · subst hlj; simp [edgeLength]
    · simp only [ite_eq_right hlj]
      obtain ⟨m, hm⟩ := F.adj_shares σ j l hlj
      rw [← hm, P.vertex_tight (F.adj σ j) m, hm]
      ring
  have hsum : P.vertex (F.adj σ j) - P.vertex σ = P.edgeLength σ j • F.edgeStep σ j := by
    rw [hdiff]; simp [hcoeff]
  exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hsum)

lemma first_step_mem (P : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    toReal (P.vertex σ + F.edgeStep σ j) ∈ P.toSet := by
  have hlen := P.edgeLength_pos σ j
  have hlen_r : (1 : ℝ) ≤ (P.edgeLength σ j : ℝ) := by exact_mod_cast hlen
  have hpos : (0 : ℝ) < (P.edgeLength σ j : ℝ) := by linarith
  have hcomb : toReal (P.vertex σ + F.edgeStep σ j)
      = (1 - (P.edgeLength σ j : ℝ)⁻¹) • toReal (P.vertex σ)
        + (P.edgeLength σ j : ℝ)⁻¹ • toReal (P.vertex (F.adj σ j)) := by
    rw [P.vertex_adj_eq σ j, toReal_add, toReal_add, toReal_smul]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : (P.edgeLength σ j : ℝ) ≠ 0 := ne_of_gt hpos
    field_simp [hne]; ring
  rw [hcomb]
  have ha : 0 ≤ 1 - (P.edgeLength σ j : ℝ)⁻¹ := by
    have : (P.edgeLength σ j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlen_r
    linarith
  exact P.convex_toSet (P.vertex_mem σ) (P.vertex_mem (F.adj σ j)) ha
    (inv_nonneg.mpr (le_of_lt hpos)) (by ring)

def add (P Q : SmoothPolytopeD F) : SmoothPolytopeD F where
  h i := P.h i + Q.h i
  vertex σ := P.vertex σ + Q.vertex σ
  vertex_le σ i := by rw [intPairing_add_right]; exact add_le_add (P.vertex_le σ i) (Q.vertex_le σ i)
  vertex_tight σ j := by rw [intPairing_add_right, P.vertex_tight σ j, Q.vertex_tight σ j]
  vertex_strict σ i hi := by
    rw [intPairing_add_right]; exact add_lt_add (P.vertex_strict σ i hi) (Q.vertex_strict σ i hi)

lemma mem_convexHull_of_cone_ineq (c : F.ConeIdx → (Fin d → ℝ)) (z : Fin d → ℝ)
    (hcone : ∀ σ (j : Fin d),
      pairing (toReal (F.ray (F.coneRays σ j))) z
        ≤ pairing (toReal (F.ray (F.coneRays σ j))) (c σ)) :
    z ∈ convexHull ℝ (Set.range c) := by
  by_contra hz
  have hcomp : IsCompact (convexHull ℝ (Set.range c)) :=
    (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hfu, hfz⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) hcomp.isClosed hz
  let w : Fin d → ℝ := fun k => f (Pi.single k 1)
  have hf_eq : ∀ x : Fin d → ℝ, f x = pairing w x := by
    intro x
    have hx : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨σ, a, ha, hw⟩ := F.complete w
  have hs : pairing w z ≤ pairing w (c σ) := by
    rw [hw, pairing_sum_left, pairing_sum_left]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [pairing_smul_left, pairing_smul_left]
    exact mul_le_mul_of_nonneg_left (hcone σ j) (ha j)
  have hcσ : f (c σ) < u := hfu (c σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
  rw [hf_eq] at hcσ hfz
  linarith

lemma toSet_eq_convexHull_vertices (P : SmoothPolytopeD F) :
    P.toSet = convexHull ℝ (Set.range (fun σ : F.ConeIdx => toReal (P.vertex σ))) := by
  apply Set.Subset.antisymm
  · intro x hx
    refine mem_convexHull_of_cone_ineq (fun σ => toReal (P.vertex σ)) x fun σ j => ?_
    rw [pairing_toReal, P.vertex_tight σ j]
    exact hx (F.coneRays σ j)
  · refine convexHull_min ?_ P.convex_toSet
    rintro _ ⟨σ, rfl⟩; exact P.vertex_mem σ

lemma isCompact_toSet (P : SmoothPolytopeD F) : IsCompact P.toSet := by
  rw [P.toSet_eq_convexHull_vertices]
  exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

end SmoothPolytopeD

/-! ### Incident Slack Coordinates, Integer Membership, and `2^d`-Corner Box Containment -/

section Slacks

variable {d : ℕ} {F : SmoothFanD d}

/-- Integer facet slack `s_i(p) = h_L(i) - ⟨u_i, p⟩`. -/
def D (L : SmoothPolytopeD F) (i : F.RayIdx) (p : Fin d → ℤ) : ℤ :=
  L.h i - intPairing (F.ray i) p

/-- Real facet slack `s_i(x) = h_L(i) - ⟨u_i, x⟩`. -/
def DR (L : SmoothPolytopeD F) (i : F.RayIdx) (x : Fin d → ℝ) : ℝ :=
  (L.h i : ℝ) - pairing (toReal (F.ray i)) x

/-- Linear pairing `⟨u_i, v⟩` on integer direction vectors. -/
def E (F : SmoothFanD d) (i : F.RayIdx) (v : Fin d → ℤ) : ℤ :=
  intPairing (F.ray i) v

/-- Lattice point membership in `L`. -/
def InP (L : SmoothPolytopeD F) (p : Fin d → ℤ) : Prop :=
  ∀ i : F.RayIdx, 0 ≤ D L i p

/-- Lattice decomposition `z = p + q` with `p ∈ P ∩ ℤ^d` and `q ∈ Q ∩ ℤ^d`. -/
def Split (P Q : SmoothPolytopeD F) (z : Fin d → ℤ) : Prop :=
  ∃ p q : Fin d → ℤ, InP P p ∧ InP Q q ∧ p + q = z

lemma inP_iff {L : SmoothPolytopeD F} {p : Fin d → ℤ} :
    InP L p ↔ toReal p ∈ L.toSet := by
  constructor
  · intro h i; rw [pairing_toReal]; exact_mod_cast sub_nonneg.mp (h i)
  · intro h i; have hi := h i; rw [pairing_toReal] at hi
    exact sub_nonneg.mpr (by exact_mod_cast hi)

lemma mem_toSet_iff_DR {L : SmoothPolytopeD F} {x : Fin d → ℝ} :
    x ∈ L.toSet ↔ ∀ i, 0 ≤ DR L i x := by
  simp [SmoothPolytopeD.toSet, DR, sub_nonneg]

lemma Split.flip {P Q : SmoothPolytopeD F} {z : Fin d → ℤ} (h : Split P Q z) : Split Q P z := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h; exact ⟨q, p, hq, hp, add_comm _ _⟩

lemma InP.vert (L : SmoothPolytopeD F) (σ : F.ConeIdx) : InP L (L.vertex σ) :=
  inP_iff.mpr (L.vertex_mem σ)

lemma InP.step (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    InP L (L.vertex σ + F.edgeStep σ j) :=
  inP_iff.mpr (L.first_step_mem σ j)

@[simp] lemma D_add (L : SmoothPolytopeD F) (i : F.RayIdx) (p v : Fin d → ℤ) :
    D L i (p + v) = D L i p - E F i v := by
  unfold D E; rw [intPairing_add_right]; ring

@[simp] lemma E_smul (F : SmoothFanD d) (i : F.RayIdx) (n : ℤ) (v : Fin d → ℤ) :
    E F i (n • v) = n * E F i v :=
  intPairing_smul_right _ _ _

@[simp] lemma D_tight (L : SmoothPolytopeD F) (σ : F.ConeIdx) (j : Fin d) :
    D L (F.coneRays σ j) (L.vertex σ) = 0 :=
  sub_eq_zero.mpr (L.vertex_tight σ j).symm

/-- Common-fan incidence invariance: a facet tight at `σ` on `L` is tight at `σ` on `Q`. -/
lemma tight_transfer {L : SmoothPolytopeD F} {σ : F.ConeIdx} {i : F.RayIdx}
    (h : D L i (L.vertex σ) = 0) (Q : SmoothPolytopeD F) : D Q i (Q.vertex σ) = 0 := by
  by_cases hi : ∃ j, F.coneRays σ j = i
  · obtain ⟨j, rfl⟩ := hi; exact D_tight Q σ j
  · push Not at hi
    exact False.elim ((sub_pos.mpr (L.vertex_strict σ i hi)).ne' h)

/-- Point in `ℤ^d` with given incident slack coordinates at cone `σ`. -/
def chartPt (L : SmoothPolytopeD F) (σ : F.ConeIdx) (coords : Fin d → ℤ) : Fin d → ℤ :=
  L.vertex σ + ∑ j : Fin d, coords j • F.edgeStep σ j

/-- Point in `ℝ^d` with given real incident slack coordinates at cone `σ`. -/
def chartPtR (L : SmoothPolytopeD F) (σ : F.ConeIdx) (coords : Fin d → ℝ) : Fin d → ℝ :=
  toReal (L.vertex σ) + ∑ j : Fin d, coords j • toReal (F.edgeStep σ j)

@[simp] lemma D_chartPt_coneRay (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (coords : Fin d → ℤ) (l : Fin d) :
    D L (F.coneRays σ l) (chartPt L σ coords) = coords l := by
  dsimp [D, chartPt]
  rw [intPairing_add_right, L.vertex_tight σ l, intPairing_sum_right]
  have hsum : ∑ j : Fin d, intPairing (F.ray (F.coneRays σ l)) (coords j • F.edgeStep σ j)
      = -coords l := by
    have hterm : ∀ j : Fin d,
        intPairing (F.ray (F.coneRays σ l)) (coords j • F.edgeStep σ j)
          = if j = l then -coords l else 0 := by
      intro j
      rw [intPairing_smul_right, F.intPairing_coneRay_edgeStep σ l j]
      by_cases hjl : j = l
      · subst hjl; simp
      · have hlj : l ≠ j := Ne.symm hjl; simp [hjl, hlj]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  rw [hsum]; ring

lemma chartPt_coords (L : SmoothPolytopeD F) (σ : F.ConeIdx) (p : Fin d → ℤ) :
    chartPt L σ (fun j => D L (F.coneRays σ j) p) = p := by
  have h := F.expand_in_edgeBasis σ (p - L.vertex σ)
  have hcoeff : ∀ j : Fin d,
      -intPairing (F.ray (F.coneRays σ j)) (p - L.vertex σ) = D L (F.coneRays σ j) p := by
    intro j; rw [intPairing_sub_right, L.vertex_tight σ j]; unfold D; ring
  simp only [hcoeff] at h
  unfold chartPt
  rw [← h]
  abel

/-- **Arbitrary-dimension `2^d`-corner criterion for translated lattice boxes:**
    If every subset corner `p + ∑_{i ∈ S} v_i` lies in a convex set `K ⊆ ℝ^d`,
    then the entire translated box `p + latticeBox v` lies in `K`. -/
lemma translate_latticeBox_subset_of_corners_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (Fin d → ℝ)} (hK : Convex ℝ K)
    (p : Fin d → ℝ) (v : ι → Fin d → ℤ)
    (hcorners : ∀ S : Finset ι, p + ∑ i ∈ S, toReal (v i) ∈ K)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    p + ∑ i : ι, c i • toReal (v i) ∈ K := by
  -- Induct on `T : Finset ι`: for every `S` disjoint from `T`,
  -- `p + ∑_{i ∈ S} v_i + ∑_{i ∈ T} c_i v_i ∈ K`.
  have hmain : ∀ T : Finset ι, ∀ S : Finset ι, Disjoint S T →
      p + (∑ i ∈ S, toReal (v i)) + (∑ i ∈ T, c i • toReal (v i)) ∈ K := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro S _
      simpa only [Finset.sum_empty, add_zero] using hcorners S
    | @insert a T ha ih =>
      intro S hdisj
      have hdisjST : Disjoint S T := Disjoint.mono_right (Finset.subset_insert a T) hdisj
      have haS : a ∉ S := Finset.disjoint_left.mp hdisj.symm (Finset.mem_insert_self a T)
      have hdisjSaT : Disjoint (insert a S) T :=
        Finset.disjoint_insert_left.mpr ⟨ha, hdisjST⟩
      have h0 := ih S hdisjST
      have h1 := ih (insert a S) hdisjSaT
      have hca0 : 0 ≤ c a := (hc a).1
      have hca1 : 0 ≤ 1 - c a := sub_nonneg.mpr (hc a).2
      have hconv := hK h0 h1 hca1 hca0 (by ring)
      convert hconv using 1
      rw [Finset.sum_insert ha, Finset.sum_insert haS]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hfull := hmain Finset.univ ∅ (Finset.disjoint_empty_left _)
  simpa only [Finset.sum_empty, add_zero] using hfull

/-- **Proposition 2.2 (Box criterion with independent translations in incident slack charts):**
    Suppose at every matched cone `σ` of `F`, we have:
    - integer translation shifts `p_sh σ, q_sh σ : Fin d → ℤ` in incident slacks,
    - `d` integer step vectors in incident slacks `steps σ : Matrix (Fin d) (Fin d) ℤ`
      with `(steps σ).det ≠ 0` (in particular, any unimodular basis `|det| = 1`),
    - all `2^d` corners of `p_sh σ + B` belong to `P` and all `2^d` corners of `q_sh σ + B`
      belong to `Q`, and
    - coordinatewise cost inequality `p_sh σ j + q_sh σ j + ∑ i, steps σ i j ≤ H_{σ, j}(z)`.
    Then `z ∈ P_M + Q_M` (i.e., `Split P Q z`). -/
theorem box_criterion_chart {P Q : SmoothPolytopeD F} {z : Fin d → ℤ}
    (p_sh q_sh : F.ConeIdx → Fin d → ℤ)
    (steps : F.ConeIdx → Matrix (Fin d) (Fin d) ℤ)
    (hdet : ∀ σ, (steps σ).det ≠ 0)
    (hP : ∀ σ (S : Finset (Fin d)),
      InP P (chartPt P σ (fun j => p_sh σ j + ∑ i ∈ S, steps σ i j)))
    (hQ : ∀ σ (S : Finset (Fin d)),
      InP Q (chartPt Q σ (fun j => q_sh σ j + ∑ i ∈ S, steps σ i j)))
    (hcost : ∀ σ (j : Fin d),
      p_sh σ j + q_sh σ j + ∑ i : Fin d, steps σ i j ≤ D (P.add Q) (F.coneRays σ j) z) :
    Split P Q z := by
  let v : F.ConeIdx → Fin d → Fin d → ℤ :=
    fun σ i => ∑ j : Fin d, steps σ i j • F.edgeStep σ j
  let p_amb : F.ConeIdx → Fin d → ℝ := fun σ => toReal (chartPt P σ (p_sh σ))
  let q_amb : F.ConeIdx → Fin d → ℝ := fun σ => toReal (chartPt Q σ (q_sh σ))
  have hcorner_eq : ∀ (L : SmoothPolytopeD F) (σ : F.ConeIdx) (sh : Fin d → ℤ) (S : Finset (Fin d)),
      toReal (chartPt L σ sh) + ∑ i ∈ S, toReal (v σ i)
        = toReal (chartPt L σ (fun j => sh j + ∑ i ∈ S, steps σ i j)) := by
    intro L σ sh S
    rw [← toReal_sum, ← toReal_add]
    congr 1
    dsimp only [chartPt, v]
    have hswap : ∑ i ∈ S, ∑ j : Fin d, steps σ i j • F.edgeStep σ j
        = ∑ j : Fin d, (∑ i ∈ S, steps σ i j) • F.edgeStep σ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_smul]
    rw [add_assoc, hswap, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_smul]
  have hboxes : ∀ σ (b : Fin d → ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
      p_amb σ + ∑ i, b i • toReal (v σ i) ∈ P.toSet ∧
      q_amb σ + ∑ i, b i • toReal (v σ i) ∈ Q.toSet := by
    intro σ b hb
    constructor
    · exact translate_latticeBox_subset_of_corners_gen P.convex_toSet (p_amb σ) (v σ)
        (fun S => by rw [hcorner_eq P σ (p_sh σ) S]; exact inP_iff.mp (hP σ S)) b hb
    · exact translate_latticeBox_subset_of_corners_gen Q.convex_toSet (q_amb σ) (v σ)
        (fun S => by rw [hcorner_eq Q σ (q_sh σ) S]; exact inP_iff.mp (hQ σ S)) b hb
  have hdepth : ∀ σ (j : Fin d),
      -pairing (toReal (F.ray (F.coneRays σ j))) (∑ i : Fin d, (1 : ℝ) • toReal (v σ i))
        ≤ pairing (toReal (F.ray (F.coneRays σ j))) (p_amb σ)
          + pairing (toReal (F.ray (F.coneRays σ j))) (q_amb σ)
          - pairing (toReal (F.ray (F.coneRays σ j))) (toReal z) := by
    intro σ j
    have hvsum : ∑ i : Fin d, (1 : ℝ) • toReal (v σ i)
        = toReal (∑ i : Fin d, v σ i) := by
      simp only [one_smul, toReal_sum]
    rw [hvsum, pairing_toReal, pairing_toReal, pairing_toReal, pairing_toReal]
    have hE_v : intPairing (F.ray (F.coneRays σ j)) (∑ i : Fin d, v σ i)
        = -(∑ i : Fin d, steps σ i j) := by
      rw [intPairing_sum_right]
      calc ∑ i : Fin d, intPairing (F.ray (F.coneRays σ j)) (v σ i)
          = ∑ i : Fin d, -steps σ i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [v]
            rw [intPairing_sum_right]
            have hterm : ∀ l : Fin d,
                intPairing (F.ray (F.coneRays σ j)) (steps σ i l • F.edgeStep σ l)
                  = if l = j then -steps σ i j else 0 := by
              intro l
              rw [intPairing_smul_right, F.intPairing_coneRay_edgeStep σ j l]
              by_cases hlj : l = j
              · subst hlj; simp
              · have hjl : j ≠ l := Ne.symm hlj; simp [hlj, hjl]
            rw [Finset.sum_congr rfl fun l _ => hterm l]
            simp
        _ = -(∑ i : Fin d, steps σ i j) := by rw [Finset.sum_neg_distrib]
    have hp_val : intPairing (F.ray (F.coneRays σ j)) (chartPt P σ (p_sh σ))
        = P.h (F.coneRays σ j) - p_sh σ j := by
      have h1 := D_chartPt_coneRay P σ (p_sh σ) j
      unfold D at h1; linarith
    have hq_val : intPairing (F.ray (F.coneRays σ j)) (chartPt Q σ (q_sh σ))
        = Q.h (F.coneRays σ j) - q_sh σ j := by
      have h1 := D_chartPt_coneRay Q σ (q_sh σ) j
      unfold D at h1; linarith
    have hc := hcost σ j
    dsimp only [D, SmoothPolytopeD.add] at hc
    rw [hE_v, hp_val, hq_val]
    have hcR : ((p_sh σ j + q_sh σ j + ∑ i : Fin d, steps σ i j : ℤ) : ℝ)
        ≤ ((P.h (F.coneRays σ j) + Q.h (F.coneRays σ j)
            - intPairing (F.ray (F.coneRays σ j)) z : ℤ) : ℝ) := by exact_mod_cast hc
    push_cast at hcR ⊢
    linarith
  have hlocal := weighted_local_criterion P.toSet Q.toSet P.convex_toSet Q.convex_toSet
    (toReal z) p_amb q_amb (fun σ j => toReal (F.ray (F.coneRays σ j))) F.complete
    v (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun σ => basis_rank _ (F.chartSteps_det_ne_zero σ (steps σ) (hdet σ)))
    hboxes hdepth 0
  obtain ⟨m, y, hyP, hyQ, hm⟩ := hlocal
  have hy_eq : y = toReal (-m) := by
    rw [toReal_neg]
    ext k
    have hk := congrFun hm k
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hk ⊢
    linarith
  refine ⟨-m, z - (-m), inP_iff.mpr (by rwa [← hy_eq]), inP_iff.mpr ?_, by abel⟩
  rw [toReal_sub, ← hy_eq]
  exact hyQ

end Slacks

end Oda4D
