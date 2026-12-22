/-
  Oda4D/BoxTemplates.lean
  Reusable library of all local unimodular 4D box templates from Table 1 (`tab:boxes`) of
  `Oda_4D_Simplified.tex`, together with:
  - `BoxTemplate4`: bundled shift vectors `p_sh, q_sh`, step matrix `steps`, cost vector `cost`,
    unimodularity `|steps.det| = 1`, and exact cost identity `p_sh + q_sh + ∑ i, steps i = cost`.
  - `corner`, `BoxTemplate4.pCorner`, `BoxTemplate4.qCorner`, `BoxTemplate4.apply_to_cone`,
    `BoxTemplate4.swap`, `BoxTemplate4.addShiftP`, `BoxTemplate4.addShiftQ`, `equivOfFour`,
    and the direct bridge `box_criterion_templates` into `Oda4D.box_criterion_chart`.
  - Verified definitions of all 26+ local box templates from Table 1 (`unitCube4` through
    `prismShearS`, plus the shifted variants `fourBoxShiftQ`, `fiveBoxShiftQ`, `singleZeroShiftP`).
  - Clean corner-range characterization lemmas classifying `corner sh steps S` over all
    `S : Finset (Fin 4)` for every template.
-/
import Oda4D.Defs

open scoped BigOperators Matrix

namespace Oda4D

/-! ### 1. Core `BoxTemplate4` structure, corners, and coordinate permutations -/

/-- The corner of a 4D box shifted by `sh` with basis step rows `steps` corresponding to the
    subset `S ⊆ Fin 4` of active steps, in incident slack coordinates. -/
def corner (sh : Fin 4 → ℤ) (steps : Matrix (Fin 4) (Fin 4) ℤ) (S : Finset (Fin 4)) : Fin 4 → ℤ :=
  fun j => sh j + ∑ i ∈ S, steps i j

/-- Standard unit vector in `Fin 4 → ℤ` with `1` at coordinate `s` and `0` elsewhere. -/
def unitVec (s : Fin 4) : Fin 4 → ℤ :=
  fun j => if j = s then 1 else 0

@[simp] lemma unitVec_self (s : Fin 4) : unitVec s s = 1 := by simp [unitVec]

@[simp] lemma unitVec_ne {s j : Fin 4} (h : j ≠ s) : unitVec s j = 0 := by simp [unitVec, h]

/-- A local 4D unimodular box template in canonical coordinate order `(0, 1, 2, 3)`. -/
structure BoxTemplate4 where
  p_sh : Fin 4 → ℤ
  q_sh : Fin 4 → ℤ
  steps : Matrix (Fin 4) (Fin 4) ℤ
  cost : Fin 4 → ℤ
  det_abs_one : |steps.det| = 1
  cost_eq : ∀ j : Fin 4, p_sh j + q_sh j + ∑ i : Fin 4, steps i j = cost j

namespace BoxTemplate4

/-- Every unimodular box template has non-zero determinant (as required by `box_criterion_chart`). -/
lemma det_ne_zero (T : BoxTemplate4) : T.steps.det ≠ 0 := by
  intro h0
  have h1 := T.det_abs_one
  rw [h0] at h1
  norm_num at h1

/-- Corner of the `P`-box corresponding to step subset `S ⊆ Fin 4`. -/
def pCorner (T : BoxTemplate4) (S : Finset (Fin 4)) : Fin 4 → ℤ :=
  corner T.p_sh T.steps S

/-- Corner of the `Q`-box corresponding to step subset `S ⊆ Fin 4`. -/
def qCorner (T : BoxTemplate4) (S : Finset (Fin 4)) : Fin 4 → ℤ :=
  corner T.q_sh T.steps S

/-- Swap the roles of `P` and `Q` shifts in a box template (cost and determinant unchanged). -/
def swap (T : BoxTemplate4) : BoxTemplate4 where
  p_sh := T.q_sh
  q_sh := T.p_sh
  steps := T.steps
  cost := T.cost
  det_abs_one := T.det_abs_one
  cost_eq j := by
    have h := T.cost_eq j
    omega

@[simp] lemma swap_p_sh (T : BoxTemplate4) : T.swap.p_sh = T.q_sh := rfl
@[simp] lemma swap_q_sh (T : BoxTemplate4) : T.swap.q_sh = T.p_sh := rfl
@[simp] lemma swap_steps (T : BoxTemplate4) : T.swap.steps = T.steps := rfl
@[simp] lemma swap_cost (T : BoxTemplate4) : T.swap.cost = T.cost := rfl
@[simp] lemma swap_pCorner (T : BoxTemplate4) (S : Finset (Fin 4)) :
    T.swap.pCorner S = T.qCorner S := rfl
@[simp] lemma swap_qCorner (T : BoxTemplate4) (S : Finset (Fin 4)) :
    T.swap.qCorner S = T.pCorner S := rfl

/-- Translate the `P`-box of a template by an extra integer shift `δ`. -/
def addShiftP (T : BoxTemplate4) (δ : Fin 4 → ℤ) : BoxTemplate4 where
  p_sh j := T.p_sh j + δ j
  q_sh := T.q_sh
  steps := T.steps
  cost j := T.cost j + δ j
  det_abs_one := T.det_abs_one
  cost_eq j := by
    have h := T.cost_eq j
    omega

/-- Translate the `Q`-box of a template by an extra integer shift `δ`. -/
def addShiftQ (T : BoxTemplate4) (δ : Fin 4 → ℤ) : BoxTemplate4 where
  p_sh := T.p_sh
  q_sh j := T.q_sh j + δ j
  steps := T.steps
  cost j := T.cost j + δ j
  det_abs_one := T.det_abs_one
  cost_eq j := by
    have h := T.cost_eq j
    omega

@[simp] lemma addShiftP_pCorner (T : BoxTemplate4) (δ : Fin 4 → ℤ) (S : Finset (Fin 4)) (j : Fin 4) :
    (T.addShiftP δ).pCorner S j = T.pCorner S j + δ j := by
  simp only [pCorner, corner, addShiftP]; ring

@[simp] lemma addShiftP_qCorner (T : BoxTemplate4) (δ : Fin 4 → ℤ) (S : Finset (Fin 4)) :
    (T.addShiftP δ).qCorner S = T.qCorner S := rfl

@[simp] lemma addShiftQ_pCorner (T : BoxTemplate4) (δ : Fin 4 → ℤ) (S : Finset (Fin 4)) :
    (T.addShiftQ δ).pCorner S = T.pCorner S := rfl

@[simp] lemma addShiftQ_qCorner (T : BoxTemplate4) (δ : Fin 4 → ℤ) (S : Finset (Fin 4)) (j : Fin 4) :
    (T.addShiftQ δ).qCorner S j = T.qCorner S j + δ j := by
  simp only [qCorner, corner, addShiftQ]; ring

/-- Permute a `BoxTemplate4` into a cone's local ray ordering via `π : Fin 4 ≃ Fin 4`, where
    `π k` is the cone-ray index assigned to template coordinate `k` (e.g., `π 0 = j_x`,
    `π 1 = j_i`, `π 2 = j_h`, `π 3 = j_k`). Preserves `|det| = 1`, permutes `p_sh`, `q_sh`,
    `cost`, and maps `corner` without reindexing step subsets `S : Finset (Fin 4)`. -/
def apply_to_cone (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) : BoxTemplate4 where
  p_sh j := T.p_sh (π.symm j)
  q_sh j := T.q_sh (π.symm j)
  steps := T.steps.submatrix id π.symm
  cost j := T.cost (π.symm j)
  det_abs_one := by
    have htr : (T.steps.submatrix id π.symm)ᵀ = T.stepsᵀ.submatrix π.symm id := rfl
    rw [← Matrix.det_transpose, htr, Matrix.det_permute, Matrix.det_transpose, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π.symm) with hs | hs
    · simp [hs, T.det_abs_one]
    · simp [hs, T.det_abs_one]
  cost_eq j := T.cost_eq (π.symm j)

@[simp] lemma apply_to_cone_p_sh (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (j : Fin 4) :
    (T.apply_to_cone π).p_sh j = T.p_sh (π.symm j) := rfl

@[simp] lemma apply_to_cone_q_sh (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (j : Fin 4) :
    (T.apply_to_cone π).q_sh j = T.q_sh (π.symm j) := rfl

@[simp] lemma apply_to_cone_steps (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (i j : Fin 4) :
    (T.apply_to_cone π).steps i j = T.steps i (π.symm j) := rfl

@[simp] lemma apply_to_cone_cost (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (j : Fin 4) :
    (T.apply_to_cone π).cost j = T.cost (π.symm j) := rfl

@[simp] lemma apply_to_cone_p_sh_apply (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (k : Fin 4) :
    (T.apply_to_cone π).p_sh (π k) = T.p_sh k := by simp

@[simp] lemma apply_to_cone_q_sh_apply (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (k : Fin 4) :
    (T.apply_to_cone π).q_sh (π k) = T.q_sh k := by simp

@[simp] lemma apply_to_cone_steps_apply (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (i k : Fin 4) :
    (T.apply_to_cone π).steps i (π k) = T.steps i k := by simp

@[simp] lemma apply_to_cone_cost_apply (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4) (k : Fin 4) :
    (T.apply_to_cone π).cost (π k) = T.cost k := by simp

@[simp] lemma apply_to_cone_pCorner (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4)
    (S : Finset (Fin 4)) (j : Fin 4) :
    (T.apply_to_cone π).pCorner S j = T.pCorner S (π.symm j) := rfl

@[simp] lemma apply_to_cone_qCorner (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4)
    (S : Finset (Fin 4)) (j : Fin 4) :
    (T.apply_to_cone π).qCorner S j = T.qCorner S (π.symm j) := rfl

@[simp] lemma apply_to_cone_pCorner_apply (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4)
    (S : Finset (Fin 4)) (k : Fin 4) :
    (T.apply_to_cone π).pCorner S (π k) = T.pCorner S k := by simp

@[simp] lemma apply_to_cone_qCorner_apply (T : BoxTemplate4) (π : Fin 4 ≃ Fin 4)
    (S : Finset (Fin 4)) (k : Fin 4) :
    (T.apply_to_cone π).qCorner S (π k) = T.qCorner S k := by simp

lemma apply_to_cone_refl (T : BoxTemplate4) : T.apply_to_cone (Equiv.refl (Fin 4)) = T := by
  cases T; rfl

lemma apply_to_cone_trans (T : BoxTemplate4) (π₁ π₂ : Fin 4 ≃ Fin 4) :
    (T.apply_to_cone π₁).apply_to_cone π₂ = T.apply_to_cone (π₁.trans π₂) := by
  cases T; rfl

end BoxTemplate4

/-- Build a coordinate permutation `π : Fin 4 ≃ Fin 4` sending `(0, 1, 2, 3)` to four pairwise
    distinct cone-ray indices `(j0, j1, j2, j3)`. -/
def equivOfFour (j0 j1 j2 j3 : Fin 4)
    (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h03 : j0 ≠ j3)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) : Fin 4 ≃ Fin 4 where
  toFun := ![j0, j1, j2, j3]
  invFun x := if x = j0 then 0 else if x = j1 then 1 else if x = j2 then 2 else 3
  left_inv a := by
    fin_cases a <;>
      simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  right_inv x := by
    have hinj : Function.Injective ![j0, j1, j2, j3] := fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all
    obtain ⟨a, rfl⟩ := Finite.injective_iff_surjective.mp hinj x
    fin_cases a <;>
      simp [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

@[simp] lemma equivOfFour_zero {j0 j1 j2 j3 : Fin 4} {h01 h02 h03 h12 h13 h23} :
    equivOfFour j0 j1 j2 j3 h01 h02 h03 h12 h13 h23 0 = j0 := rfl

@[simp] lemma equivOfFour_one {j0 j1 j2 j3 : Fin 4} {h01 h02 h03 h12 h13 h23} :
    equivOfFour j0 j1 j2 j3 h01 h02 h03 h12 h13 h23 1 = j1 := rfl

@[simp] lemma equivOfFour_two {j0 j1 j2 j3 : Fin 4} {h01 h02 h03 h12 h13 h23} :
    equivOfFour j0 j1 j2 j3 h01 h02 h03 h12 h13 h23 2 = j2 := rfl

@[simp] lemma equivOfFour_three {j0 j1 j2 j3 : Fin 4} {h01 h02 h03 h12 h13 h23} :
    equivOfFour j0 j1 j2 j3 h01 h02 h03 h12 h13 h23 3 = j3 := rfl

/-! ### 2. Direct bridge into `Oda4D.chartPt` and `Oda4D.box_criterion_chart` -/

lemma chartPt_permuted {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (π : Fin 4 ≃ Fin 4) (coords : Fin 4 → ℤ) :
    chartPt L σ (fun j => coords (π.symm j)) =
      L.vertex σ + ∑ k : Fin 4, coords k • F.edgeStep σ (π k) := by
  unfold chartPt
  congr 1
  rw [← Equiv.sum_comp π (fun j => coords (π.symm j) • F.edgeStep σ j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

@[simp] lemma D_chartPt_permuted {F : SmoothFanD 4} (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    (π : Fin 4 ≃ Fin 4) (coords : Fin 4 → ℤ) (k : Fin 4) :
    D L (F.coneRays σ (π k)) (chartPt L σ (fun j => coords (π.symm j))) = coords k := by
  rw [D_chartPt_coneRay]
  simp

/-- Direct wrapper around `Oda4D.box_criterion_chart` accepting a `BoxTemplate4` and a local
    coordinate ordering `π σ : Fin 4 ≃ Fin 4` at every maximal cone `σ`. -/
theorem box_criterion_templates {F : SmoothFanD 4} {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (T : F.ConeIdx → BoxTemplate4)
    (π : F.ConeIdx → Fin 4 ≃ Fin 4)
    (hP : ∀ σ (S : Finset (Fin 4)),
      InP P (chartPt P σ (fun j => (T σ).pCorner S ((π σ).symm j))))
    (hQ : ∀ σ (S : Finset (Fin 4)),
      InP Q (chartPt Q σ (fun j => (T σ).qCorner S ((π σ).symm j))))
    (hcost : ∀ σ (k : Fin 4),
      (T σ).cost k ≤ D (P.add Q) (F.coneRays σ (π σ k)) z) :
    Split P Q z := by
  let U : F.ConeIdx → BoxTemplate4 := fun σ => (T σ).apply_to_cone (π σ)
  refine box_criterion_chart
    (fun σ => (U σ).p_sh) (fun σ => (U σ).q_sh) (fun σ => (U σ).steps)
    (fun σ => (U σ).det_ne_zero)
    (fun σ S => hP σ S)
    (fun σ S => hQ σ S)
    (fun σ j => ?_)
  rw [(U σ).cost_eq j]
  simpa [U] using hcost σ ((π σ).symm j)

/-! ### 3. Internal proof helpers for determinant, cost, and corner expansion -/

/-- Expand a sum over any subset `S ⊆ Fin 4` using four `{0, 1}` indicator variables. -/
lemma corner_expand (sh : Fin 4 → ℤ) (steps : Matrix (Fin 4) (Fin 4) ℤ) (S : Finset (Fin 4)) :
    ∃ a0 a1 a2 a3 : ℤ,
      (a0 = 0 ∨ a0 = 1) ∧ (a1 = 0 ∨ a1 = 1) ∧ (a2 = 0 ∨ a2 = 1) ∧ (a3 = 0 ∨ a3 = 1) ∧
      ∀ j : Fin 4, corner sh steps S j =
        sh j + a0 * steps 0 j + a1 * steps 1 j + a2 * steps 2 j + a3 * steps 3 j := by
  refine ⟨if (0 : Fin 4) ∈ S then 1 else 0, if (1 : Fin 4) ∈ S then 1 else 0,
          if (2 : Fin 4) ∈ S then 1 else 0, if (3 : Fin 4) ∈ S then 1 else 0,
          ?_, ?_, ?_, ?_, fun j => ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · unfold corner
    have hsum : ∑ i ∈ S, steps i j = ∑ i : Fin 4, if i ∈ S then steps i j else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [hsum, Fin.sum_univ_four]
    split_ifs <;> ring

private lemma det_abs_one_by_fin4 {M : Matrix (Fin 4) (Fin 4) ℤ}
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
  rw [hdet]
  exact h

private lemma cost_eq_by_fin4 {p q cost : Fin 4 → ℤ} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (h0 : p 0 + q 0 + (M 0 0 + M 1 0 + M 2 0 + M 3 0) = cost 0)
    (h1 : p 1 + q 1 + (M 0 1 + M 1 1 + M 2 1 + M 3 1) = cost 1)
    (h2 : p 2 + q 2 + (M 0 2 + M 1 2 + M 2 2 + M 3 2) = cost 2)
    (h3 : p 3 + q 3 + (M 0 3 + M 1 3 + M 2 3 + M 3 3) = cost 3) :
    ∀ j : Fin 4, p j + q j + ∑ i : Fin 4, M i j = cost j := by
  intro j
  rw [Fin.sum_univ_four]
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### 4. All 4D box templates from Table 1 (`tab:boxes`) -/

/-- Ordinary unit 4-cube `[0, 1]^4`, shifts `(0; 0)`, cost `(1, 1, 1, 1)`. -/
def unitCube4 : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![1, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{ordinary}`: coords `(x, y_i, y_h, y_k)`, shifts `(0; 0)`,
    steps `e, e+f_i, e+f_h, f_k`, cost `(3, 1, 1, 1)`. -/
def ordinaryTet : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![3, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{asym}`: coords `(x, y_i, y_h, y_k)`, shifts `(e; 0)`,
    steps `e, e+f_i, f_h, f_k`, cost `(3, 1, 1, 1)`. -/
def asymTet : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![3, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{tetra}` (`b ≥ 2`, unsheared): coords `(x, y_i, y_h, y_k)`, shifts `(e; e)`,
    steps `f_i, f_h, f_k, e`, cost `(3, 1, 1, 1)`. -/
def growth2Plain : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := ![1, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]
  cost := ![3, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{tetra}` (`b ≥ 2`, sheared): coords `(x, y_i, y_h, y_k)`, shifts `(e; e)`,
    steps `f_i, f_h, f_k, e+f_i`, cost `(3, 2, 1, 1)`. -/
def growth2Sheared : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := ![1, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0]]
  cost := ![3, 2, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{triple-one}` (`C`): coords `(x, y_i, y_j, y_k)`, shifts `(0; 0)`,
    steps `e+f_i, e+f_j, 2e+f_i, f_k`, cost `(4, 2, 1, 1)`. -/
def tripleMember : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 1, 0, 0], ![1, 0, 1, 0], ![2, 1, 0, 0], ![0, 0, 0, 1]]
  cost := ![4, 2, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{triple-one}` (`E ≥ 2`): coords `(x, y_j, y_h, y_k)`, shifts `(0; 0)`,
    steps `e, e+f_j, e+f_h, e+f_k`, cost `(4, 1, 1, 1)`. -/
def tripleOutsideE2 : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]
  cost := ![4, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{fourbox}`: coords `(x, y_h, y_j, y_k)`, shifts `(0; 0)`,
    steps `e, e+f_j, 2e+f_h, f_k`, cost `(4, 1, 1, 1)`. -/
def fourBox : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 0, 1, 0], ![2, 1, 0, 0], ![0, 0, 0, 1]]
  cost := ![4, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{fourbox}` shifted on `Q` alone by `f_s`: cost `(4, 1, 1, 1) + e_s`. -/
def fourBoxShiftQ (s : Fin 4) : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := unitVec s
  steps := fourBox.steps
  cost j := fourBox.cost j + unitVec s j
  det_abs_one := fourBox.det_abs_one
  cost_eq j := by
    have h := fourBox.cost_eq j
    change fourBox.p_sh j + unitVec s j + ∑ i : Fin 4, fourBox.steps i j = fourBox.cost j + unitVec s j
    have hq : fourBox.q_sh j = 0 := by fin_cases j <;> rfl
    omega

/-- Eq. `\eqref{fivebox}`: coords `(x, y_h, y_j, y_k)`, shifts `(e; 0)`,
    steps `e, e+f_j, e+f_h, f_k`, cost `(4, 1, 1, 1)`. -/
def fiveBox : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 1, 0, 0], ![0, 0, 0, 1]]
  cost := ![4, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{fivebox}` shifted on `Q` alone by `f_s`: cost `(4, 1, 1, 1) + e_s`. -/
def fiveBoxShiftQ (s : Fin 4) : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := unitVec s
  steps := fiveBox.steps
  cost j := fiveBox.cost j + unitVec s j
  det_abs_one := fiveBox.det_abs_one
  cost_eq j := by
    have h := fiveBox.cost_eq j
    change fiveBox.p_sh j + unitVec s j + ∑ i : Fin 4, fiveBox.steps i j = fiveBox.cost j + unitVec s j
    have hq : fiveBox.q_sh j = 0 := by fin_cases j <;> rfl
    omega

/-- Prop. `\ref{common}` (0 zero slopes): coords `(x_1, x_2, y_1, y_2)`,
    shifts `(e_{x_1}+e_{y_1}; same)`, steps `e_{x_2}-e_{x_1}, e_{y_2}-e_{y_1}, e_{x_1}, e_{y_1}`,
    cost `(2, 1, 2, 1)`. -/
def compNoZero : BoxTemplate4 where
  p_sh := ![1, 0, 1, 0]
  q_sh := ![1, 0, 1, 0]
  steps := ![![-1, 1, 0, 0], ![0, 0, -1, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]]
  cost := ![2, 1, 2, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Prop. `\ref{common}` (1 zero slope): coords `(x_1, x_2, y_1, r)`,
    shifts `(e_{x_1}; e_{x_1})`, steps `e_{x_2}-e_{x_1}, e_{x_1}+e_r, e_r, e_{y_1}`,
    cost `(2, 1, 1, 2)`. -/
def compOneZero : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := ![1, 0, 0, 0]
  steps := ![![-1, 1, 0, 0], ![1, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 0]]
  cost := ![2, 1, 1, 2]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Prop. `\ref{common}` (2 zero slopes, `c ≥ 2`): coords `(s, u, r, v)`,
    shifts `(0; 0)`, steps `e_u, e_v, e_s+e_r, e_s+2e_r`, cost `(2, 1, 3, 1)`. -/
def compTwoZeroC2 : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 1, 0], ![1, 0, 2, 0]]
  cost := ![2, 1, 3, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Prop. `\ref{common}` (2 zero slopes, `c = d = 1`): coords `(s, u, r, v)`,
    shifts `(0; e_s)`, steps `e_u, e_v, e_r, e_s+e_r`, cost `(2, 1, 2, 1)`. -/
def compTwoZero11 : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![1, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 1, 0]]
  cost := ![2, 1, 2, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{shifted}`: coords `(x, t, y_i, y_m)`, shifts `(e_x; e_x)`,
    steps `e_t-e_x, e_x+f_i, f_i, f_m`, cost `(2, 1, 2, 1)`. -/
def shiftedTri : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := ![1, 0, 0, 0]
  steps := ![![-1, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![2, 1, 2, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{plain}`: coords `(x, t, y_s, y_m)`, shifts `(0; 0)`,
    steps `e_x, e_x+f_s, f_m, e_t`, cost `(2, 1, 1, 1)`. -/
def plainTri : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]
  cost := ![2, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{tetbox}`: coords `(x, t, y_i, y_k)`, shifts `(f_i; f_i)`,
    steps `e_t, e_x, e_x+f_i, f_k-f_i`, cost `(2, 1, 2, 1)`. -/
def tetBox : BoxTemplate4 where
  p_sh := ![0, 0, 1, 0]
  q_sh := ![0, 0, 1, 0]
  steps := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 1, 0], ![0, 0, -1, 1]]
  cost := ![2, 1, 2, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{singlezero}` (unshifted): coords `(s, u, v, w)`, shifts `(0; 0)`,
    steps `e_u, e_s, e_s+f_v, f_w`, cost `(2, 1, 1, 1)`. -/
def singleZero : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![2, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Eq. `\eqref{singlezero}` (shifted on `P` by `e_s`): coords `(s, u, v, w)`,
    shifts `(e_s; 0)`, steps `e_u, e_s, e_s+f_v, f_w`, cost `(3, 1, 1, 1)`. -/
def singleZeroShiftP : BoxTemplate4 where
  p_sh := ![1, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![3, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{zero}` (2 shared labels, both sheared): coords `(s, u, v, w)`,
    shifts `(0; 0)`, steps `e_u, e_s, e_s+f_v, e_s+f_w`, cost `(3, 1, 1, 1)`. -/
def twoSharedBoth : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]]
  cost := ![3, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{zero}` (0 shared, small max, `s ≠ l`): coords `(x, t, y_s, y_m)`,
    shifts `(0; 0)`, steps `e_x, e_t, f_m, e_x+e_t+f_s`, cost `(2, 2, 1, 1)`. -/
def zeroMax1Other : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 1, 1, 0]]
  cost := ![2, 2, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{zero}` (0 shared, small max, `l = s`): coords `(x, t, y_k, y_m)`,
    shifts `(0; 0)`, steps `e_x, e_x+e_t, e_t+f_k, f_m`, cost `(2, 2, 1, 1)`. -/
def zeroMax1Self : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]]
  cost := ![2, 2, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{zero-grow}` (2): coords `(t, x, y_i, y_k)`, shifts `(0; 0)`,
    steps `e_t+f_i, e_t+f_k, f_i, e_x`, cost `(2, 1, 2, 1)`. -/
def zeroGrow2 : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 1, 0], ![1, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]]
  cost := ![2, 1, 2, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{zero-grow}` (3a): coords `(t, x, y_i, y_m)`, shifts `(0; 0)`,
    steps `e_x, e_t+f_i, e_t+2f_i, f_m`, cost `(2, 1, 3, 1)`. -/
def zeroGrow3a : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 2, 0], ![0, 0, 0, 1]]
  cost := ![2, 1, 3, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- Sec. `\ref{zero-grow}` (3b): coords `(t, x, y_i, y_m)`, shifts `(0; e_t)`,
    steps `e_x, e_t+f_i, f_i, f_m`, cost `(2, 1, 2, 1)`. -/
def zeroGrow3b : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![1, 0, 0, 0]
  steps := ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![2, 1, 2, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- App. `\ref{off}` (`2Δ_3`): coords `(x, y_s, y_i, y_j)`, shifts `(0; 0)`,
    steps `e_x, e_x+f_s, f_i, f_j`, cost `(2, 1, 1, 1)`. -/
def tetLen2 : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![2, 1, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- App. `\ref{off}` (prism, `w`-shear): coords `(w, t, y_1, y_2)`, shifts `(0; 0)`,
    steps `e_w+e_t, e_t, f_1, f_2`, cost `(1, 2, 1, 1)`. -/
def prismShearW : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  cost := ![1, 2, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-- App. `\ref{off}` (prism, `y_s`-shear): coords `(w, t, y_s, y_2)`, shifts `(0; 0)`,
    steps `e_w, e_t, f_s+e_t, f_2`, cost `(1, 2, 1, 1)`. -/
def prismShearS : BoxTemplate4 where
  p_sh := ![0, 0, 0, 0]
  q_sh := ![0, 0, 0, 0]
  steps := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]]
  cost := ![1, 2, 1, 1]
  det_abs_one := det_abs_one_by_fin4 (by decide)
  cost_eq := cost_eq_by_fin4 (by decide) (by decide) (by decide) (by decide)

/-! ### 5. Corner-range characterization lemmas -/

section CornerRanges

/-- `unitCube4`: every coordinate of every corner lies in `{0, 1}`. -/
lemma unitCube4_corners (S : Finset (Fin 4)) :
    let c := corner unitCube4.p_sh unitCube4.steps S
    ∀ j : Fin 4, c j = 0 ∨ c j = 1 := by
  intro c j
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand unitCube4.p_sh unitCube4.steps S
  have hc0 : c 0 = _ := hc 0
  have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2
  have hc3 : c 3 = _ := hc 3
  simp [unitCube4] at hc0 hc1 hc2 hc3
  fin_cases j
  · change c 0 = 0 ∨ c 0 = 1; omega
  · change c 1 = 0 ∨ c 1 = 1; omega
  · change c 2 = 0 ∨ c 2 = 1; omega
  · change c 3 = 0 ∨ c 3 = 1; omega

/-- `ordinaryTet` (`\eqref{ordinary}`): coords `(x, y_i, y_h, y_k)`.
    `0 ≤ x ≤ 3`, `y_i, y_h, y_k ∈ {0, 1}`, and `y_i + y_h ≤ x ≤ y_i + y_h + 1`
    (so `x = 0 → y_i = y_h = 0`, `x = 2 → 1 ≤ y_i + y_h`, `x = 3 → y_i = 1 ∧ y_h = 1`). -/
lemma ordinaryTet_corners (S : Finset (Fin 4)) :
    let c := corner ordinaryTet.p_sh ordinaryTet.steps S
    0 ≤ c 0 ∧ c 0 ≤ 3 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 1 + c 2 ≤ c 0 ∧ c 0 ≤ c 1 + c 2 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand ordinaryTet.p_sh ordinaryTet.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [ordinaryTet] at hc0 hc1 hc2 hc3
  omega

/-- `asymTet` (`\eqref{asym}`), `P`-box (shifted by `e`): coords `(x, y_i, y_h, y_k)`.
    `1 ≤ x ≤ 3`, `y_i, y_h, y_k ∈ {0, 1}`, and `y_i + 1 ≤ x ≤ y_i + 2`
    (so `x = 1 → y_i = 0` and `x = 3 → y_i = 1`). -/
lemma asymTet_pCorners (S : Finset (Fin 4)) :
    let c := corner asymTet.p_sh asymTet.steps S
    1 ≤ c 0 ∧ c 0 ≤ 3 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 1 + 1 ≤ c 0 ∧ c 0 ≤ c 1 + 2 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand asymTet.p_sh asymTet.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [asymTet] at hc0 hc1 hc2 hc3
  omega

/-- `asymTet` (`\eqref{asym}`), `Q`-box (unshifted): coords `(x, y_i, y_h, y_k)`.
    `0 ≤ x ≤ 2`, `y_i, y_h, y_k ∈ {0, 1}`, and `y_i ≤ x ≤ y_i + 1`
    (so `x = 0 → y_i = 0` and `x = 2 → y_i = 1`). -/
lemma asymTet_qCorners (S : Finset (Fin 4)) :
    let c := corner asymTet.q_sh asymTet.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 1 ≤ c 0 ∧ c 0 ≤ c 1 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand asymTet.q_sh asymTet.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [asymTet] at hc0 hc1 hc2 hc3
  omega

/-- `growth2Plain`: coords `(x, y_i, y_h, y_k)`, `x ∈ {1, 2}`, `y_i, y_h, y_k ∈ {0, 1}`. -/
lemma growth2Plain_corners (S : Finset (Fin 4)) :
    let c := corner growth2Plain.p_sh growth2Plain.steps S
    (c 0 = 1 ∨ c 0 = 2) ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand growth2Plain.p_sh growth2Plain.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [growth2Plain] at hc0 hc1 hc2 hc3
  omega

/-- `growth2Sheared`: coords `(x, y_i, y_h, y_k)`, `x ∈ {1, 2}`, `y_i ∈ {0, 1, 2}`,
    `y_h, y_k ∈ {0, 1}`, and `x - 1 ≤ y_i ≤ x` (so `x = 1 → y_i ≤ 1`, `x = 2 → 1 ≤ y_i`). -/
lemma growth2Sheared_corners (S : Finset (Fin 4)) :
    let c := corner growth2Sheared.p_sh growth2Sheared.steps S
    (c 0 = 1 ∨ c 0 = 2) ∧
    0 ≤ c 1 ∧ c 1 ≤ 2 ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 0 - 1 ≤ c 1 ∧ c 1 ≤ c 0 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand growth2Sheared.p_sh growth2Sheared.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [growth2Sheared] at hc0 hc1 hc2 hc3
  omega

/-- `tripleMember`: coords `(x, y_i, y_j, y_k)`.
    `0 ≤ x ≤ 4`, `0 ≤ y_i ≤ 2`, `y_j, y_k ∈ {0, 1}`, and by `y_i`:
    - `y_i = 0 → x ≤ 1 ∧ x = y_j`
    - `y_i = 1 → 1 ≤ x ∧ x ≤ 3`
    - `y_i = 2 → 3 ≤ x ∧ x ≤ 4`. -/
lemma tripleMember_corners (S : Finset (Fin 4)) :
    let c := corner tripleMember.p_sh tripleMember.steps S
    0 ≤ c 0 ∧ c 0 ≤ 4 ∧ 0 ≤ c 1 ∧ c 1 ≤ 2 ∧
    (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    (c 1 = 0 → c 0 = c 2) ∧
    (c 1 = 1 → 1 ≤ c 0 ∧ c 0 ≤ 3) ∧
    (c 1 = 2 → 3 ≤ c 0 ∧ c 0 ≤ 4) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand tripleMember.p_sh tripleMember.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [tripleMember] at hc0 hc1 hc2 hc3
  omega

/-- `tripleOutsideE2`: coords `(x, y_j, y_h, y_k)`.
    `0 ≤ x ≤ 4`, `y_j, y_h, y_k ∈ {0, 1}`, and `y_j + y_h + y_k ≤ x ≤ y_j + y_h + y_k + 1`. -/
lemma tripleOutsideE2_corners (S : Finset (Fin 4)) :
    let c := corner tripleOutsideE2.p_sh tripleOutsideE2.steps S
    0 ≤ c 0 ∧ c 0 ≤ 4 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 1 + c 2 + c 3 ≤ c 0 ∧ c 0 ≤ c 1 + c 2 + c 3 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand tripleOutsideE2.p_sh tripleOutsideE2.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [tripleOutsideE2] at hc0 hc1 hc2 hc3
  omega

/-- `fourBox` (`\eqref{fourbox}`): coords `(x, y_h, y_j, y_k)`.
    `0 ≤ x ≤ 4`, `y_h, y_j, y_k ∈ {0, 1}`, and `2*y_h + y_j ≤ x ≤ 2*y_h + y_j + 1`
    (so `x = 0 → y_h = y_j = 0`, `x = 1 → y_h = 0`, `x = 2 → y_h + y_j = 1`,
    `x = 3 → y_h = 1`, `x = 4 → y_h = 1 ∧ y_j = 1`). -/
lemma fourBox_corners (S : Finset (Fin 4)) :
    let c := corner fourBox.p_sh fourBox.steps S
    0 ≤ c 0 ∧ c 0 ≤ 4 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    2 * c 1 + c 2 ≤ c 0 ∧ c 0 ≤ 2 * c 1 + c 2 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand fourBox.p_sh fourBox.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [fourBox] at hc0 hc1 hc2 hc3
  omega

/-- `fourBoxShiftQ s`: `Q`-corners equal `fourBox` corners shifted by `unitVec s`. -/
lemma fourBoxShiftQ_qCorners (s : Fin 4) (S : Finset (Fin 4)) (j : Fin 4) :
    corner (fourBoxShiftQ s).q_sh (fourBoxShiftQ s).steps S j =
      corner fourBox.p_sh fourBox.steps S j + unitVec s j := by
  simp only [corner, fourBoxShiftQ]
  have hp : fourBox.p_sh j = 0 := by fin_cases j <;> rfl
  omega

/-- `fiveBox` (`\eqref{fivebox}`), `P`-box (shifted by `e`): coords `(x, y_h, y_j, y_k)`.
    `1 ≤ x ≤ 4`, `y_h, y_j, y_k ∈ {0, 1}`, and `y_h + y_j + 1 ≤ x ≤ y_h + y_j + 2`
    (so `x = 1 → y_h = y_j = 0`, `x = 3 → 1 ≤ y_h + y_j`, `x = 4 → y_h = 1 ∧ y_j = 1`). -/
lemma fiveBox_pCorners (S : Finset (Fin 4)) :
    let c := corner fiveBox.p_sh fiveBox.steps S
    1 ≤ c 0 ∧ c 0 ≤ 4 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 1 + c 2 + 1 ≤ c 0 ∧ c 0 ≤ c 1 + c 2 + 2 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand fiveBox.p_sh fiveBox.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [fiveBox] at hc0 hc1 hc2 hc3
  omega

/-- `fiveBox` (`\eqref{fivebox}`), `Q`-box (unshifted): coords `(x, y_h, y_j, y_k)`.
    `0 ≤ x ≤ 3`, `y_h, y_j, y_k ∈ {0, 1}`, and `y_h + y_j ≤ x ≤ y_h + y_j + 1`
    (so `x = 0 → y_h = y_j = 0`, `x = 2 → 1 ≤ y_h + y_j`, `x = 3 → y_h = 1 ∧ y_j = 1`). -/
lemma fiveBox_qCorners (S : Finset (Fin 4)) :
    let c := corner fiveBox.q_sh fiveBox.steps S
    0 ≤ c 0 ∧ c 0 ≤ 3 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 1 + c 2 ≤ c 0 ∧ c 0 ≤ c 1 + c 2 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand fiveBox.q_sh fiveBox.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [fiveBox] at hc0 hc1 hc2 hc3
  omega

/-- `fiveBoxShiftQ s`: `Q`-corners equal `fiveBox` `Q`-corners shifted by `unitVec s`. -/
lemma fiveBoxShiftQ_qCorners (s : Fin 4) (S : Finset (Fin 4)) (j : Fin 4) :
    corner (fiveBoxShiftQ s).q_sh (fiveBoxShiftQ s).steps S j =
      corner fiveBox.q_sh fiveBox.steps S j + unitVec s j := by
  simp only [corner, fiveBoxShiftQ]
  have hq : fiveBox.q_sh j = 0 := by fin_cases j <;> rfl
  omega

/-- `compNoZero` (Prop. `\ref{common}`, 0 zero slopes): coords `(x_1, x_2, y_1, y_2)`.
    Both pairs lie in `{(1, 0), (0, 1), (2, 0), (1, 1)}`, i.e., `0 ≤ x_1, y_1 ≤ 2`,
    `x_2, y_2 ∈ {0, 1}`, and `1 ≤ x_1 + x_2 ≤ 2`, `1 ≤ y_1 + y_2 ≤ 2`. -/
lemma compNoZero_corners (S : Finset (Fin 4)) :
    let c := corner compNoZero.p_sh compNoZero.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧ (c 1 = 0 ∨ c 1 = 1) ∧ 1 ≤ c 0 + c 1 ∧ c 0 + c 1 ≤ 2 ∧
    0 ≤ c 2 ∧ c 2 ≤ 2 ∧ (c 3 = 0 ∨ c 3 = 1) ∧ 1 ≤ c 2 + c 3 ∧ c 2 + c 3 ≤ 2 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand compNoZero.p_sh compNoZero.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [compNoZero] at hc0 hc1 hc2 hc3
  omega

/-- `compOneZero` (Prop. `\ref{common}`, 1 zero slope): coords `(x_1, x_2, y_1, r)`.
    `1 ≤ x_1 + x_2 ≤ 2`, `x_2, y_1 ∈ {0, 1}`, `0 ≤ r ≤ 2`, and `x_1 + x_2 - 1 ≤ r ≤ x_1 + x_2`
    (so `X = 1 → r ∈ {0, 1}` and `X = 2 → r ∈ {1, 2}`). -/
lemma compOneZero_corners (S : Finset (Fin 4)) :
    let c := corner compOneZero.p_sh compOneZero.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧ (c 1 = 0 ∨ c 1 = 1) ∧ 1 ≤ c 0 + c 1 ∧ c 0 + c 1 ≤ 2 ∧
    (c 2 = 0 ∨ c 2 = 1) ∧ 0 ≤ c 3 ∧ c 3 ≤ 2 ∧
    c 0 + c 1 - 1 ≤ c 3 ∧ c 3 ≤ c 0 + c 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand compOneZero.p_sh compOneZero.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [compOneZero] at hc0 hc1 hc2 hc3
  omega

/-- `compTwoZeroC2` (Prop. `\ref{common}`, 2 zero slopes, `c ≥ 2`): coords `(s, u, r, v)`.
    `u, v ∈ {0, 1}` and `(s, r) ∈ {(0, 0), (1, 1), (1, 2), (2, 3)}`. -/
lemma compTwoZeroC2_corners (S : Finset (Fin 4)) :
    let c := corner compTwoZeroC2.p_sh compTwoZeroC2.steps S
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    ((c 0 = 0 ∧ c 2 = 0) ∨ (c 0 = 1 ∧ c 2 = 1) ∨
     (c 0 = 1 ∧ c 2 = 2) ∨ (c 0 = 2 ∧ c 2 = 3)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand compTwoZeroC2.p_sh compTwoZeroC2.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [compTwoZeroC2] at hc0 hc1 hc2 hc3
  omega

/-- `compTwoZero11` (Prop. `\ref{common}`, 2 zero slopes, `c = d = 1`), `P`-box:
    coords `(s, u, r, v)`, `u, v ∈ {0, 1}`, and `(s, r) ∈ {(0, 0), (0, 1), (1, 1), (1, 2)}`. -/
lemma compTwoZero11_pCorners (S : Finset (Fin 4)) :
    let c := corner compTwoZero11.p_sh compTwoZero11.steps S
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    ((c 0 = 0 ∧ c 2 = 0) ∨ (c 0 = 0 ∧ c 2 = 1) ∨
     (c 0 = 1 ∧ c 2 = 1) ∨ (c 0 = 1 ∧ c 2 = 2)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand compTwoZero11.p_sh compTwoZero11.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [compTwoZero11] at hc0 hc1 hc2 hc3
  omega

/-- `compTwoZero11` (Prop. `\ref{common}`, 2 zero slopes, `c = d = 1`), `Q`-box:
    coords `(s, u, r, v)`, `u, v ∈ {0, 1}`, and `(s, r) ∈ {(1, 0), (1, 1), (2, 1), (2, 2)}`. -/
lemma compTwoZero11_qCorners (S : Finset (Fin 4)) :
    let c := corner compTwoZero11.q_sh compTwoZero11.steps S
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    ((c 0 = 1 ∧ c 2 = 0) ∨ (c 0 = 1 ∧ c 2 = 1) ∨
     (c 0 = 2 ∧ c 2 = 1) ∨ (c 0 = 2 ∧ c 2 = 2)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand compTwoZero11.q_sh compTwoZero11.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [compTwoZero11] at hc0 hc1 hc2 hc3
  omega

/-- `shiftedTri` (`\eqref{shifted}`): coords `(x, t, y_i, y_m)`.
    `(x, t) ∈ {(1, 0), (0, 1), (2, 0), (1, 1)}` (avoiding `(0, 0)` and `(2, 1)`), `y_m ∈ {0, 1}`,
    `0 ≤ y_i ≤ 2`, and `x + t - 1 ≤ y_i ≤ x + t`
    (so `x + t = 1 → y_i ∈ {0, 1}` and `x + t = 2 → y_i ∈ {1, 2}`). -/
lemma shiftedTri_corners (S : Finset (Fin 4)) :
    let c := corner shiftedTri.p_sh shiftedTri.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧ (c 1 = 0 ∨ c 1 = 1) ∧ 1 ≤ c 0 + c 1 ∧ c 0 + c 1 ≤ 2 ∧
    0 ≤ c 2 ∧ c 2 ≤ 2 ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 0 + c 1 - 1 ≤ c 2 ∧ c 2 ≤ c 0 + c 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand shiftedTri.p_sh shiftedTri.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [shiftedTri] at hc0 hc1 hc2 hc3
  omega

/-- `plainTri` (`\eqref{plain}`): coords `(x, t, y_s, y_m)`.
    `0 ≤ x ≤ 2`, `t, y_s, y_m ∈ {0, 1}`, and `y_s ≤ x ≤ y_s + 1`
    (so `x = 0 → y_s = 0` and `x = 2 → y_s = 1`). -/
lemma plainTri_corners (S : Finset (Fin 4)) :
    let c := corner plainTri.p_sh plainTri.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 2 ≤ c 0 ∧ c 0 ≤ c 2 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand plainTri.p_sh plainTri.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [plainTri] at hc0 hc1 hc2 hc3
  omega

/-- `tetBox` (`\eqref{tetbox}`, Prop. `\ref{extras-prop}`): coords `(x, t, y_i, y_k)`.
    `0 ≤ x ≤ 2`, `t ∈ {0, 1}`, `0 ≤ y_i ≤ 2`, `y_k ∈ {0, 1}`, `1 ≤ y_i + y_k ≤ 2`, and by `x`:
    - `x = 0 → (y_i, y_k) ∈ {(1, 0), (0, 1)}` (`y_i + y_k = 1`)
    - `x = 1 → (y_i, y_k) ∈ {(1, 0), (0, 1), (2, 0), (1, 1)}` (`1 ≤ y_i + y_k ≤ 2`)
    - `x = 2 → (y_i, y_k) ∈ {(2, 0), (1, 1)}` (`y_i + y_k = 2` and `t + y_i + y_k ≤ 3`). -/
lemma tetBox_corners (S : Finset (Fin 4)) :
    let c := corner tetBox.p_sh tetBox.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧ (c 1 = 0 ∨ c 1 = 1) ∧
    0 ≤ c 2 ∧ c 2 ≤ 2 ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    1 ≤ c 2 + c 3 ∧ c 2 + c 3 ≤ 2 ∧
    (c 0 = 0 → (c 2 = 1 ∧ c 3 = 0) ∨ (c 2 = 0 ∧ c 3 = 1)) ∧
    (c 0 = 1 → (c 2 = 1 ∧ c 3 = 0) ∨ (c 2 = 0 ∧ c 3 = 1) ∨
               (c 2 = 2 ∧ c 3 = 0) ∨ (c 2 = 1 ∧ c 3 = 1)) ∧
    (c 0 = 2 → (c 2 = 2 ∧ c 3 = 0) ∨ (c 2 = 1 ∧ c 3 = 1)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand tetBox.p_sh tetBox.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [tetBox] at hc0 hc1 hc2 hc3
  omega

/-- `singleZero` (`\eqref{singlezero}`, unshifted): coords `(s, u, v, w)`.
    `0 ≤ s ≤ 2`, `u, v, w ∈ {0, 1}`, and `v ≤ s ≤ v + 1`
    (so `s = 0 → v = 0` and `s = 2 → v = 1`). -/
lemma singleZero_corners (S : Finset (Fin 4)) :
    let c := corner singleZero.p_sh singleZero.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 2 ≤ c 0 ∧ c 0 ≤ c 2 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand singleZero.p_sh singleZero.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [singleZero] at hc0 hc1 hc2 hc3
  omega

/-- `singleZeroShiftP` (`\eqref{singlezero}`, `P`-box shifted by `e_s`): coords `(s, u, v, w)`.
    `1 ≤ s ≤ 3`, `u, v, w ∈ {0, 1}`, and `v + 1 ≤ s ≤ v + 2`
    (so `s = 1 → v = 0` and `s = 3 → v = 1`). -/
lemma singleZeroShiftP_pCorners (S : Finset (Fin 4)) :
    let c := corner singleZeroShiftP.p_sh singleZeroShiftP.steps S
    1 ≤ c 0 ∧ c 0 ≤ 3 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 2 + 1 ≤ c 0 ∧ c 0 ≤ c 2 + 2 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand singleZeroShiftP.p_sh singleZeroShiftP.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [singleZeroShiftP] at hc0 hc1 hc2 hc3
  omega

/-- `twoSharedBoth`: coords `(s, u, v, w)`.
    `0 ≤ s ≤ 3`, `u, v, w ∈ {0, 1}`, and `v + w ≤ s ≤ v + w + 1`
    (so `s = 0 → v = w = 0`, `s = 2 → 1 ≤ v + w`, `s = 3 → v = 1 ∧ w = 1`). -/
lemma twoSharedBoth_corners (S : Finset (Fin 4)) :
    let c := corner twoSharedBoth.p_sh twoSharedBoth.steps S
    0 ≤ c 0 ∧ c 0 ≤ 3 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 2 + c 3 ≤ c 0 ∧ c 0 ≤ c 2 + c 3 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand twoSharedBoth.p_sh twoSharedBoth.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [twoSharedBoth] at hc0 hc1 hc2 hc3
  omega

/-- `zeroMax1Other`: coords `(x, t, y_s, y_m)`.
    `0 ≤ x, t ≤ 2`, `y_s, y_m ∈ {0, 1}`, `y_s ≤ x ≤ y_s + 1`, and `y_s ≤ t ≤ y_s + 1`
    (so `y_s = 0 → x, t ≤ 1`, while `y_s = 1 → 1 ≤ x, t`). -/
lemma zeroMax1Other_corners (S : Finset (Fin 4)) :
    let c := corner zeroMax1Other.p_sh zeroMax1Other.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧ 0 ≤ c 1 ∧ c 1 ≤ 2 ∧
    (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 2 ≤ c 0 ∧ c 0 ≤ c 2 + 1 ∧ c 2 ≤ c 1 ∧ c 1 ≤ c 2 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand zeroMax1Other.p_sh zeroMax1Other.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [zeroMax1Other] at hc0 hc1 hc2 hc3
  omega

/-- `zeroMax1Self`: coords `(x, t, y_k, y_m)`.
    `0 ≤ x, t ≤ 2`, `y_k, y_m ∈ {0, 1}`, and:
    - `y_k = 0 → (x ≤ 1 ∧ t ≤ 1) ∨ (x = 2 ∧ t = 1)`
    - `y_k = 1 → (x = 0 ∧ t = 1) ∨ (x = 1 ∧ t = 1) ∨ (x = 1 ∧ t = 2) ∨ (x = 2 ∧ t = 2)`. -/
lemma zeroMax1Self_corners (S : Finset (Fin 4)) :
    let c := corner zeroMax1Self.p_sh zeroMax1Self.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧ 0 ≤ c 1 ∧ c 1 ≤ 2 ∧
    (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    (c 2 = 0 → (c 0 ≤ 1 ∧ c 1 ≤ 1) ∨ (c 0 = 2 ∧ c 1 = 1)) ∧
    (c 2 = 1 → (c 0 = 0 ∧ c 1 = 1) ∨ (c 0 = 1 ∧ c 1 = 1) ∨
               (c 0 = 1 ∧ c 1 = 2) ∨ (c 0 = 2 ∧ c 1 = 2)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand zeroMax1Self.p_sh zeroMax1Self.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [zeroMax1Self] at hc0 hc1 hc2 hc3
  omega

/-- `zeroGrow2`: coords `(t, x, y_i, y_k)`.
    `0 ≤ t ≤ 2`, `x, y_k ∈ {0, 1}`, `0 ≤ y_i ≤ 2`, and:
    - `t = 0 → y_i ≤ 1 ∧ y_k = 0`
    - `t = 1 → y_i + y_k ≤ 2`
    - `t = 2 → (y_i = 1 ∨ y_i = 2) ∧ y_k = 1`. -/
lemma zeroGrow2_corners (S : Finset (Fin 4)) :
    let c := corner zeroGrow2.p_sh zeroGrow2.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧ (c 1 = 0 ∨ c 1 = 1) ∧
    0 ≤ c 2 ∧ c 2 ≤ 2 ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    (c 0 = 0 → c 2 ≤ 1 ∧ c 3 = 0) ∧
    (c 0 = 1 → c 2 + c 3 ≤ 2) ∧
    (c 0 = 2 → (c 2 = 1 ∨ c 2 = 2) ∧ c 3 = 1) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand zeroGrow2.p_sh zeroGrow2.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [zeroGrow2] at hc0 hc1 hc2 hc3
  omega

/-- `zeroGrow3a`: coords `(t, x, y_i, y_m)`.
    `x, y_m ∈ {0, 1}` and `(t, y_i) ∈ {(0, 0), (1, 1), (1, 2), (2, 3)}`. -/
lemma zeroGrow3a_corners (S : Finset (Fin 4)) :
    let c := corner zeroGrow3a.p_sh zeroGrow3a.steps S
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    ((c 0 = 0 ∧ c 2 = 0) ∨ (c 0 = 1 ∧ c 2 = 1) ∨
     (c 0 = 1 ∧ c 2 = 2) ∨ (c 0 = 2 ∧ c 2 = 3)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand zeroGrow3a.p_sh zeroGrow3a.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [zeroGrow3a] at hc0 hc1 hc2 hc3
  omega

/-- `zeroGrow3b`, `P`-box: coords `(t, x, y_i, y_m)`,
    `x, y_m ∈ {0, 1}` and `(t, y_i) ∈ {(0, 0), (0, 1), (1, 1), (1, 2)}`. -/
lemma zeroGrow3b_pCorners (S : Finset (Fin 4)) :
    let c := corner zeroGrow3b.p_sh zeroGrow3b.steps S
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    ((c 0 = 0 ∧ c 2 = 0) ∨ (c 0 = 0 ∧ c 2 = 1) ∨
     (c 0 = 1 ∧ c 2 = 1) ∨ (c 0 = 1 ∧ c 2 = 2)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand zeroGrow3b.p_sh zeroGrow3b.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [zeroGrow3b] at hc0 hc1 hc2 hc3
  omega

/-- `zeroGrow3b`, `Q`-box: coords `(t, x, y_i, y_m)`,
    `x, y_m ∈ {0, 1}` and `(t, y_i) ∈ {(1, 0), (1, 1), (2, 1), (2, 2)}`. -/
lemma zeroGrow3b_qCorners (S : Finset (Fin 4)) :
    let c := corner zeroGrow3b.q_sh zeroGrow3b.steps S
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    ((c 0 = 1 ∧ c 2 = 0) ∨ (c 0 = 1 ∧ c 2 = 1) ∨
     (c 0 = 2 ∧ c 2 = 1) ∨ (c 0 = 2 ∧ c 2 = 2)) := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand zeroGrow3b.q_sh zeroGrow3b.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [zeroGrow3b] at hc0 hc1 hc2 hc3
  omega

/-- `tetLen2` (App. `\ref{off}`, `2Δ_3`): coords `(x, y_s, y_i, y_j)`.
    `0 ≤ x ≤ 2`, `y_s, y_i, y_j ∈ {0, 1}`, and `y_s ≤ x ≤ y_s + 1`
    (so `x = 0 → y_s = 0` and `x = 2 → y_s = 1`). -/
lemma tetLen2_corners (S : Finset (Fin 4)) :
    let c := corner tetLen2.p_sh tetLen2.steps S
    0 ≤ c 0 ∧ c 0 ≤ 2 ∧
    (c 1 = 0 ∨ c 1 = 1) ∧ (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 1 ≤ c 0 ∧ c 0 ≤ c 1 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand tetLen2.p_sh tetLen2.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [tetLen2] at hc0 hc1 hc2 hc3
  omega

/-- `prismShearW` (App. `\ref{off}`, prism `w`-shear): coords `(w, t, y_1, y_2)`.
    `w, y_1, y_2 ∈ {0, 1}`, `0 ≤ t ≤ 2`, and `w ≤ t ≤ w + 1`
    (so `t = 0 → w = 0` and `t = 2 → w = 1`). -/
lemma prismShearW_corners (S : Finset (Fin 4)) :
    let c := corner prismShearW.p_sh prismShearW.steps S
    (c 0 = 0 ∨ c 0 = 1) ∧ 0 ≤ c 1 ∧ c 1 ≤ 2 ∧
    (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 0 ≤ c 1 ∧ c 1 ≤ c 0 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand prismShearW.p_sh prismShearW.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [prismShearW] at hc0 hc1 hc2 hc3
  omega

/-- `prismShearS` (App. `\ref{off}`, prism `y_s`-shear): coords `(w, t, y_s, y_2)`.
    `w, y_s, y_2 ∈ {0, 1}`, `0 ≤ t ≤ 2`, and `y_s ≤ t ≤ y_s + 1`
    (so `t = 0 → y_s = 0` and `t = 2 → y_s = 1`). -/
lemma prismShearS_corners (S : Finset (Fin 4)) :
    let c := corner prismShearS.p_sh prismShearS.steps S
    (c 0 = 0 ∨ c 0 = 1) ∧ 0 ≤ c 1 ∧ c 1 ≤ 2 ∧
    (c 2 = 0 ∨ c 2 = 1) ∧ (c 3 = 0 ∨ c 3 = 1) ∧
    c 2 ≤ c 1 ∧ c 1 ≤ c 2 + 1 := by
  intro c
  obtain ⟨a0, a1, a2, a3, h0, h1, h2, h3, hc⟩ :=
    corner_expand prismShearS.p_sh prismShearS.steps S
  have hc0 : c 0 = _ := hc 0; have hc1 : c 1 = _ := hc 1
  have hc2 : c 2 = _ := hc 2; have hc3 : c 3 = _ := hc 3
  simp [prismShearS] at hc0 hc1 hc2 hc3
  omega

end CornerRanges

end Oda4D
