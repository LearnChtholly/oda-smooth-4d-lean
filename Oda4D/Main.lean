/-
  Oda4D/Main.lean
  Grand Finale — Assembly of the 4-Dimensional Common-Fan Oda Theorem (Theorem 1.1)
  and its Corollaries (Corollary 1.2: smooth 4D IDP & finite list addition).

  Structure:
  1. Bridge lemmas unifying local box predicates (`UnmarkedBoxAt`, `HasConeBox`, `CompBoxAt`,
     `HasBoxAt`) and narrow-projection theorems (`narrow_sum_two_split_4d`,
     `narrow_simplex_middle_split_4d`).
  2. Section 4.1 Incidence Lemmas:
     - Rebinding a marked tetrahedron `SimplexFacet` onto any cone `σ` containing `S.xRay`.
     - Constructing `TriFace4D` / `TriConfig` from any missing 2D unit-square corner at `σ`.
     - Incidence Theorem (a) (`marked_tet_contains_incident_tri`): any marked tetrahedron
       with positive slope meeting a triangular 2-face contains it (`S.xRay ∈ {T.xRay, T.tRay}`).
     - Incidence Theorem (b) (`shared_edge_marked_tris_span_tet`): two marked triangles through
       `σ` sharing an edge span a marked tetrahedron containing `σ`.
  3. Local vertex classification (`cone_box_or_split_4d`): every maximal cone `σ` either splits
     `z` globally or supplies a unimodular 4D box (`HasBoxAt P Q z σ`), dispatching across
     marked tetrahedra, unmarked vertices, complementary marks, and single marks (positive/zero).
  4. Global Assembly (`oda_4d_common_fan`, `oda_4d_common_fan_set_eq`, `oda_4d_common_fan_int_set_eq`,
     `SmoothPolytopeD.smul`, `oda_4d_common_fan_list`, `smooth_4d_idp`).
-/
import Oda4D.Defs
import Oda4D.Combinatorics
import Oda4D.Geometry
import Oda4D.LinkFan4D
import Oda4D.BoxTemplates
import Oda4D.Criteria
import Oda4D.Planar
import Oda4D.MiddleCone
import Oda4D.Slices
import Oda4D.Narrow
import Oda4D.Unmarked
import Oda4D.Tetrahedron
import Oda4D.Complementary
import Oda4D.SingleMarkPos
import Oda4D.SingleMarkZero

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace Oda4D

open CommonFan (toReal toReal_add toReal_sub toReal_neg toReal_zero toReal_smul toReal_injective
  pairing intPairing pairing_toReal pairing_add_right pairing_sub_right pairing_neg_right
  pairing_add_left pairing_smul_left pairing_smul_right pairing_sum_left pairing_sum_right
  intPairing_add_right intPairing_sub_right intPairing_smul_right)

/-! ### 1. Clean Bridge Lemmas -/

section Bridges

variable {F : SmoothFanD 4}

lemma unmarkedBoxAt_iff_hasBoxAt {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx} :
    UnmarkedBoxAt P Q z σ ↔ HasBoxAt P Q z σ := Iff.rfl

lemma hasConeBox_iff_hasBoxAt {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx} :
    HasConeBox P Q z σ ↔ HasBoxAt P Q z σ := Iff.rfl

lemma compBoxAt_iff_hasBoxAt {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ} {σ : F.ConeIdx} :
    CompBoxAt P Q z σ ↔ HasBoxAt P Q z σ := Iff.rfl

lemma narrow_sum_two_bridge_tet {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) :
    (TetNarrowSumTwo P ∨ TetNarrowSumTwo Q) → Split P Q z := by
  rintro (hP | hQ)
  · exact narrow_sum_two_split_4d P Q z hz hP
  · exact narrow_sum_two_split_4d_right P Q z hz hQ

lemma narrow_sum_two_bridge_unmarked {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) :
    (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧
      ((∀ x, ∑ r ∈ M, D P r x = 2) ∨ (∀ x, ∑ r ∈ M, D Q r x = 2))) → Split P Q z := by
  rintro ⟨M, hM, hP | hQ⟩
  · exact narrow_sum_two_split_4d P Q z hz ⟨M, hM, hP⟩
  · exact narrow_sum_two_split_4d_right P Q z hz ⟨M, hM, hQ⟩

lemma narrow_sum_two_bridge_comp {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) :
    ∀ L : SmoothPolytopeD F, (L = P ∨ L = Q) →
      (∃ M : Finset F.RayIdx, 3 ≤ M.card ∧ ∀ x : Fin 4 → ℤ, ∑ r ∈ M, D L r x = 2) →
      Split P Q z := by
  rintro L (rfl | rfl) hM
  · exact narrow_sum_two_split_4d L Q z hz hM
  · exact narrow_sum_two_split_4d_right P L z hz hM

lemma narrow_simplex_mid_bridge (P Q : SmoothPolytopeD F) {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) :
    (NarrowSimplexMid P ∨ NarrowSimplexMid Q) → Split P Q z := by
  rintro (⟨r0, r1, v, hopp, hwidth, hind, hslice⟩ | ⟨r0, r1, v, hopp, hwidth, hind, hslice⟩)
  · let S : ParallelSlab2 P := ⟨r0, r1, hopp, hwidth⟩
    let hs : IsMiddleSimplex S := ⟨fun k => toReal (v k), hind, hslice⟩
    exact narrow_simplex_middle_split_4d S hs Q z hz
  · let S : ParallelSlab2 Q := ⟨r0, r1, hopp, hwidth⟩
    let hs : IsMiddleSimplex S := ⟨fun k => toReal (v k), hind, hslice⟩
    exact (narrow_simplex_middle_split_4d S hs P z (inP_add_comm hz)).flip

/-- Convert a `TriFace4D F` directly into a `TriConfig F` (preserving `xRay`, `tRay`, `yRay`,
    `b`, `c`, `baseCone`, and side length `a`). -/
def TriFace4D.toTriConfig (T : TriFace4D F) : TriConfig F where
  xRay := T.xRay
  tRay := T.tRay
  yRay := T.yRay
  b := T.b
  c := T.c
  ray_sum := T.ray_sum
  baseCone := T.baseCone
  xIdx := T.xIdx
  tIdx := T.tIdx
  yIdx j i _ := T.yIdx j i
  coneRays_xIdx := T.coneRays_xIdx
  coneRays_tIdx := T.coneRays_tIdx
  coneRays_yIdx j i hij := T.coneRays_yIdx j i hij
  yRay_not_mem := T.yRay_not_mem
  xRay_ne_tRay := T.xRay_ne_tRay

@[simp] lemma TriFace4D.toTriConfig_a (T : TriFace4D F) (L : SmoothPolytopeD F) :
    T.toTriConfig.a L = T.a L := rfl

end Bridges

/-! ### 2. Section 4.1 Incidence Lemmas -/

section Incidence

variable {F : SmoothFanD 4}

private lemma eq_zero_of_intPairing_edgeStep_4d (σ : F.ConeIdx) (v : Fin 4 → ℤ)
    (hv : ∀ j : Fin 4, intPairing v (F.edgeStep σ j) = 0) : v = 0 := by
  let Emat : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun j k => F.edgeStep σ j k)
  have hmul := unimodInv_mul (F.edgeBasis_unimod σ)
  ext k
  have hrow : ∀ m : Fin 4, ∑ j : Fin 4, unimodInv Emat k j * Emat j m = if k = m then 1 else 0 := by
    intro m
    simpa [Emat, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul k) m
  have h0 : ∑ j : Fin 4, unimodInv Emat k j * intPairing v (F.edgeStep σ j) = 0 := by simp [hv]
  have h1 : ∑ j : Fin 4, unimodInv Emat k j * intPairing v (F.edgeStep σ j) = v k := by
    simp only [intPairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ m : Fin 4, ∑ j : Fin 4, unimodInv Emat k j * (v m * F.edgeStep σ j m)
        = ∑ m : Fin 4, (∑ j : Fin 4, unimodInv Emat k j * Emat j m) * v m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by simp only [Emat, Matrix.of_apply]; ring
      _ = ∑ m : Fin 4, (if k = m then (1 : ℤ) else 0) * v m :=
          Finset.sum_congr rfl fun m _ => by rw [hrow m]
      _ = v k := by simp
  simp only [Pi.zero_apply]; linarith

private lemma eq_of_intPairing_edgeStep_4d (σ : F.ConeIdx) {u v : Fin 4 → ℤ}
    (h : ∀ j : Fin 4, intPairing u (F.edgeStep σ j) = intPairing v (F.edgeStep σ j)) : u = v := by
  have hsub : u - v = 0 := eq_zero_of_intPairing_edgeStep_4d σ (u - v) fun j => by
    have hdiff : intPairing (u - v) (F.edgeStep σ j)
        = intPairing u (F.edgeStep σ j) - intPairing v (F.edgeStep σ j) := by
      simp [intPairing, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff, h j, sub_self]
  exact sub_eq_zero.mp hsub

private lemma twoFacePt_one_one (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {j1 j2 : Fin 4} (hne : j1 ≠ j2) :
    twoFacePt L σ j1 j2 1 1 = L.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2 := by
  unfold twoFacePt chartPt
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin 4)))]
  · rw [Finset.sum_pair hne]; simp [hne.symm]
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [hl.1, hl.2]

private lemma exists_unique_one_of_sum_one {n : ℕ} {f : Fin n → ℤ}
    (hnn : ∀ i, 0 ≤ f i) (hsum : ∑ i : Fin n, f i = 1) :
    ∃ k : Fin n, f k = 1 ∧ ∀ i : Fin n, i ≠ k → f i = 0 := by
  have hex : ∃ k : Fin n, 0 < f k := by
    by_contra h; push Not at h
    have hle : ∑ i : Fin n, f i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    omega
  obtain ⟨k, hk⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)
  have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase k, f i := Finset.sum_nonneg fun i _ => hnn i
  have hk1 : f k = 1 := by omega
  have hrest0 : ∑ i ∈ Finset.univ.erase k, f i = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp hrest0
  exact ⟨k, hk1, fun i hik => hall i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)⟩

/-- If a marked tetrahedron `S : SimplexFacet F` (`S.a L = 1`) has `S.xRay` incident to a maximal
    cone `σ`, then `σ` shares the exact same cone rays as some `S.baseCone k`, and we can rebind
    `S` into `S' : SimplexFacet F` with `S'.baseCone k = σ` and identical `xRay, yRay, b` (hence
    identical side lengths `S'.a M = S.a M` on every polytope `M`). -/
lemma simplexFacet_rebind_baseCone (S : SimplexFacet F) (L : SmoothPolytopeD F)
    (haL : S.a L = 1) (σ : F.ConeIdx) (hx_in : ∃ l : Fin 4, F.coneRays σ l = S.xRay) :
    ∃ (S' : SimplexFacet F) (k : Fin 4),
      S'.baseCone k = σ ∧ ∀ M : SmoothPolytopeD F, S'.a M = S.a M := by
  obtain ⟨lx, hlx⟩ := hx_in
  have hx0 : D L S.xRay (L.vertex σ) = 0 := by rw [← hlx, D_tight]
  have hsum := S.mass_sum L (L.vertex σ)
  rw [haL, hx0, mul_zero, add_zero] at hsum
  obtain ⟨k, hk1, hk0⟩ := exists_unique_one_of_sum_one (fun i => InP.vert L σ (S.yRay i)) hsum
  have hσ_not_yk : ∀ l : Fin 4, F.coneRays σ l ≠ S.yRay k := by
    intro l hl
    have h0 : D L (S.yRay k) (L.vertex σ) = 0 := by rw [← hl, D_tight]
    omega
  have hσ_has : ∀ i : Fin 4, ∃ l : Fin 4, F.coneRays σ l = if i = k then S.xRay else S.yRay i := by
    intro i
    by_cases hik : i = k
    · subst hik; exact ⟨lx, by simpa using hlx⟩
    · simp only [ite_eq_right hik]
      exact exists_coneRay_of_D_eq_zero (hk0 i hik)
  choose permFun hpermFun using hσ_has
  have hpermInj : Function.Injective permFun := by
    intro a b hab
    have hray := (hpermFun a).symm.trans ((congrArg (F.coneRays σ) hab).trans (hpermFun b))
    by_cases ha : a = k <;> by_cases hb : b = k
    · exact ha.trans hb.symm
    · subst ha; simp only [ite_true, ite_eq_right hb] at hray
      exact (S.yRay_ne_xRay b hray.symm).elim
    · subst hb; simp only [ite_true, ite_eq_right ha] at hray
      exact (S.yRay_ne_xRay a hray).elim
    · simp only [ite_eq_right ha, ite_eq_right hb] at hray
      exact S.yRay_injective hray
  let permσ : Equiv.Perm (Fin 4) := Equiv.ofBijective permFun (Finite.injective_iff_bijective.mp hpermInj)
  let S' : SimplexFacet F :=
    { xRay := S.xRay
      yRay := S.yRay
      b := S.b
      ray_sum := S.ray_sum
      baseCone := fun j => if j = k then σ else S.baseCone j
      basePerm := fun j => if j = k then permσ else S.basePerm j
      baseCone_ray := fun j i => by
        by_cases hjk : j = k
        · subst hjk; simpa [permσ] using hpermFun i
        · simp only [ite_eq_right hjk]; exact S.baseCone_ray j i
      yRay_not_mem := fun j l => by
        by_cases hjk : j = k
        · subst hjk; simpa using hσ_not_yk l
        · simp only [ite_eq_right hjk]; exact S.yRay_not_mem j l }
  exact ⟨S', k, by simp [S'], fun _ => rfl⟩

/-- Construct a `TriFace4D F` directly from a missing 2D unit-square corner at `σ` along `(j1, j2)`
    on a witnessing side `L`, with complementary directions `(j3, j4)`. -/
lemma build_triFace_of_missing_square (L : SmoothPolytopeD F) (σ : F.ConeIdx)
    {j1 j2 j3 j4 : Fin 4}
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h14 : j1 ≠ j4)
    (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4)
    (hmiss : ¬ InP L (L.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2)) :
    ∃ T : TriFace4D F,
      T.xRay = F.coneRays σ j3 ∧
      T.tRay = F.coneRays σ j4 ∧
      T.yRay 0 = oppRay F σ j1 ∧
      T.yRay 1 = F.coneRays σ j1 ∧
      T.yRay 2 = F.coneRays σ j2 ∧
      T.baseCone 0 = σ ∧
      T.baseCone 1 = F.adj σ j1 ∧
      T.baseCone 2 = F.adj σ j2 ∧
      T.xIdx 0 = j3 ∧
      T.tIdx 0 = j4 ∧
      T.a L = 1 ∧
      L.edgeLength σ j1 = 1 ∧
      oppRay F σ j1 = oppRay F σ j2 := by
  have hmiss' : ¬ InP L (twoFacePt L σ j1 j2 1 1) := by rwa [twoFacePt_one_one L σ h12]
  obtain ⟨hlen1, _, hopp12, hE2⟩ := twoface_missing_one_one_is_unit_triangle L σ h12 hmiss'
  set U := oppRay F σ j1
  set r1 := F.coneRays σ j1
  set r2 := F.coneRays σ j2
  set r3 := F.coneRays σ j3
  set r4 := F.coneRays σ j4
  have hE1 : E F U (F.edgeStep σ j1) = 1 := E_oppRay_edgeStep F σ j1
  set b : ℤ := -E F U (F.edgeStep σ j3)
  set c : ℤ := -E F U (F.edgeStep σ j4)
  have hray_sum : ∑ i : Fin 3, F.ray (![U, r1, r2] i) = b • F.ray r3 + c • F.ray r4 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine eq_of_intPairing_edgeStep_4d σ fun l => ?_
    have hadd : ∀ u v w : Fin 4 → ℤ, intPairing (u + v) w = intPairing u w + intPairing v w :=
      fun u v w => by simp [intPairing, add_mul, Finset.sum_add_distrib]
    have hsm : ∀ (n : ℤ) (u w : Fin 4 → ℤ), intPairing (n • u) w = n * intPairing u w :=
      fun n u w => by simp [intPairing, Finset.mul_sum, mul_assoc]
    rw [hadd, hadd, hadd, hsm, hsm]
    rcases fin4_exhaust_four h12.symm h13.symm h14.symm h23 h24 h34 l with hl | hl | hl | hl
    · rw [hl]
      change E F U (F.edgeStep σ j1) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j1) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j1) =
        b * intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j1) +
        c * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j1)
      rw [hE1, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h12.symm, h13.symm, h14.symm]
    · rw [hl]
      change E F U (F.edgeStep σ j2) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j2) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j2) =
        b * intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j2) +
        c * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j2)
      rw [hE2, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h12, h23.symm, h24.symm]
    · rw [hl]
      change E F U (F.edgeStep σ j3) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j3) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j3) =
        b * intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j3) +
        c * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j3)
      rw [F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h13, h23, h34.symm, b]
    · rw [hl]
      change E F U (F.edgeStep σ j4) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j4) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j4) =
        b * intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j4) +
        c * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j4)
      rw [F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h14, h24, h34, c]
  have hr12 : r1 ≠ r2 := fun e => h12 (F.coneRays_injective σ e)
  have hr13 : r1 ≠ r3 := fun e => h13 (F.coneRays_injective σ e)
  have hr14 : r1 ≠ r4 := fun e => h14 (F.coneRays_injective σ e)
  have hr23 : r2 ≠ r3 := fun e => h23 (F.coneRays_injective σ e)
  have hr24 : r2 ≠ r4 := fun e => h24 (F.coneRays_injective σ e)
  have hr34 : r3 ≠ r4 := fun e => h34 (F.coneRays_injective σ e)
  have hU_ne : ∀ l : Fin 4, F.coneRays σ l ≠ U := fun l => oppRay_ne_coneRays F σ j1 l
  let p0 : Fin 4 ≃ Fin 4 := equivOfFour j3 j4 j1 j2 h34 h13.symm h23.symm h14.symm h24.symm h12
  let p1 : Fin 4 ≃ Fin 4 := conePermOfFour (F.adj σ j1) r3 r4 U r2
    (F.adj_shares σ j1 j3 h13.symm) (F.adj_shares σ j1 j4 h14.symm)
    ⟨oppIdx F σ j1, rfl⟩ (F.adj_shares σ j1 j2 h12.symm)
    hr34 (hU_ne j3) hr23.symm (hU_ne j4) hr24.symm (hU_ne j2).symm
  let p2 : Fin 4 ≃ Fin 4 := conePermOfFour (F.adj σ j2) r3 r4 U r1
    (F.adj_shares σ j2 j3 h23.symm) (F.adj_shares σ j2 j4 h24.symm)
    ⟨oppIdx F σ j2, hopp12.symm⟩ (F.adj_shares σ j2 j1 h12)
    hr34 (hU_ne j3) hr13.symm (hU_ne j4) hr14.symm (hU_ne j1).symm
  let T : TriFace4D F :=
    { xRay := r3
      tRay := r4
      yRay := ![U, r1, r2]
      b := b
      c := c
      ray_sum := hray_sum
      baseCone := ![σ, F.adj σ j1, F.adj σ j2]
      basePerm := ![p0, p1, p2]
      baseCone_ray := fun j => by
        have hp1 := conePermOfFour_apply (F.adj σ j1) r3 r4 U r2
          (F.adj_shares σ j1 j3 h13.symm) (F.adj_shares σ j1 j4 h14.symm)
          ⟨oppIdx F σ j1, rfl⟩ (F.adj_shares σ j1 j2 h12.symm)
          hr34 (hU_ne j3) hr23.symm (hU_ne j4) hr24.symm (hU_ne j2).symm
        have hp2 := conePermOfFour_apply (F.adj σ j2) r3 r4 U r1
          (F.adj_shares σ j2 j3 h23.symm) (F.adj_shares σ j2 j4 h24.symm)
          ⟨oppIdx F σ j2, hopp12.symm⟩ (F.adj_shares σ j2 j1 h12)
          hr34 (hU_ne j3) hr13.symm (hU_ne j4) hr14.symm (hU_ne j1).symm
        fin_cases j
        · refine ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2⟩
        · exact ⟨hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2⟩
      yRay_not_mem := fun j l => by
        fin_cases j
        · exact hU_ne l
        · exact F.adj_not_mem σ j1 l
        · exact F.adj_not_mem σ j2 l }
  have haL1 : T.a L = 1 := by
    have h0 := T.D_yRay_baseCone_self L 0
    change D L U (L.vertex σ) = T.a L at h0
    rw [D_oppRay_eq_edgeLength, hlen1] at h0
    exact h0.symm
  exact ⟨T, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, haL1, hlen1, hopp12⟩

/-- **Section 4.1 Incidence Theorem (a):**
    Any marked tetrahedron `S` (`S.a L_S = 1`) with positive slope (`1 ≤ S.b`) meeting a
    triangular 2-face `T : TriFace4D F` at a base vertex `T.baseCone j` must contain `T`
    (`S.xRay = T.xRay ∨ S.xRay = T.tRay`), and in particular `S.xRay` is incident to EVERY
    base vertex `T.baseCone j'` of `T`. -/
theorem marked_tet_contains_incident_tri (S : SimplexFacet F) (L_S : SmoothPolytopeD F)
    (haS : S.a L_S = 1) (hbS : 1 ≤ S.b) (T : TriFace4D F)
    {j : Fin 3} {l : Fin 4} (hinc : F.coneRays (T.baseCone j) l = S.xRay) :
    S.xRay = T.xRay ∨ S.xRay = T.tRay := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hne_x, hne_t⟩ := hnot
  -- Identify `S.xRay` as `T.yRay i` for some `i ≠ j` (with third label `k`).
  obtain ⟨k0, hk0⟩ : ∃ k0 : Fin 4, T.basePerm j k0 = l :=
    ⟨(T.basePerm j).symm l, Equiv.apply_symm_apply _ _⟩
  rw [← hk0] at hinc
  have hex_ik : ∃ i k : Fin 3, i ≠ j ∧ k ≠ j ∧ i ≠ k ∧ S.xRay = T.yRay i := by
    have hbr := T.baseCone_ray j
    rcases fin4_cases_eq k0 with rfl | rfl | rfl | rfl
    · exact (hne_x (hinc.symm.trans hbr.1)).elim
    · exact (hne_t (hinc.symm.trans hbr.2.1)).elim
    · exact ⟨j.succAbove 0, j.succAbove 1, (comp_fin3_other_two j).1,
        (comp_fin3_other_two j).2.1, (comp_fin3_other_two j).2.2, hinc.symm.trans hbr.2.2.1⟩
    · exact ⟨j.succAbove 1, j.succAbove 0, (comp_fin3_other_two j).2.1,
        (comp_fin3_other_two j).1, (comp_fin3_other_two j).2.2.symm, hinc.symm.trans hbr.2.2.2⟩
  obtain ⟨i, k, hij, hkj, hik, hSx_eq⟩ := hex_ik
  -- At `T.baseCone j`, `S.xRay = 0`, so `∑_m D L_S (S.yRay m) = 1`; pick the unique `m₀` with `1`.
  have hx0_j : D L_S S.xRay (L_S.vertex (T.baseCone j)) = 0 := by
    rw [hSx_eq]; exact T.D_yRay_baseCone_ne L_S j i hij
  have hsum_j := S.mass_sum L_S (L_S.vertex (T.baseCone j))
  rw [haS, hx0_j, mul_zero, add_zero] at hsum_j
  obtain ⟨m₀, hm₀1, hm₀0⟩ := exists_unique_one_of_sum_one
    (fun m => InP.vert L_S (T.baseCone j) (S.yRay m)) hsum_j
  -- Every `S.yRay m` (`m ≠ m₀`) vanishes at `T.baseCone j` and differs from `S.xRay = T.yRay i`,
  -- hence belongs to `{T.xRay, T.tRay, T.yRay k}`.
  have hm_mem : ∀ m : Fin 4, m ≠ m₀ →
      S.yRay m = T.xRay ∨ S.yRay m = T.tRay ∨ S.yRay m = T.yRay k := by
    intro m hmm₀
    obtain ⟨lm, hlm⟩ := exists_coneRay_of_D_eq_zero (hm₀0 m hmm₀)
    obtain ⟨km, hkm⟩ : ∃ km : Fin 4, T.basePerm j km = lm :=
      ⟨(T.basePerm j).symm lm, Equiv.apply_symm_apply _ _⟩
    rw [← hkm] at hlm
    have hbr := T.baseCone_ray j
    have hne_yi : S.yRay m ≠ T.yRay i := by rw [← hSx_eq]; exact S.yRay_ne_xRay m
    rcases fin4_cases_eq km with rfl | rfl | rfl | rfl
    · exact Or.inl (hlm.symm.trans hbr.1)
    · exact Or.inr (Or.inl (hlm.symm.trans hbr.2.1))
    · have hEq : S.yRay m = T.yRay (j.succAbove 0) := hlm.symm.trans hbr.2.2.1
      rcases fin3_exhaust j i with rfl | hi0 | hi1
      · exact (hij rfl).elim
      · exact (hne_yi (hEq.trans (congrArg T.yRay hi0.symm))).elim
      · have hk0' : k = j.succAbove 0 := by
          rcases fin3_exhaust j k with h | h | h
          · exact (hkj h).elim
          · exact h
          · exact (hik (hi1.trans h.symm)).elim
        exact Or.inr (Or.inr (hEq.trans (congrArg T.yRay hk0'.symm)))
    · have hEq : S.yRay m = T.yRay (j.succAbove 1) := hlm.symm.trans hbr.2.2.2
      rcases fin3_exhaust j i with rfl | hi0 | hi1
      · exact (hij rfl).elim
      · have hk1' : k = j.succAbove 1 := by
          rcases fin3_exhaust j k with h | h | h
          · exact (hkj h).elim
          · exact (hik (hi0.trans h.symm)).elim
          · exact h
        exact Or.inr (Or.inr (hEq.trans (congrArg T.yRay hk1'.symm)))
      · exact (hne_yi (hEq.trans (congrArg T.yRay hi1.symm))).elim
  -- By pigeonhole (`|{m ≠ m₀}| = 3 = |{T.xRay, T.tRay, T.yRay k}|`), some `m_k ≠ m₀` has `S.yRay m_k = T.yRay k`.
  have hex_mk : ∃ m_k : Fin 4, m_k ≠ m₀ ∧ S.yRay m_k = T.yRay k := by
    by_contra hno; push Not at hno
    let img : Finset F.RayIdx := (Finset.univ.erase m₀).image S.yRay
    have hsub : img ⊆ ({T.xRay, T.tRay} : Finset F.RayIdx) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
      have hmm₀ := (Finset.mem_erase.mp hm).1
      rcases hm_mem m hmm₀ with h | h | h
      · simp [h]
      · simp [h]
      · exact (hno m hmm₀ h).elim
    have hcard1 : img.card = 3 := by
      rw [Finset.card_image_of_injective _ S.yRay_injective,
        Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, Fintype.card_fin]
    have hcard2 : ({T.xRay, T.tRay} : Finset F.RayIdx).card ≤ 2 := Finset.card_le_two
    have := Finset.card_le_card hsub
    omega
  obtain ⟨m_k, hmk_ne, hmk_eq⟩ := hex_mk
  -- Evaluate `S.mass_sum` at `T.baseCone k`: `S.xRay = 0` and `S.yRay m_k = T.yRay k = T.a L_S ≥ 1`,
  -- forcing `D L_S (S.yRay m₀) (L_S.vertex (T.baseCone k)) = 0`!
  have hvk_m₀ : D L_S (S.yRay m₀) (L_S.vertex (T.baseCone k)) = 0 := by
    have hx0_k : D L_S S.xRay (L_S.vertex (T.baseCone k)) = 0 := by
      rw [hSx_eq]; exact T.D_yRay_baseCone_ne L_S k i hik
    have hsum_k := S.mass_sum L_S (L_S.vertex (T.baseCone k))
    rw [haS, hx0_k, mul_zero, add_zero] at hsum_k
    have hpair_le : D L_S (S.yRay m₀) (L_S.vertex (T.baseCone k)) +
        D L_S (S.yRay m_k) (L_S.vertex (T.baseCone k)) ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({m₀, m_k} : Finset (Fin 4)))
        (fun m _ _ => InP.vert L_S (T.baseCone k) (S.yRay m))
      rw [Finset.sum_pair hmk_ne.symm, hsum_k] at hle
      exact hle
    have hmk_val : D L_S (S.yRay m_k) (L_S.vertex (T.baseCone k)) = T.a L_S := by
      rw [hmk_eq, T.D_yRay_baseCone_self]
    have haT := T.a_pos L_S
    have hm₀_nn := InP.vert L_S (T.baseCone k) (S.yRay m₀)
    omega
  -- Since `T.baseCone k = F.adj (T.baseCone j) (T.yIdx j k)` (same vertex), `S.yRay m₀ = T.yRay j`!
  obtain ⟨_, hopp_jk, hv_jk⟩ := T.edge_to_other_base L_S hkj
  have hm₀_eq : S.yRay m₀ = T.yRay j := by
    rw [← hopp_jk]
    exact eq_oppRay_of_tight_adj (by omega : 0 < D L_S (S.yRay m₀) (L_S.vertex (T.baseCone j)))
      (by rw [hv_jk]; exact hvk_m₀)
  -- Finally evaluate `S.mass_sum` at `T.baseCone i`: ALL four `S.yRay m` vanish, yet
  -- `S.a L_S + S.b * D L_S S.xRay = 1 + S.b * T.a L_S ≥ 2`!
  have hall0_i : ∀ m : Fin 4, D L_S (S.yRay m) (L_S.vertex (T.baseCone i)) = 0 := by
    intro m
    by_cases hmm₀ : m = m₀
    · subst hmm₀; rw [hm₀_eq]; exact T.D_yRay_baseCone_ne L_S i j hij.symm
    · rcases hm_mem m hmm₀ with h | h | h
      · rw [h, T.D_xRay_baseCone]
      · rw [h, T.D_tRay_baseCone]
      · rw [h]; exact T.D_yRay_baseCone_ne L_S i k hik.symm
  have hsum_i := S.mass_sum L_S (L_S.vertex (T.baseCone i))
  rw [Finset.sum_eq_zero (fun m _ => hall0_i m), haS, hSx_eq, T.D_yRay_baseCone_self] at hsum_i
  have haT := T.a_pos L_S
  nlinarith

/-- **Section 4.1 Incidence Theorem (b):**
    If two marked triangular 2-faces at `σ` share an edge (missing `(1, 1)` on `{j1, j2}` for `L₁`
    and on `{j1, j3}` for `L₂`, where `L₁, L₂` may differ!), then their spanning 3-face `{j4 = 0}`
    is a marked tetrahedron `S : SimplexFacet F` with `S.xRay = F.coneRays σ j4`, `S.baseCone 0 = σ`,
    and `S.a L₁ = 1 ∧ S.a L₂ = 1`. -/
theorem shared_edge_marked_tris_span_tet (L₁ L₂ : SmoothPolytopeD F) (σ : F.ConeIdx)
    {j1 j2 j3 j4 : Fin 4}
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h14 : j1 ≠ j4)
    (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4)
    (hmiss12 : ¬ InP L₁ (L₁.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j2))
    (hmiss13 : ¬ InP L₂ (L₂.vertex σ + F.edgeStep σ j1 + F.edgeStep σ j3)) :
    ∃ S : SimplexFacet F,
      S.xRay = F.coneRays σ j4 ∧ S.baseCone 0 = σ ∧ S.a L₁ = 1 ∧ S.a L₂ = 1 := by
  have hm12' : ¬ InP L₁ (twoFacePt L₁ σ j1 j2 1 1) := by rwa [twoFacePt_one_one L₁ σ h12]
  have hm13' : ¬ InP L₂ (twoFacePt L₂ σ j1 j3 1 1) := by rwa [twoFacePt_one_one L₂ σ h13]
  obtain ⟨hlen1_L1, _, hopp12, hE2⟩ := twoface_missing_one_one_is_unit_triangle L₁ σ h12 hm12'
  obtain ⟨hlen1_L2, _, hopp13, hE3⟩ := twoface_missing_one_one_is_unit_triangle L₂ σ h13 hm13'
  set U := oppRay F σ j1
  set r1 := F.coneRays σ j1
  set r2 := F.coneRays σ j2
  set r3 := F.coneRays σ j3
  set r4 := F.coneRays σ j4
  have hE1 : E F U (F.edgeStep σ j1) = 1 := E_oppRay_edgeStep F σ j1
  set b : ℤ := -E F U (F.edgeStep σ j4)
  have hray_sum : ∑ i : Fin 4, F.ray (![U, r1, r2, r3] i) = b • F.ray r4 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine eq_of_intPairing_edgeStep_4d σ fun l => ?_
    have hadd : ∀ u v w : Fin 4 → ℤ, intPairing (u + v) w = intPairing u w + intPairing v w :=
      fun u v w => by simp [intPairing, add_mul, Finset.sum_add_distrib]
    have hsm : ∀ (n : ℤ) (u w : Fin 4 → ℤ), intPairing (n • u) w = n * intPairing u w :=
      fun n u w => by simp [intPairing, Finset.mul_sum, mul_assoc]
    rw [hadd, hadd, hadd, hsm]
    rcases fin4_exhaust_four h12.symm h13.symm h14.symm h23 h24 h34 l with hl | hl | hl | hl
    · rw [hl]
      change E F U (F.edgeStep σ j1) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j1) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j1) +
        intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j1) =
        b * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j1)
      rw [hE1, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h12.symm, h13.symm, h14.symm]
    · rw [hl]
      change E F U (F.edgeStep σ j2) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j2) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j2) +
        intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j2) =
        b * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j2)
      rw [hE2, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h12, h23.symm, h24.symm]
    · rw [hl]
      change E F U (F.edgeStep σ j3) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j3) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j3) +
        intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j3) =
        b * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j3)
      rw [hE3, F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h13, h23, h34.symm]
    · rw [hl]
      change E F U (F.edgeStep σ j4) + intPairing (F.ray (F.coneRays σ j1)) (F.edgeStep σ j4) +
        intPairing (F.ray (F.coneRays σ j2)) (F.edgeStep σ j4) +
        intPairing (F.ray (F.coneRays σ j3)) (F.edgeStep σ j4) =
        b * intPairing (F.ray (F.coneRays σ j4)) (F.edgeStep σ j4)
      rw [F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep,
        F.intPairing_coneRay_edgeStep, F.intPairing_coneRay_edgeStep]
      simp [h14, h24, h34, b]
  have hr12 : r1 ≠ r2 := fun e => h12 (F.coneRays_injective σ e)
  have hr13 : r1 ≠ r3 := fun e => h13 (F.coneRays_injective σ e)
  have hr14 : r1 ≠ r4 := fun e => h14 (F.coneRays_injective σ e)
  have hr23 : r2 ≠ r3 := fun e => h23 (F.coneRays_injective σ e)
  have hr24 : r2 ≠ r4 := fun e => h24 (F.coneRays_injective σ e)
  have hr34 : r3 ≠ r4 := fun e => h34 (F.coneRays_injective σ e)
  have hU_ne : ∀ l : Fin 4, F.coneRays σ l ≠ U := fun l => oppRay_ne_coneRays F σ j1 l
  let p0 : Fin 4 ≃ Fin 4 := equivOfFour j4 j1 j2 j3 h14.symm h24.symm h34.symm h12 h13 h23
  let p1 : Fin 4 ≃ Fin 4 := conePermOfFour (F.adj σ j1) U r4 r2 r3
    ⟨oppIdx F σ j1, rfl⟩ (F.adj_shares σ j1 j4 h14.symm)
    (F.adj_shares σ j1 j2 h12.symm) (F.adj_shares σ j1 j3 h13.symm)
    (hU_ne j4).symm (hU_ne j2).symm (hU_ne j3).symm hr24.symm hr34.symm hr23
  let p2 : Fin 4 ≃ Fin 4 := conePermOfFour (F.adj σ j2) U r1 r4 r3
    ⟨oppIdx F σ j2, hopp12.symm⟩ (F.adj_shares σ j2 j1 h12)
    (F.adj_shares σ j2 j4 h24.symm) (F.adj_shares σ j2 j3 h23.symm)
    (hU_ne j1).symm (hU_ne j4).symm (hU_ne j3).symm hr14 hr13 hr34.symm
  let p3 : Fin 4 ≃ Fin 4 := conePermOfFour (F.adj σ j3) U r1 r2 r4
    ⟨oppIdx F σ j3, hopp13.symm⟩ (F.adj_shares σ j3 j1 h13)
    (F.adj_shares σ j3 j2 h23) (F.adj_shares σ j3 j4 h34.symm)
    (hU_ne j1).symm (hU_ne j2).symm (hU_ne j4).symm hr12 hr14 hr24
  let S : SimplexFacet F :=
    { xRay := r4
      yRay := ![U, r1, r2, r3]
      b := b
      ray_sum := hray_sum
      baseCone := ![σ, F.adj σ j1, F.adj σ j2, F.adj σ j3]
      basePerm := ![p0, p1, p2, p3]
      baseCone_ray := fun j i => by
        have hp1 := conePermOfFour_apply (F.adj σ j1) U r4 r2 r3
          ⟨oppIdx F σ j1, rfl⟩ (F.adj_shares σ j1 j4 h14.symm)
          (F.adj_shares σ j1 j2 h12.symm) (F.adj_shares σ j1 j3 h13.symm)
          (hU_ne j4).symm (hU_ne j2).symm (hU_ne j3).symm hr24.symm hr34.symm hr23
        have hp2 := conePermOfFour_apply (F.adj σ j2) U r1 r4 r3
          ⟨oppIdx F σ j2, hopp12.symm⟩ (F.adj_shares σ j2 j1 h12)
          (F.adj_shares σ j2 j4 h24.symm) (F.adj_shares σ j2 j3 h23.symm)
          (hU_ne j1).symm (hU_ne j4).symm (hU_ne j3).symm hr14 hr13 hr34.symm
        have hp3 := conePermOfFour_apply (F.adj σ j3) U r1 r2 r4
          ⟨oppIdx F σ j3, hopp13.symm⟩ (F.adj_shares σ j3 j1 h13)
          (F.adj_shares σ j3 j2 h23) (F.adj_shares σ j3 j4 h34.symm)
          (hU_ne j1).symm (hU_ne j2).symm (hU_ne j4).symm hr12 hr14 hr24
        fin_cases j <;> fin_cases i <;> simp [p0, p1, p2, p3, hp1, hp2, hp3, r1, r2, r3, r4]
      yRay_not_mem := fun j l => by
        fin_cases j
        · exact hU_ne l
        · exact F.adj_not_mem σ j1 l
        · exact F.adj_not_mem σ j2 l
        · exact F.adj_not_mem σ j3 l }
  have ha_eval : ∀ M : SmoothPolytopeD F, S.a M = M.edgeLength σ j1 := fun M => by
    have hm := S.mass_sum M (M.vertex σ)
    rw [Fin.sum_univ_four] at hm
    change D M U (M.vertex σ) + D M r1 (M.vertex σ) + D M r2 (M.vertex σ) + D M r3 (M.vertex σ) =
      S.a M + b * D M r4 (M.vertex σ) at hm
    rw [D_oppRay_eq_edgeLength M σ j1, D_tight M σ j1, D_tight M σ j2, D_tight M σ j3,
      D_tight M σ j4] at hm
    omega
  exact ⟨S, rfl, rfl, by rw [ha_eval L₁, hlen1_L1], by rw [ha_eval L₂, hlen1_L2]⟩

/-- If `¬ Split P Q z` and `σ = T.baseCone 0` lies on no marked tetrahedron, then NO base vertex
    `T.baseCone j` of `T` lies on any marked tetrahedron (establishing `MarkedTri4D.outside_tet`). -/
lemma tri_outside_tet_of_base0 {P Q : SmoothPolytopeD F} {z : Fin 4 → ℤ}
    (hz : InP (P.add Q) z) (hnoSplit : ¬ Split P Q z)
    (T : TriFace4D F)
    (hnot_tet0 : ∀ (S : SimplexFacet F), (S.a P = 1 ∨ S.a Q = 1) →
      ∀ l : Fin 4, F.coneRays (T.baseCone 0) l ≠ S.xRay) :
    ∀ (S : SimplexFacet F), (S.a P = 1 ∨ S.a Q = 1) →
      ∀ (j : Fin 3) (l : Fin 4), F.coneRays (T.baseCone j) l ≠ S.xRay := by
  intro S hSmark j l hinc
  have hbS : 1 ≤ S.b := (marked_tet_slope_pos hz S hSmark).resolve_left hnoSplit
  have hcont : S.xRay = T.xRay ∨ S.xRay = T.tRay := by
    rcases hSmark with hP | hQ
    · exact marked_tet_contains_incident_tri S P hP hbS T hinc
    · exact marked_tet_contains_incident_tri S Q hQ hbS T hinc
  rcases hcont with hx | ht
  · exact hnot_tet0 S hSmark (T.xIdx 0) ((T.coneRays_xIdx 0).trans hx.symm)
  · exact hnot_tet0 S hSmark (T.tIdx 0) ((T.coneRays_tIdx 0).trans ht.symm)

end Incidence

/-! ### 3. Local Vertex Classification (`cone_box_or_split_4d`) -/

section Assembly

variable {F : SmoothFanD 4}

/-- **Local Box-or-Split Dichotomy in Dimension Four:**
    For any smooth common-fan 4-polytopes `P, Q` on `F`, any interior target `z ∈ (P + Q) ∩ ℤ⁴`,
    and any maximal cone `σ : F.ConeIdx`, EITHER `z` splits globally (`Split P Q z`) OR `σ` admits
    a local unimodular 4D box placement (`HasBoxAt P Q z σ`). -/
theorem cone_box_or_split_4d (P Q : SmoothPolytopeD F) (z : Fin 4 → ℤ)
    (hz : InP (P.add Q) z) (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z) (σ : F.ConeIdx) :
    Split P Q z ∨ HasBoxAt P Q z σ := by
  by_cases hsp : Split P Q z
  · exact Or.inl hsp
  -- Step 1: Does `σ` lie on any marked tetrahedron?
  by_cases htet : ∃ (S : SimplexFacet F), (S.a P = 1 ∨ S.a Q = 1) ∧ ∃ l : Fin 4, F.coneRays σ l = S.xRay
  · obtain ⟨S, hSmark, hx_in⟩ := htet
    obtain ⟨S', k, hkσ, ha_eq⟩ : ∃ (S' : SimplexFacet F) (k : Fin 4),
        S'.baseCone k = σ ∧ ∀ M : SmoothPolytopeD F, S'.a M = S.a M := by
      rcases hSmark with hP | hQ
      · exact simplexFacet_rebind_baseCone S P hP σ hx_in
      · exact simplexFacet_rebind_baseCone S Q hQ σ hx_in
    have hS'mark : S'.a P = 1 ∨ S'.a Q = 1 := by rw [ha_eq P, ha_eq Q]; exact hSmark
    rcases marked_tetrahedron_box_or_split hz hpos
        (narrow_sum_two_bridge_tet hz) (narrow_simplex_mid_bridge P Q hz) S' hS'mark k with h | hbox
    · exact Or.inl h
    · rw [hkσ] at hbox; exact Or.inr (hasConeBox_iff_hasBoxAt.mp hbox)
  -- Step 2: Is `σ` incident to no marked triangle?
  by_cases hnomark : NoMarkedTriAt P Q σ
  · rcases unmarked_vertex_box_or_split hz σ hnomark (narrow_sum_two_bridge_unmarked hz) with h | hbox
    · exact Or.inl h
    · exact Or.inr (unmarkedBoxAt_iff_hasBoxAt.mp hbox)
  -- Step 3: `σ` lies on no marked tetrahedron, and some pair `j1 ≠ j2` misses its 2D unit square
  -- on `P` or `Q`. Build the marked triangular 2-face `T` on `(j3, j4; j1, j2)`.
  unfold NoMarkedTriAt at hnomark
  push Not at htet hnomark
  obtain ⟨j1, j2, h12, hmiss12⟩ := hnomark
  obtain ⟨j3, j4, h31, h41, h23, h24, h34⟩ := exists_other_two h12.symm
  have h13 : j1 ≠ j3 := h31.symm
  have h14 : j1 ≠ j4 := h41.symm
  have hbuild_pair : ∀ {a1 a2 a3 a4 : Fin 4},
      a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
      ¬ (InP P (P.vertex σ + F.edgeStep σ a1 + F.edgeStep σ a2) ∧
         InP Q (Q.vertex σ + F.edgeStep σ a1 + F.edgeStep σ a2)) →
      ∃ T : MarkedTri4D P Q,
        T.xRay = F.coneRays σ a3 ∧
        T.tRay = F.coneRays σ a4 ∧
        T.yRay 0 = oppRay F σ a1 ∧
        T.yRay 1 = F.coneRays σ a1 ∧
        T.yRay 2 = F.coneRays σ a2 ∧
        T.baseCone 0 = σ ∧
        T.baseCone 1 = F.adj σ a1 ∧
        T.baseCone 2 = F.adj σ a2 ∧
        T.xIdx 0 = a3 ∧
        T.tIdx 0 = a4 ∧
        (P.edgeLength σ a1 = 1 ∨ Q.edgeLength σ a1 = 1) ∧
        oppRay F σ a1 = oppRay F σ a2 := by
    intro a1 a2 a3 a4 ha12 ha13 ha14 ha23 ha24 ha34 hmissPQ
    have hmiss_or : ¬ InP P (P.vertex σ + F.edgeStep σ a1 + F.edgeStep σ a2) ∨
        ¬ InP Q (Q.vertex σ + F.edgeStep σ a1 + F.edgeStep σ a2) := not_and_or.mp hmissPQ
    rcases hmiss_or with hmissP | hmissQ
    · obtain ⟨T, hx, ht, hy0, hy1, hy2, hb0, hb1, hb2, hxi, hti, haP1, hlenP1, hopp⟩ :=
        build_triFace_of_missing_square P σ ha12 ha13 ha14 ha23 ha24 ha34 hmissP
      have hout := tri_outside_tet_of_base0 hz hsp T (by rwa [hb0])
      exact ⟨⟨T, Or.inl haP1, hout⟩, hx, ht, hy0, hy1, hy2, hb0, hb1, hb2, hxi, hti, Or.inl hlenP1, hopp⟩
    · obtain ⟨T, hx, ht, hy0, hy1, hy2, hb0, hb1, hb2, hxi, hti, haQ1, hlenQ1, hopp⟩ :=
        build_triFace_of_missing_square Q σ ha12 ha13 ha14 ha23 ha24 ha34 hmissQ
      have hout := tri_outside_tet_of_base0 hz hsp T (by rwa [hb0])
      exact ⟨⟨T, Or.inr haQ1, hout⟩, hx, ht, hy0, hy1, hy2, hb0, hb1, hb2, hxi, hti, Or.inr hlenQ1, hopp⟩
  obtain ⟨TU, hTUx, hTUt, hTUy0, hTUy1, hTUy2, hTUb0, hTUb1, hTUb2, hTUxi, hTUti, hTUlen, hTUopp⟩ :=
    hbuild_pair h12 h13 h14 h23 h24 h34 (fun h => hmiss12 h.1 h.2)
  -- Step 3a: Check whether the complementary pair `(j3, j4)` is also a marked triangle.
  by_cases hcomp : InP P (P.vertex σ + F.edgeStep σ j3 + F.edgeStep σ j4) ∧
      InP Q (Q.vertex σ + F.edgeStep σ j3 + F.edgeStep σ j4)
  · -- Single marked triangle outside marked tetrahedra, with `0` ordinary!
    let TC : TriConfig F := TU.toTriFace4D.toTriConfig
    have hNP : ¬ SumTwoNarrow P := fun hN => hsp (narrow_sum_two_split_4d P Q z hz hN)
    have hNQ : ¬ SumTwoNarrow Q := fun hN => hsp (narrow_sum_two_split_4d_right P Q z hz hN)
    have hord0 : TC.IsOrdinary P Q 0 := by
      constructor
      · change InP P (twoFacePt P (TU.baseCone 0) (TU.xIdx 0) (TU.tIdx 0) 1 1)
        rw [hTUb0, hTUxi, hTUti, twoFacePt_one_one P σ h34]; exact hcomp.1
      · change InP Q (twoFacePt Q (TU.baseCone 0) (TU.xIdx 0) (TU.tIdx 0) 1 1)
        rw [hTUb0, hTUxi, hTUti, twoFacePt_one_one Q σ h34]; exact hcomp.2
    have ⟨hb0, hc0, hbc1⟩ := (marked_tri_slopes_pos_or_split hz TU).resolve_left hsp
    by_cases hb1 : 1 ≤ TU.b
    · by_cases hc1 : 1 ≤ TU.c
      · -- Both slopes positive (`b ≥ 1, c ≥ 1`): Lemma `depth` + Section 10!
        have hH5 : 5 ≤ D (P.add Q) TC.xRay z + D (P.add Q) TC.tRay z :=
          (marked_tri_depth_ge_five hz TU).resolve_left hsp
        rcases TC.single_mark_positive_box_or_split P Q z hb1 hc1 hz hpos hH5 hNP hNQ hord0 with h | hbox
        · exact Or.inl h
        · change HasBoxAt P Q z (TU.baseCone 0) at hbox
          rw [hTUb0] at hbox; exact Or.inr hbox
      · -- `b ≥ 1, c = 0`: Section 11 on `TC.swap`!
        have hc_eq0 : TC.swap.b = 0 := by change TU.c = 0; omega
        have hord0_sw : TC.swap.IsOrdinary P Q 0 := (TC.isOrdinary_swap P Q 0).mpr hord0
        have ha1_sw : TC.swap.a P = 1 ∨ TC.swap.a Q = 1 := by
          rw [TC.a_swap P, TC.a_swap Q]; exact TU.marked
        rcases TC.swap.single_mark_zero_box_or_split P Q z hc_eq0 hb1 ha1_sw hz hpos hNP hNQ hord0_sw with h | hbox
        · exact Or.inl h
        · change HasBoxAt P Q z (TU.baseCone 0) at hbox
          rw [hTUb0] at hbox; exact Or.inr hbox
    · -- `b = 0, c ≥ 1`: Section 11 directly on `TC`!
      have hb_eq0 : TC.b = 0 := by change TU.b = 0; omega
      have hc1 : 1 ≤ TC.c := by change 1 ≤ TU.c; omega
      rcases TC.single_mark_zero_box_or_split P Q z hb_eq0 hc1 TU.marked hz hpos hNP hNQ hord0 with h | hbox
      · exact Or.inl h
      · change HasBoxAt P Q z (TU.baseCone 0) at hbox
        rw [hTUb0] at hbox; exact Or.inr hbox
  · -- Two complementary marked triangles meeting at `σ`: Section 8 (`complementary_marks_box_or_split`)!
    obtain ⟨TV, hTVx, hTVt, hTVy0, hTVy1, hTVy2, hTVb0, hTVb1, hTVb2, _, _, hTVlen, hTVopp⟩ :=
      hbuild_pair h34 h13.symm h23.symm h14.symm h24.symm h12 hcomp
    let π : Fin 4 ≃ Fin 4 := equivOfFour j3 j4 j1 j2 h34 h13.symm h23.symm h14.symm h24.symm h12
    have hrayU : F.ray (oppRay F σ j1) + F.ray (F.coneRays σ j1) + F.ray (F.coneRays σ j2)
        = TU.b • F.ray (F.coneRays σ j3) + TU.c • F.ray (F.coneRays σ j4) := by
      have hs := TU.ray_sum
      rw [Fin.sum_univ_three, hTUy0, hTUy1, hTUy2, hTUx, hTUt] at hs
      exact hs
    have hrayV : F.ray (oppRay F σ j3) + F.ray (F.coneRays σ j3) + F.ray (F.coneRays σ j4)
        = TV.b • F.ray (F.coneRays σ j1) + TV.c • F.ray (F.coneRays σ j2) := by
      have hs := TV.ray_sum
      rw [Fin.sum_univ_three, hTVy0, hTVy1, hTVy2, hTVx, hTVt] at hs
      exact hs
    let C : ComplementaryMarks4D P Q σ :=
      { π := π
        URay := oppRay F σ j1
        VRay := oppRay F σ j3
        b₁ := TU.b
        b₂ := TU.c
        d₁ := TV.b
        d₂ := TV.c
        ray_sum_U := hrayU
        ray_sum_V := hrayV
        opp_y₁ := rfl
        opp_y₂ := hTUopp.symm
        opp_x₁ := rfl
        opp_x₂ := hTVopp.symm
        marked_U := hTUlen
        marked_V := hTVlen
        outside_tet_U := fun S hS τ hτ l => by
          simp only [π, equivOfFour_two, equivOfFour_three, Finset.mem_insert,
            Finset.mem_singleton] at hτ
          rcases hτ with rfl | rfl | rfl
          · exact TU.outside_tet S hS 0 l |> fun h => by rwa [hTUb0] at h
          · exact TU.outside_tet S hS 1 l |> fun h => by rwa [hTUb1] at h
          · exact TU.outside_tet S hS 2 l |> fun h => by rwa [hTUb2] at h
        outside_tet_V := fun S hS τ hτ l => by
          simp only [π, equivOfFour_zero, equivOfFour_one, Finset.mem_insert,
            Finset.mem_singleton] at hτ
          rcases hτ with rfl | rfl | rfl
          · exact TV.outside_tet S hS 0 l |> fun h => by rwa [hTVb0] at h
          · exact TV.outside_tet S hS 1 l |> fun h => by rwa [hTVb1] at h
          · exact TV.outside_tet S hS 2 l |> fun h => by rwa [hTVb2] at h }
    rcases complementary_marks_box_or_split hz (narrow_sum_two_bridge_comp hz) C with h | hbox
    · exact Or.inl h
    · exact Or.inr (compBoxAt_iff_hasBoxAt.mp hbox)

end Assembly

/-! ### 4. Theorem 1.1 (`oda_4d_common_fan`) and Corollaries (Corollary 1.2) -/

/-- **Theorem 1.1 (dimension four):**
    Let `P, Q ⊂ ℝ⁴` be full-dimensional lattice 4-polytopes with the same smooth normal fan `F`.
    Then `(P + Q) ∩ ℤ⁴ = (P ∩ ℤ⁴) + (Q ∩ ℤ⁴)`. -/
theorem oda_4d_common_fan {F : SmoothFanD 4} (P Q : SmoothPolytopeD F)
    (z : Fin 4 → ℤ) (hz : toReal z ∈ (P.add Q).toSet) :
    ∃ p q : Fin 4 → ℤ, toReal p ∈ P.toSet ∧ toReal q ∈ Q.toSet ∧ p + q = z := by
  suffices hsp : Split P Q z by
    obtain ⟨p, q, hp, hq, hpq⟩ := hsp
    exact ⟨p, q, inP_iff.mp hp, inP_iff.mp hq, hpq⟩
  have hz' : InP (P.add Q) z := inP_iff.mpr hz
  by_cases h0 : ∃ r : F.RayIdx, D (P.add Q) r z = 0
  · obtain ⟨r, hr⟩ := h0
    exact depth_zero_split_4d P Q r z hz' hr
  · push Not at h0
    have hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z := fun r => by
      have := hz' r; have := h0 r; omega
    by_cases hdirect : Split P Q z
    · exact hdirect
    · have hall : ∀ σ : F.ConeIdx, HasBoxAt P Q z σ := fun σ =>
        (cone_box_or_split_4d P Q z hz' hpos σ).resolve_left hdirect
      choose T π hP hQ hcost using hall
      exact box_criterion_templates T π hP hQ hcost

/-- Literal Minkowski set-equality form of Theorem 1.1 inside `ℝ⁴`:
    `(P + Q) ∩ ℤ⁴ = (P ∩ ℤ⁴) + (Q ∩ ℤ⁴)`. -/
theorem oda_4d_common_fan_set_eq {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) :
    ((P.toSet + Q.toSet) ∩ Set.range (toReal : (Fin 4 → ℤ) → (Fin 4 → ℝ)))
      = (P.toSet ∩ Set.range (toReal : (Fin 4 → ℤ) → (Fin 4 → ℝ)))
        + (Q.toSet ∩ Set.range (toReal : (Fin 4 → ℤ) → (Fin 4 → ℝ))) := by
  ext x
  constructor
  · rintro ⟨⟨xP, hxP, xQ, hxQ, rfl⟩, ⟨z, hz_eq⟩⟩
    have hz_add : toReal z ∈ (P.add Q).toSet := by
      intro i
      rw [hz_eq, pairing_add_right]
      have h1 := hxP i; have h2 := hxQ i
      dsimp [SmoothPolytopeD.add]; push_cast; linarith
    obtain ⟨p, q, hp, hq, hpq⟩ := oda_4d_common_fan P Q z hz_add
    exact ⟨toReal p, ⟨hp, ⟨p, rfl⟩⟩, toReal q, ⟨hq, ⟨q, rfl⟩⟩,
      by dsimp only; rw [← toReal_add, hpq, hz_eq]⟩
  · rintro ⟨_, ⟨hp, ⟨p, rfl⟩⟩, _, ⟨hq, ⟨q, rfl⟩⟩, rfl⟩
    exact ⟨⟨toReal p, hp, toReal q, hq, rfl⟩, ⟨p + q, toReal_add p q⟩⟩

/-- Integer lattice-set form of Theorem 1.1 on `ℤ⁴`. -/
theorem oda_4d_common_fan_int_set_eq {F : SmoothFanD 4} (P Q : SmoothPolytopeD F) :
    {z : Fin 4 → ℤ | toReal z ∈ (P.add Q).toSet}
      = {z : Fin 4 → ℤ | ∃ p q : Fin 4 → ℤ, toReal p ∈ P.toSet ∧ toReal q ∈ Q.toSet ∧ p + q = z} := by
  ext z
  constructor
  · exact oda_4d_common_fan P Q z
  · rintro ⟨p, q, hp, hq, rfl⟩ i
    rw [toReal_add, pairing_add_right]
    have h1 := hp i; have h2 := hq i
    dsimp [SmoothPolytopeD.add]; push_cast; linarith

/-- Positive integer dilate `m • P` (`m ≥ 1`) of a smooth `d`-polytope on fan `F`. -/
def SmoothPolytopeD.smul {d : ℕ} {F : SmoothFanD d} (m : ℕ) (hm : 1 ≤ m)
    (P : SmoothPolytopeD F) : SmoothPolytopeD F where
  h i := (m : ℤ) * P.h i
  vertex σ := (m : ℤ) • P.vertex σ
  vertex_le σ i := by
    rw [intPairing_smul_right]
    exact mul_le_mul_of_nonneg_left (P.vertex_le σ i) (by omega)
  vertex_tight σ j := by
    rw [intPairing_smul_right, P.vertex_tight σ j]
  vertex_strict σ i hi := by
    rw [intPairing_smul_right]
    exact mul_lt_mul_of_pos_left (P.vertex_strict σ i hi) (by omega)

/-- Minkowski sum of a nonempty finite list of smooth 4-polytopes sharing fan `F`. -/
def sumPoly4D {F : SmoothFanD 4} : ∀ {n : ℕ}, (Fin (n + 1) → SmoothPolytopeD F) → SmoothPolytopeD F
  | 0, Ps => Ps 0
  | _ + 1, Ps => (Ps 0).add (sumPoly4D (fun i => Ps i.succ))

/-- **Finite-list addition for smooth 4-polytopes sharing a common normal fan `F`:**
    `(P_0 + ⋯ + P_n) ∩ ℤ⁴ = (P_0 ∩ ℤ⁴) + ⋯ + (P_n ∩ ℤ⁴)`. -/
theorem oda_4d_common_fan_list {F : SmoothFanD 4} :
    ∀ {n : ℕ} (Ps : Fin (n + 1) → SmoothPolytopeD F) (z : Fin 4 → ℤ),
      toReal z ∈ (sumPoly4D Ps).toSet →
      ∃ pts : Fin (n + 1) → (Fin 4 → ℤ),
        (∀ k, toReal (pts k) ∈ (Ps k).toSet) ∧ (∑ k : Fin (n + 1), pts k) = z
  | 0, Ps, z, hz => ⟨fun _ => z, fun k => by fin_cases k; exact hz, by simp⟩
  | _ + 1, Ps, z, hz => by
      obtain ⟨p0, z_rest, hp0, hz_rest, hsum0⟩ :=
        oda_4d_common_fan (Ps 0) (sumPoly4D (fun i => Ps i.succ)) z hz
      obtain ⟨pts_rest, hpts_mem, hpts_sum⟩ :=
        oda_4d_common_fan_list (fun i => Ps i.succ) z_rest hz_rest
      refine ⟨Fin.cons p0 pts_rest, ?_, ?_⟩
      · intro k; refine Fin.cases (by simpa using hp0) (fun i => by simpa using hpts_mem i) k
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hpts_sum, hsum0]

/-- **Corollary 1.2 (Smooth 4D IDP):**
    Every full-dimensional smooth lattice 4-polytope `P` has the integer decomposition property:
    for every `m ≥ 1` and every `z ∈ (m • P) ∩ ℤ⁴`, `z` is the sum of `m` lattice points of `P`. -/
theorem smooth_4d_idp {F : SmoothFanD 4} (P : SmoothPolytopeD F)
    (m : ℕ) (hm : 1 ≤ m) (z : Fin 4 → ℤ) (hz : toReal z ∈ (P.smul m hm).toSet) :
    ∃ ps : Fin m → Fin 4 → ℤ, (∀ i, toReal (ps i) ∈ P.toSet) ∧ ∑ i : Fin m, ps i = z := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsum_h : ∀ (k : ℕ) (i : F.RayIdx),
      (sumPoly4D (fun _ : Fin (k + 1) => P)).h i = ((k + 1 : ℕ) : ℤ) * P.h i := by
    intro k i
    induction k with
    | zero => simp [sumPoly4D]
    | succ k ih =>
      simp only [sumPoly4D, SmoothPolytopeD.add]
      rw [ih]; push_cast; ring
  have hz_sum : toReal z ∈ (sumPoly4D (fun _ : Fin (n + 1) => P)).toSet := by
    intro i
    have hi := hz i
    dsimp [SmoothPolytopeD.smul] at hi
    rwa [hsum_h n i]
  exact oda_4d_common_fan_list (fun _ : Fin (n + 1) => P) z hz_sum

/-- Pointwise Minkowski-sum identity `(P.add Q).toSet = P.toSet + Q.toSet` in `ℝᵈ`. -/
theorem SmoothPolytopeD.add_toSet_eq {d : ℕ} {F : SmoothFanD d}
    (P Q : SmoothPolytopeD F) :
    (P.add Q).toSet = P.toSet + Q.toSet := by
  apply Set.Subset.antisymm
  · rw [(P.add Q).toSet_eq_convexHull_vertices]
    refine convexHull_min ?_ (P.convex_toSet.add Q.convex_toSet)
    rintro _ ⟨σ, rfl⟩
    exact ⟨toReal (P.vertex σ), P.vertex_mem σ, toReal (Q.vertex σ), Q.vertex_mem σ,
      (toReal_add (P.vertex σ) (Q.vertex σ)).symm⟩
  · rintro _ ⟨xP, hxP, xQ, hxQ, rfl⟩ i
    rw [pairing_add_right]
    have h1 := hxP i; have h2 := hxQ i
    dsimp [SmoothPolytopeD.add]; push_cast; linarith

/-- Pointwise positive-dilate identity `(P.smul m hm).toSet = (m : ℝ) • P.toSet` in `ℝᵈ`. -/
theorem SmoothPolytopeD.smul_toSet_eq {d : ℕ} {F : SmoothFanD d}
    (P : SmoothPolytopeD F) (m : ℕ) (hm : 1 ≤ m) :
    (P.smul m hm).toSet = (m : ℝ) • P.toSet := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpair_smul : ∀ (c : ℝ) (u v : Fin d → ℝ), pairing u (c • v) = c * pairing u v := by
    intro c u v
    simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  ext x
  constructor
  · intro hx
    refine ⟨(m : ℝ)⁻¹ • x, ?_, ?_⟩
    · intro i
      have hi := hx i
      dsimp [SmoothPolytopeD.smul] at hi; push_cast at hi
      rw [hpair_smul]
      exact (inv_mul_le_iff₀ hmR).mpr hi
    · ext k; simp [hmR.ne']
  · rintro ⟨y, hy, rfl⟩ i
    have hi := hy i
    dsimp [SmoothPolytopeD.smul]; push_cast
    rw [hpair_smul]
    exact mul_le_mul_of_nonneg_left hi hmR.le

/-- Literal dilate form of Corollary 1.2 (Smooth 4D IDP):
    every lattice point of `(m : ℝ) • P.toSet` is a sum of `m` lattice points of `P.toSet`. -/
theorem smooth_4d_idp_dilate {F : SmoothFanD 4} (P : SmoothPolytopeD F)
    (m : ℕ) (hm : 1 ≤ m) (z : Fin 4 → ℤ) (hz : toReal z ∈ (m : ℝ) • P.toSet) :
    ∃ ps : Fin m → Fin 4 → ℤ, (∀ i, toReal (ps i) ∈ P.toSet) ∧ ∑ i : Fin m, ps i = z :=
  smooth_4d_idp P m hm z ((P.smul_toSet_eq m hm).symm ▸ hz)

end Oda4D
