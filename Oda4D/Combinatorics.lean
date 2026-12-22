/-
  Oda4D/Combinatorics.lean
  Pure combinatorial lemmas used in the 4D common-fan Oda proof:
  1. `disjoint_crossing_pairs` (Lemma `pairs`, Sec. 4.2):
     Two nontrivial equivalence relations on a finite set of size ≥ 4 admit disjoint
     crossing pairs unless both isolate the exact same singleton.
  2. `greedy_int_alloc` & `greedy_block_alloc` (Appendix A.5):
     Greedy integer allocation with entry caps and disjoint block caps.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace Oda4D

section CrossingPairs

/-- **Lemma `pairs` (Disjoint crossing pairs, Sec. 4.2):**
    Let `r₁, r₂` be two equivalence relations on a finite set `S` of cardinality `≥ 4`,
    each nontrivial on `S` (i.e., each has a crossing pair in `S`).
    Then either there exist four pairwise distinct elements `a, b, c, d ∈ S` with
    `¬ r₁ a b` and `¬ r₂ c d`, OR there exists a single element `u ∈ S` such that
    for both `r₁` and `r₂`, all elements of `S \ {u}` are equivalent to one another
    and none is equivalent to `u`. -/
theorem disjoint_crossing_pairs {α : Type*} [DecidableEq α]
    (S : Finset α) (hcard : 4 ≤ S.card)
    (r₁ r₂ : α → α → Prop)
    (heq₁ : Equivalence r₁) (heq₂ : Equivalence r₂)
    (hnt₁ : ∃ a ∈ S, ∃ b ∈ S, ¬ r₁ a b)
    (hnt₂ : ∃ c ∈ S, ∃ d ∈ S, ¬ r₂ c d) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ¬ r₁ a b ∧ ¬ r₂ c d) ∨
    (∃ u ∈ S,
      (∀ x ∈ S, x ≠ u → ¬ r₁ u x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ u → y ≠ u → r₁ x y) ∧
      (∀ x ∈ S, x ≠ u → ¬ r₂ u x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ u → y ≠ u → r₂ x y)) := by
  classical
  by_cases hdisj : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ¬ r₁ a b ∧ ¬ r₂ c d
  · exact Or.inl hdisj
  · right
    -- First obtain a pair `{a, b}` crossing `r₁` and `{a, c}` crossing `r₂` with `b ≠ c`.
    have hone : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ r₁ a b ∧ ¬ r₂ a c := by
      obtain ⟨a, ha, b, hb, hab₁⟩ := hnt₁
      obtain ⟨c, hc, d, hd, hcd₂⟩ := hnt₂
      have hab : a ≠ b := fun h => hab₁ (h ▸ heq₁.refl a)
      have hcd : c ≠ d := fun h => hcd₂ (h ▸ heq₂.refl c)
      -- Helper: if `{a, b}` and `{c, d}` have no overlap we contradict `hdisj`.
      by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd
          -- Both crossing pairs are `{a, b}`. Since `|S| ≥ 4`, pick `x ∈ S \ {a, b}`.
          have hsub : (S.erase a).erase b |>.Nonempty := by
            apply Finset.card_pos.mp
            have h1 : ((S.erase a).erase b).card ≥ S.card - 2 := by
              have := Finset.card_erase_le (s := S) (a := a)
              have hle1 : S.card - 1 ≤ (S.erase a).card := by
                rw [Finset.card_erase_of_mem ha]
              have hle2 : (S.erase a).card - 1 ≤ ((S.erase a).erase b).card := by
                by_cases hbm : b ∈ S.erase a
                · rw [Finset.card_erase_of_mem hbm]
                · rw [Finset.erase_eq_of_notMem hbm]; omega
              omega
            omega
          obtain ⟨x, hx⟩ := hsub
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
          by_cases hrx : r₂ a x
          · have hbx₂ : ¬ r₂ b x := fun h => hcd₂ (heq₂.trans hrx (heq₂.symm h))
            exact ⟨b, hb, a, ha, x, hxS, hab.symm, hxb.symm, hxa.symm,
              fun h => hab₁ (heq₁.symm h), hbx₂⟩
          · exact ⟨a, ha, b, hb, x, hxS, hab, hxa.symm, hxb.symm, hab₁, hrx⟩
        · exact ⟨a, ha, b, hb, d, hd, hab, hcd, hbd, hab₁, hcd₂⟩
      · by_cases had : a = d
        · subst had
          by_cases hbc : b = c
          · subst hbc
            have hsub : ((S.erase a).erase b).Nonempty := by
              apply Finset.card_pos.mp
              have hle1 : S.card - 1 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]
              have hle2 : (S.erase a).card - 1 ≤ ((S.erase a).erase b).card := by
                by_cases hbm : b ∈ S.erase a
                · rw [Finset.card_erase_of_mem hbm]
                · rw [Finset.erase_eq_of_notMem hbm]; omega
              omega
            obtain ⟨x, hx⟩ := hsub
            have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
            have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
            by_cases hrx : r₂ a x
            · have hbx₂ : ¬ r₂ b x := fun h => hcd₂ (heq₂.trans h (heq₂.symm hrx))
              exact ⟨b, hb, a, ha, x, hxS, hab.symm, hxb.symm, hxa.symm,
                fun h => hab₁ (heq₁.symm h), hbx₂⟩
            · exact ⟨a, ha, b, hb, x, hxS, hab, hxa.symm, hxb.symm, hab₁, hrx⟩
          · exact ⟨a, ha, b, hb, c, hc, hab, hcd.symm, hbc, hab₁, fun h => hcd₂ (heq₂.symm h)⟩
        · by_cases hbc : b = c
          · subst hbc
            exact ⟨b, hb, a, ha, d, hd, hab.symm, hcd, had,
              fun h => hab₁ (heq₁.symm h), hcd₂⟩
          · by_cases hbd : b = d
            · subst hbd
              exact ⟨b, hb, a, ha, c, hc, hab.symm, hcd.symm, hac,
                fun h => hab₁ (heq₁.symm h), fun h => hcd₂ (heq₂.symm h)⟩
            · exact False.elim (hdisj ⟨a, ha, b, hb, c, hc, d, hd,
                hab, hac, had, hbc, hbd, hcd, hab₁, hcd₂⟩)
    obtain ⟨u, hu, b, hb, c, hc, hub, huc, hbc, hub₁, huc₂⟩ := hone
    -- Since `|S| ≥ 4`, there is at least one spare `w ∈ S \ {u, b, c}`.
    have hspare_ex : ∃ w ∈ S, w ≠ u ∧ w ≠ b ∧ w ≠ c := by
      have hpos : 0 < (((S.erase u).erase b).erase c).card := by
        have h1 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
        have h2 : (S.erase u).card - 1 ≤ ((S.erase u).erase b).card := by
          by_cases h : b ∈ S.erase u
          · rw [Finset.card_erase_of_mem h]
          · rw [Finset.erase_eq_of_notMem h]; omega
        have h3 : ((S.erase u).erase b).card - 1 ≤ (((S.erase u).erase b).erase c).card := by
          by_cases h : c ∈ (S.erase u).erase b
          · rw [Finset.card_erase_of_mem h]
          · rw [Finset.erase_eq_of_notMem h]; omega
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
      have hw1 := (Finset.mem_erase.mp hw).2
      have hwb : w ≠ b := (Finset.mem_erase.mp hw1).1
      have hw2 := (Finset.mem_erase.mp hw1).2
      have hwu : w ≠ u := (Finset.mem_erase.mp hw2).1
      have hwS : w ∈ S := (Finset.mem_erase.mp hw2).2
      exact ⟨w, hwS, hwu, hwb, hwc⟩
    -- Every spare `x ∈ S \ {u, b, c}` satisfies `r₁ b x` and `r₂ c x`.
    have hsp₁ : ∀ x ∈ S, x ≠ u → x ≠ b → x ≠ c → r₁ b x := by
      intro x hx hxu hxb hxc
      by_contra hbx
      exact hdisj ⟨b, hb, x, hx, u, hu, c, hc, hxb.symm, hub.symm, hbc,
        hxu, hxc, huc, hbx, huc₂⟩
    have hsp₂ : ∀ x ∈ S, x ≠ u → x ≠ b → x ≠ c → r₂ c x := by
      intro x hx hxu hxb hxc
      by_contra hcx
      exact hdisj ⟨u, hu, b, hb, c, hc, x, hx, hub, huc, hxu.symm,
        hbc, hxb.symm, hxc.symm, hub₁, hcx⟩
    -- Now prove `r₁ b c` and `r₂ b c` using a spare `w`.
    obtain ⟨w, hw, hwu, hwb, hwc⟩ := hspare_ex
    have hbw₁ : r₁ b w := hsp₁ w hw hwu hwb hwc
    have hcw₂ : r₂ c w := hsp₂ w hw hwu hwb hwc
    have hbc₁ : r₁ b c := by
      by_contra h
      have huw₂ : ¬ r₂ u w := fun h2 => huc₂ (heq₂.trans h2 (heq₂.symm hcw₂))
      exact hdisj ⟨b, hb, c, hc, u, hu, w, hw, hbc, hub.symm, hwb.symm,
        huc.symm, hwc.symm, hwu.symm, h, huw₂⟩
    have hbc₂ : r₂ b c := by
      by_contra h
      have huw₁ : ¬ r₁ u w := fun h1 => hub₁ (heq₁.trans h1 (heq₁.symm hbw₁))
      exact hdisj ⟨u, hu, w, hw, b, hb, c, hc, hwu.symm, hub, huc,
        hwb, hwc, hbc, huw₁, h⟩
    -- Now every `x ∈ S \ {u}` has `r₁ b x` and `r₂ c x`!
    have hall₁ : ∀ x ∈ S, x ≠ u → r₁ b x := by
      intro x hx hxu
      by_cases hxb : x = b
      · exact hxb ▸ heq₁.refl b
      · by_cases hxc : x = c
        · exact hxc ▸ hbc₁
        · exact hsp₁ x hx hxu hxb hxc
    have hall₂ : ∀ x ∈ S, x ≠ u → r₂ c x := by
      intro x hx hxu
      by_cases hxc : x = c
      · exact hxc ▸ heq₂.refl c
      · by_cases hxb : x = b
        · exact hxb ▸ heq₂.symm hbc₂
        · exact hsp₂ x hx hxu hxb hxc
    refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
    · intro x hx hxu hux
      exact hub₁ (heq₁.trans hux (heq₁.symm (hall₁ x hx hxu)))
    · intro x hx y hy hxu hyu
      exact heq₁.trans (heq₁.symm (hall₁ x hx hxu)) (hall₁ y hy hyu)
    · intro x hx hxu hux
      exact huc₂ (heq₂.trans hux (heq₂.symm (hall₂ x hx hxu)))
    · intro x hx y hy hxu hyu
      exact heq₂.trans (heq₂.symm (hall₂ x hx hxu)) (hall₂ y hy hyu)

end CrossingPairs

section GreedyAlloc

/-- Greedy integer allocation: given nonnegative integer capacities `cap : ι → ℤ` on a finite
    set `s` and an integer target `B` with `0 ≤ B ≤ ∑ i ∈ s, cap i`, there exist integers
    `x i ∈ [0, cap i]` summing to `B`. -/
lemma greedy_int_alloc {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (cap : ι → ℤ) (hcap : ∀ i ∈ s, 0 ≤ cap i)
    (B : ℤ) (hB0 : 0 ≤ B) (hBle : B ≤ ∑ i ∈ s, cap i) :
    ∃ x : ι → ℤ, (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ cap i) ∧ ∑ i ∈ s, x i = B := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    simp only [Finset.sum_empty] at hBle ⊢
    refine ⟨fun _ => 0, by simp, by omega⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hBle
    have hca : 0 ≤ cap a := hcap a (Finset.mem_insert_self a s)
    let xa : ℤ := min B (cap a)
    have hxa0 : 0 ≤ xa := le_min hB0 hca
    have hxac : xa ≤ cap a := min_le_right _ _
    have hB'0 : 0 ≤ B - xa := sub_nonneg.mpr (min_le_left _ _)
    have hB'le : B - xa ≤ ∑ i ∈ s, cap i := by
      have hs0 : 0 ≤ ∑ i ∈ s, cap i :=
        Finset.sum_nonneg fun i hi => hcap i (Finset.mem_insert_of_mem hi)
      dsimp only [xa]; omega
    obtain ⟨x, hx, hsum⟩ := ih (fun i hi => hcap i (Finset.mem_insert_of_mem hi)) (B - xa) hB'0 hB'le
    refine ⟨fun i => if i = a then xa else x i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hxa0, hxac]
      · have hne : i ≠ a := fun h => ha (h ▸ his)
        simp [hne, hx i his]
    · rw [Finset.sum_insert ha]
      simp only [ite_true]
      have hrest : ∑ i ∈ s, (if i = a then xa else x i) = ∑ i ∈ s, x i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [hne]
      rw [hrest, hsum]; ring

/-- **Greedy block allocation (Appendix A.5):**
    Given a partition of a finite index type `ι` into blocks `B : κ → Finset ι`,
    integer entry caps `Z : ι → ℤ`, integer block caps `U : κ → ℤ`, and an integer total `T`,
    if there exists a real feasible solution `w : ι → ℝ` (`0 ≤ w i ≤ Z i`,
    `∑ i ∈ B k, w i ≤ U k`, `∑ i, w i = T`), then there exists an integer solution
    satisfying the exact same bounds. -/
theorem greedy_block_alloc {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (block : κ → Finset ι)
    (hdisj : Pairwise fun k₁ k₂ => Disjoint (block k₁) (block k₂))
    (hcover : ∀ i : ι, ∃ k : κ, i ∈ block k)
    (Z : ι → ℤ) (U : κ → ℤ) (T : ℤ)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwZ : ∀ i, w i ≤ Z i)
    (hwU : ∀ k, ∑ i ∈ block k, w i ≤ U k)
    (hwT : ∑ i : ι, w i = T) :
    ∃ x : ι → ℤ,
      (∀ i, 0 ≤ x i ∧ x i ≤ Z i) ∧
      (∀ k, ∑ i ∈ block k, x i ≤ U k) ∧
      (∑ i : ι, x i = T) := by
  have huniv : (Finset.univ : Finset ι) = Finset.univ.biUnion block := by
    ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]; exact hcover i
  have hZ0 : ∀ i, 0 ≤ Z i := fun i => by
    have : (0 : ℝ) ≤ Z i := (hw0 i).trans (hwZ i)
    exact_mod_cast this
  have hU0 : ∀ k, 0 ≤ U k := fun k => by
    have h0 : (0 : ℝ) ≤ ∑ i ∈ block k, w i := Finset.sum_nonneg fun i _ => hw0 i
    have : (0 : ℝ) ≤ U k := h0.trans (hwU k)
    exact_mod_cast this
  have hT0 : 0 ≤ T := by
    have h0 : (0 : ℝ) ≤ ∑ i : ι, w i := Finset.sum_nonneg fun i _ => hw0 i
    rw [hwT] at h0; exact_mod_cast h0
  let bcap : κ → ℤ := fun k => min (U k) (∑ i ∈ block k, Z i)
  have hbcap0 : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ bcap k := fun k _ =>
    le_min (hU0 k) (Finset.sum_nonneg fun i _ => hZ0 i)
  have hTle : T ≤ ∑ k : κ, bcap k := by
    have hreal : (T : ℝ) ≤ ∑ k : κ, (bcap k : ℝ) := by
      rw [← hwT, huniv, Finset.sum_biUnion (fun k₁ _ k₂ _ hne => hdisj hne)]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : ∑ i ∈ block k, w i ≤ (U k : ℝ) := hwU k
      have h2 : ∑ i ∈ block k, w i ≤ ∑ i ∈ block k, (Z i : ℝ) :=
        Finset.sum_le_sum fun i _ => hwZ i
      dsimp only [bcap]
      rw [Int.cast_min, Int.cast_sum]
      exact le_min h1 h2
    rw [← Int.cast_sum] at hreal
    exact_mod_cast hreal
  obtain ⟨t, ht, htsum⟩ := greedy_int_alloc Finset.univ bcap hbcap0 T hT0 hTle
  have hblock_alloc : ∀ k : κ, ∃ xk : ι → ℤ,
      (∀ i ∈ block k, 0 ≤ xk i ∧ xk i ≤ Z i) ∧ ∑ i ∈ block k, xk i = t k := fun k =>
    greedy_int_alloc (block k) Z (fun i _ => hZ0 i) (t k)
      (ht k (Finset.mem_univ k)).1
      ((ht k (Finset.mem_univ k)).2.trans (min_le_right _ _))
  choose xk hxk_bd hxk_sum using hblock_alloc
  let owner : ι → κ := fun i => Classical.choose (hcover i)
  have howner : ∀ i : ι, i ∈ block (owner i) := fun i => Classical.choose_spec (hcover i)
  have howner_eq : ∀ (k : κ) (i : ι), i ∈ block k → owner i = k := by
    intro k i hik
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (howner i) hik
  refine ⟨fun i => xk (owner i) i, ?_, ?_, ?_⟩
  · intro i; exact hxk_bd (owner i) i (howner i)
  · intro k
    have hcongr : ∑ i ∈ block k, xk (owner i) i = ∑ i ∈ block k, xk k i :=
      Finset.sum_congr rfl fun i hi => by rw [howner_eq k i hi]
    rw [hcongr, hxk_sum k]
    exact (ht k (Finset.mem_univ k)).2.trans (min_le_left _ _)
  · rw [huniv, Finset.sum_biUnion (fun k₁ _ k₂ _ hne => hdisj hne)]
    have hcongr : ∀ k : κ, ∑ i ∈ block k, xk (owner i) i = t k := fun k => by
      rw [Finset.sum_congr rfl fun i hi => by rw [howner_eq k i hi], hxk_sum k]
    simp only [hcongr, htsum]

end GreedyAlloc

end Oda4D
