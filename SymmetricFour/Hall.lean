import SymmetricFour.Window

namespace SymmetricFour
open Finset
open scoped Classical

variable {r s C : ℕ} {A B : Fin r → ℕ}

namespace Window
variable (W : Window s C A B)
include W

/-- If distinct missing values have disjoint targets, count their fibers
separately. The target sets themselves count occurrences, including repeats. -/
private lemma disjoint_count (D T : Finset (Fin r))
    (usable : ∀ i ∈ D, ∀ h, B i ∣ A h → h ∈ T)
    (noPair : ¬ ∃ i ∈ D, ∃ j ∈ D, B i < B j ∧ ∃ h, B i ∣ A h ∧ B j ∣ A h) :
    D.card ≤ T.card := by
  have dis : (↑(D.image B) : Set ℕ).PairwiseDisjoint (multiples A) := by
    intro x hx y hy hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    apply disjoint_left.mpr
    intro h h1 h2
    have d1 := (mem_filter.mp h1).2
    have d2 := (mem_filter.mp h2).2
    apply noPair
    rcases lt_or_gt_of_ne hn with l | l
    · exact ⟨i, hi, j, hj, l, h, d1, d2⟩
    · exact ⟨j, hj, i, hi, l, h, d2, d1⟩
  calc
    D.card = ∑ x ∈ D.image B, (D.filter (fun i => B i = x)).card :=
      card_eq_sum_card_image B D
    _ ≤ ∑ x ∈ D.image B, (multiples A x).card := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      refine (card_le_card ?_).trans (W.counts _ (W.posB i))
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, dvd_of_eq (mem_filter.mp hj).2.symm⟩
    _ = ((D.image B).biUnion (multiples A)).card := (card_biUnion dis).symm
    _ ≤ T.card := by
      apply card_le_card
      intro h hh
      obtain ⟨x, hx, hm⟩ := mem_biUnion.mp hh
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact usable i hi h (mem_filter.mp hm).2

/-- Missing labels are paid for by represented degrees at external labels.
The two branches need only individual divisibility counts or a single gcd count. -/
lemma missing_count (G : AddSubmonoid ℕ) (D T : Finset (Fin r))
    (miss : ∀ i ∈ D, B i ∈ G ∧ A i ∉ G)
    (use : ∀ h, A h ∈ G → B h ∉ G → h ∈ T) :
    D.card ≤ T.card := by
  by_cases pair : ∃ i ∈ D, ∃ j ∈ D, B i < B j ∧ ∃ h, B i ∣ A h ∧ B j ∣ A h
  · obtain ⟨i, hi, j, hj, lt, h, di, dj⟩ := pair
    obtain ⟨bi, mi⟩ := miss i hi
    obtain ⟨bj, mj⟩ := miss j hj
    let g := Nat.gcd (B i) (B j)
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (W.posB i)
    calc
      D.card ≤ (multiples B g).card := by
        apply card_le_card
        intro k hk
        obtain ⟨bk, mk⟩ := miss k hk
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases W.only_pair bi mi bj mj lt di dj bk mk with e | e
        · rw [e]; exact Nat.gcd_dvd_left _ _
        · rw [e]; exact Nat.gcd_dvd_right _ _
      _ ≤ (multiples A g).card := W.counts g gp
      _ ≤ T.card := by
        apply card_le_card
        intro k hk
        obtain ⟨ak, bk⟩ := W.collision bi mi bj lt di dj k (mem_filter.mp hk).2
        exact use k ak bk
  · refine W.disjoint_count D T ?_ pair
    intro i hi h d
    obtain ⟨bi, mi⟩ := miss i hi
    obtain ⟨ah, bh⟩ := W.external_target bi mi d
    exact use h ah bh

/-- The subset-semigroup inequality for a window of four consecutive positions. -/
theorem hall (I : Finset (Fin r)) (G : AddSubmonoid ℕ) (gen : ∀ i ∈ I, B i ∈ G) :
    I.card ≤ (univ.filter fun i => A i ∈ G).card := by
  let P := univ.filter fun i => A i ∈ G
  have hm : (I \ P).card ≤ (P \ I).card := by
    apply W.missing_count G
    · intro i hi
      obtain ⟨hiI, hiP⟩ := mem_sdiff.mp hi
      exact ⟨gen i hiI, fun ai => hiP (mem_filter.mpr ⟨mem_univ _, ai⟩)⟩
    · intro i ai bi
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ai⟩, fun h => bi (gen i h)⟩
  change I.card ≤ P.card
  have he := card_sdiff_add_card_inter P I
  rw [inter_comm P I] at he
  have := card_sdiff_add_card_inter I P
  omega

end Window
end SymmetricFour
