import SymmetricFour.Counts
import SymmetricFour.Pack
import SymmetricFour.Hall
import SymmetricFour.GLY

/-!
The main theorem is `SymmetricFour.symmetric_four`. It is stated in ℤ[X].
We first prove a result for arbitrary multiplicities at four consecutive
weights when the numerator degrees are their complements.
-/
namespace SymmetricFour
open Polynomial Finset
open scoped Classical Polynomial

private lemma as_finsupp {S : Finset ℕ} {n : ℕ}
    (h : n ∈ AddSubmonoid.closure (↑S : Set ℕ)) : M4A.inSemigroup S n := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    refine ⟨Finsupp.single x 1, ?_, by simp⟩
    intro y hy
    have : y = x := by simpa using hy
    exact this.symm ▸ (show x ∈ S from hx)
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨f, hf, rfl⟩ := ihx
    obtain ⟨g, hg, rfl⟩ := ihy
    refine ⟨f + g, ?_, Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul ..)⟩
    intro z hz
    exact (mem_union.mp (Finsupp.support_add hz)).elim (hf z) (hg z)

/-- Any list with weights between s+1 and s+4 and complementary degrees
of sum C has coefficientwise positivity when C ≥ 2s+6 and the quotient
is a polynomial. This includes lists of length zero. -/
theorem complementary_four {r s C : ℕ} (A B : Fin r → ℕ)
    (bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 4)
    (comp : ∀ i, A i + B i = C) (large : 2*s + 6 ≤ C)
    (F : ℤ[X]) (hF : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i)) :
    ∀ k : ℕ, 0 ≤ F.coeff k := by
  have ha : ∀ i, 0 < A i := by intro i; have := bounds i; have := comp i; omega
  have hb : ∀ i, 0 < B i := by intro i; have := bounds i; omega
  have W : Window s C A B := ⟨bounds, comp, large, counts_of_eq A B ha hb F hF⟩
  have hall : ∀ I : Finset (Fin r), I.Nonempty →
      I.card ≤ (univ.filter fun i => M4A.inSemigroup (I.image B) (A i)).card := by
    intro I _
    let G := AddSubmonoid.closure (↑(I.image B) : Set ℕ)
    have gen : ∀ i ∈ I, B i ∈ G :=
      fun i hi => AddSubmonoid.subset_closure (mem_image_of_mem B hi)
    apply (W.hall I G gen).trans
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, as_finsupp (mem_filter.mp hj).2⟩
  have eqQ := congrArg (Polynomial.map (Int.castRingHom ℚ)) hF
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X] at eqQ
  rw [mul_comm] at eqQ
  intro k
  have hk := M4C.gly_positivity A B ha hb hall _ eqQ k
  rw [coeff_map] at hk
  change 0 ≤ (F.coeff k : ℚ) at hk
  exact_mod_cast hk

/-- The symmetric four-position family of Gatzweiler–Krattenthaler,
Conjecture 3. Exponents and padding may vanish. -/
theorem symmetric_four (s m a b : ℕ) (hm : 0 < m) (F : ℤ[X])
    (hF : product4 s a b * F = product4 (m+s) a b) :
    ∀ k : ℕ, 0 ≤ F.coeff k := by
  obtain ⟨r, A, B, bounds, comp, den, num⟩ := pack s m a b
  apply complementary_four A B bounds comp (by omega) F
  rw [den, num, hF]

#print axioms SymmetricFour.complementary_four
#print axioms SymmetricFour.symmetric_four
end SymmetricFour
