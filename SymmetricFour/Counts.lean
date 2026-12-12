import Mathlib

/-!
At a primitive root of order d, the multiplicity in a product of
binomials is the number of exponents divisible by d, counted with repetition.
-/

namespace SymmetricFour
open Polynomial
open scoped Polynomial

private lemma binomial_ne {n : ℕ} (hn : 0 < n) : (1 - X ^ n : ℂ[X]) ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [zero_pow hn.ne'] at e

private lemma binomial_multiplicity {z : ℂ} {d n : ℕ}
    (hz : IsPrimitiveRoot z d) (hd : 0 < d) (hn : 0 < n) :
    rootMultiplicity z (1 - X ^ n) = if d ∣ n then 1 else 0 := by
  have hr : IsRoot (1 - X ^ n) z ↔ d ∣ n := by
    rw [IsRoot, eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero, eq_comm,
      hz.pow_eq_one_iff_dvd]
  split
  · next h =>
      refine le_antisymm (le_of_not_gt ?_) ((rootMultiplicity_pos (binomial_ne hn)).2 (hr.2 h))
      intro hgt
      have hder := ((one_lt_rootMultiplicity_iff_isRoot (binomial_ne hn)).mp hgt).2
      simp [IsRoot, derivative_X_pow, hz.ne_zero hd.ne', hn.ne'] at hder
  · next h => exact rootMultiplicity_eq_zero (mt hr.mp h)

private lemma product_multiplicity {z : ℂ} {d r : ℕ}
    (hz : IsPrimitiveRoot z d) (hd : 0 < d) (A : Fin r → ℕ)
    (ha : ∀ i, 0 < A i) (S : Finset (Fin r)) :
    rootMultiplicity z (∏ i ∈ S, (1 - X ^ A i)) =
      (S.filter (fun i => d ∣ A i)).card := by
  rw [Finset.card_filter]
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact rootMultiplicity_eq_zero (by simp [IsRoot])
  | @insert i S hi ih =>
    have hn : (∏ j ∈ S, (1 - X ^ A j) : ℂ[X]) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => binomial_ne (ha j)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      rootMultiplicity_mul (mul_ne_zero (binomial_ne (ha i)) hn),
      binomial_multiplicity hz hd (ha i), ih]

/-- Divisibility in the integer polynomial ring implies all divisibility counts. -/
theorem counts_of_eq {r : ℕ} (A B : Fin r → ℕ) (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (F : ℤ[X]) (hF : (∏ i, (1 - X ^ B i)) * F = ∏ i, (1 - X ^ A i))
    (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun i => d ∣ B i)).card ≤
      (Finset.univ.filter (fun i => d ∣ A i)).card := by
  have e := congrArg (Polynomial.map (Int.castRingHom ℂ)) hF
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X] at e
  have hn : (∏ i, (1 - X ^ A i) : ℂ[X]) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => binomial_ne (ha i)
  have hz := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [← product_multiplicity hz hd B hb, ← product_multiplicity hz hd A ha, ← e,
    rootMultiplicity_mul (e.symm ▸ hn)]
  exact Nat.le_add_right _ _

#print axioms counts_of_eq

end SymmetricFour
