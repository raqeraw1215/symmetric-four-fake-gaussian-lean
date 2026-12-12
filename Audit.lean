import SymmetricFour

open Polynomial
open scoped Polynomial

#print SymmetricFour.product4
#check SymmetricFour.symmetric_four
#check SymmetricFour.complementary_four

-- Recheck the result against a fully expanded integer-polynomial statement.
theorem expanded_statement (s m a b : ℕ) (hm : 0 < m) (F : ℤ[X])
    (h : (1 - X ^ (s + 1)) ^ a * (1 - X ^ (s + 2)) ^ b *
         (1 - X ^ (s + 3)) ^ b * (1 - X ^ (s + 4)) ^ a * F =
         (1 - X ^ (m + s + 1)) ^ a * (1 - X ^ (m + s + 2)) ^ b *
         (1 - X ^ (m + s + 3)) ^ b * (1 - X ^ (m + s + 4)) ^ a) :
    ∀ k : ℕ, 0 ≤ F.coeff k :=
  SymmetricFour.symmetric_four s m a b hm F h

#print axioms SymmetricFour.pack
#print axioms SymmetricFour.counts_of_eq
#print axioms SymmetricFour.coins
#print axioms SymmetricFour.Window.collision
#print axioms SymmetricFour.Window.only_pair
#print axioms SymmetricFour.Window.hall
#print axioms M4C.gly_positivity
#print axioms SymmetricFour.complementary_four
#print axioms SymmetricFour.symmetric_four
#print axioms expanded_statement
