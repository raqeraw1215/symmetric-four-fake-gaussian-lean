import Mathlib

namespace SymmetricFour
open Polynomial
open scoped Polynomial

/-- Four consecutive exponents with symmetric multiplicities, over the integers. -/
noncomputable def product4 (s a b : ℕ) : ℤ[X] :=
  (1 - X ^ (s+1)) ^ a * (1 - X ^ (s+2)) ^ b *
    (1 - X ^ (s+3)) ^ b * (1 - X ^ (s+4)) ^ a

private def blocks (a b p q u v : ℕ) : Fin ((a+b)+(b+a)) → ℕ :=
  Fin.append (Fin.append (fun _ : Fin a => p) (fun _ : Fin b => q))
    (Fin.append (fun _ : Fin b => u) (fun _ : Fin a => v))

private lemma blocks_prod (a b p q u v : ℕ) :
    (∏ i, (1 - X ^ blocks a b p q u v i) : ℤ[X]) =
      (1 - X ^ p) ^ a * (1 - X ^ q) ^ b * (1 - X ^ u) ^ b * (1 - X ^ v) ^ a := by
  simp only [blocks, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- List the denominator weights in increasing order, and their shifted
reflections in decreasing order. Empty blocks are allowed. -/
theorem pack (s m a b : ℕ) :
    ∃ r : ℕ, ∃ A B : Fin r → ℕ,
      (∀ i, s + 1 ≤ B i ∧ B i ≤ s + 4) ∧
      (∀ i, A i + B i = m + 2*s + 5) ∧
      (∏ i, (1 - X ^ B i) : ℤ[X]) = product4 s a b ∧
      (∏ i, (1 - X ^ A i) : ℤ[X]) = product4 (m+s) a b := by
  refine ⟨(a+b)+(b+a), blocks a b (m+s+4) (m+s+3) (m+s+2) (m+s+1),
    blocks a b (s+1) (s+2) (s+3) (s+4), ?_, ?_, blocks_prod .., ?_⟩
  · simp only [Fin.forall_fin_add, blocks, Fin.append_left, Fin.append_right]
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, ⟨fun _ => by omega, fun _ => by omega⟩⟩
  · simp only [Fin.forall_fin_add, blocks, Fin.append_left, Fin.append_right]
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, ⟨fun _ => by omega, fun _ => by omega⟩⟩
  · rw [blocks_prod, product4]
    ac_rfl

#print axioms pack

end SymmetricFour
