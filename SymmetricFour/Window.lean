import SymmetricFour.Coins

/-!
A complementary list need not have equal multiplicities at reflected weights.
The estimate below uses only the span of the weights and a lower bound on C.
-/
namespace SymmetricFour
open Finset
open scoped Classical

variable {r s C : ℕ} {A B : Fin r → ℕ}

def multiples (A : Fin r → ℕ) (d : ℕ) : Finset (Fin r) :=
  univ.filter fun i => d ∣ A i

structure Window (s C : ℕ) (A B : Fin r → ℕ) : Prop where
  bounds : ∀ i, s + 1 ≤ B i ∧ B i ≤ s + 4
  comp : ∀ i, A i + B i = C
  large : 2 * s + 6 ≤ C
  counts : ∀ d, 0 < d → (multiples B d).card ≤ (multiples A d).card

namespace Window
variable (W : Window s C A B)

include W

lemma posA (i : Fin r) : 0 < A i := by
  have := W.bounds i
  have := W.comp i
  have := W.large
  omega

lemma posB (i : Fin r) : 0 < B i := by
  have := W.bounds i
  omega

lemma target (i : Fin r) : ∃ h, B i ∣ A h := by
  have h : i ∈ multiples B (B i) := mem_filter.mpr ⟨mem_univ _, dvd_refl _⟩
  obtain ⟨k, hk⟩ := card_pos.mp ((card_pos.mpr ⟨i,h⟩).trans_le (W.counts _ (W.posB i)))
  exact ⟨k, (mem_filter.mp hk).2⟩

variable {G : AddSubmonoid ℕ} {i j h : Fin r}

omit W in
private lemma combination {x y t : ℕ} (hx : x ∈ G) (hy : y ∈ G)
    (ht : ∃ a b : ℕ, t = a*x + b*y) : t ∈ G := by
  obtain ⟨a,b,rfl⟩ := ht
  simpa only [smul_eq_mul] using G.add_mem (G.nsmul_mem hx a) (G.nsmul_mem hy b)

/-- A missing complement sends every divisibility target outside the monoid
of selected weights, and the target degree itself is represented. -/
lemma external_target (hi : B i ∈ G) (mi : A i ∉ G) (di : B i ∣ A h) :
    A h ∈ G ∧ B h ∉ G := by
  obtain ⟨k, hk⟩ := di
  cases k with
  | zero => have := W.posA h; simp at hk; omega
  | succ k =>
    rw [Nat.mul_succ, Nat.mul_comm (B i) k] at hk
    have hkG : k * B i ∈ G := by simpa only [smul_eq_mul] using G.nsmul_mem hi k
    refine ⟨hk.symm ▸ G.add_mem hkG hi, fun hh => mi ?_⟩
    have h1 := W.comp i
    have h2 := W.comp h
    rw [show A i = k * B i + B h by omega]
    exact G.add_mem hkG hh

/-- A collision of missing weights cannot involve coprime weights.
In particular their difference is at least two. -/
lemma separated (hi : B i ∈ G) (mi : A i ∉ G) (hj : B j ∈ G)
    (lt : B i < B j) (di : B i ∣ A h) (dj : B j ∣ A h) :
    2 ≤ Nat.gcd (B i) (B j) ∧ B i + 2 ≤ B j ∧ 4 ≤ B j := by
  let g := Nat.gcd (B i) (B j)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (W.posB i)
  have gn : g ≠ 1 := by
    intro he
    apply mi
    apply combination hi hj
    apply coins (W.posB i) (W.posB j) (W.posA h) di dj
    · exact (show g ∣ A i by rw [he]; exact one_dvd _)
    · have := W.comp h
      have := W.comp i
      omega
  have gl : g ≤ B i := Nat.le_of_dvd (W.posB i) (Nat.gcd_dvd_left _ _)
  have gd : g ≤ B j - B i := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  change 2 ≤ g ∧ _
  omega

/-- Every numerator degree divisible by the collision gcd is usable.
If its label k were internal, A i - B k would supply the missing A i. -/
lemma collision (hi : B i ∈ G) (mi : A i ∉ G) (hj : B j ∈ G)
    (lt : B i < B j) (di : B i ∣ A h) (dj : B j ∣ A h)
    (k : Fin r) (dk : Nat.gcd (B i) (B j) ∣ A k) :
    A k ∈ G ∧ B k ∉ G := by
  obtain ⟨_, gap, big⟩ := W.separated hi mi hj lt di dj
  have ci := W.comp i
  have ch := W.comp h
  have ck := W.comp k
  have bj := W.bounds j
  have bk := W.bounds k
  have bh := W.bounds h
  have cl := W.large
  constructor
  · exact combination hi hj (coins (W.posB i) (W.posB j) (W.posA h) di dj dk (by omega))
  · intro hk
    apply mi
    have dv : Nat.gcd (B i) (B j) ∣ A k - B i :=
      Nat.dvd_sub dk (Nat.gcd_dvd_left _ _)
    have ht := combination hi hj
      (coins (W.posB i) (W.posB j) (W.posA h) di dj dv (by omega))
    rw [show A i = (A k - B i) + B k by omega]
    exact G.add_mem ht hk

lemma apart (hi : B i ∈ G) (mi : A i ∉ G) (hj : B j ∈ G) (mj : A j ∉ G)
    (ne : B i ≠ B j) (di : B i ∣ A h) (dj : B j ∣ A h) :
    B i + 2 ≤ B j ∨ B j + 2 ≤ B i := by
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact Or.inl (W.separated hi mi hj lt di dj).2.1
  · exact Or.inr (W.separated hj mj hi lt dj di).2.1

omit W in
private lemma five_values {a b c d e : ℕ}
    (ba : s + 1 ≤ a ∧ a ≤ s + 4) (bb : s + 1 ≤ b ∧ b ≤ s + 4)
    (bc : s + 1 ≤ c ∧ c ≤ s + 4) (bd : s + 1 ≤ d ∧ d ≤ s + 4)
    (be : s + 1 ≤ e ∧ e ≤ s + 4)
    (ab : a < b) (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) : d = e := by
  omega

/-- With three distinct missing values only one external value is available.
All three would then share a target, contradicting separation. -/
lemma only_pair (hi : B i ∈ G) (mi : A i ∉ G) (hj : B j ∈ G) (mj : A j ∉ G)
    (lt : B i < B j) (di : B i ∣ A h) (dj : B j ∣ A h)
    {k : Fin r} (hk : B k ∈ G) (mk : A k ∉ G) : B k = B i ∨ B k = B j := by
  by_contra! hn
  obtain ⟨l, dl⟩ := W.target k
  have mh := (W.external_target hi mi di).2
  have ml := (W.external_target hk mk dl).2
  have he := five_values (W.bounds i) (W.bounds j) (W.bounds k) (W.bounds h) (W.bounds l)
    lt hn.1 hn.2 (ne_of_mem_of_not_mem hi mh).symm (ne_of_mem_of_not_mem hj mh).symm
    (ne_of_mem_of_not_mem hk mh).symm (ne_of_mem_of_not_mem hi ml).symm
    (ne_of_mem_of_not_mem hj ml).symm (ne_of_mem_of_not_mem hk ml).symm
  have ek : A l = A h := by have := W.comp l; have := W.comp h; omega
  rw [ek] at dl
  have := W.apart hi mi hj mj lt.ne di dj
  have := W.apart hk mk hi mi hn.1 dl di
  have := W.apart hk mk hj mj hn.2 dl dj
  have := W.bounds i
  have := W.bounds j
  have := W.bounds k
  omega

end Window
end SymmetricFour
