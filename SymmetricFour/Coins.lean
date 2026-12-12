import Mathlib

namespace SymmetricFour

/-- A two-generator Frobenius bound with an arbitrary positive common multiple.
The generalized Chinese remainder theorem picks the least nonnegative multiple
of `x` congruent to `t` modulo `y`. It lies at least `x` below `M`, so the
hypothesis puts it less than one step of size `y` above `t`. -/
theorem coins {x y M t : ℕ} (hx : 0 < x) (hy : 0 < y) (hM : 0 < M)
    (hxM : x ∣ M) (hyM : y ∣ M) (ht : Nat.gcd x y ∣ t) (hbig : M < t + x + y) :
    ∃ i j : ℕ, t = i * x + j * y := by
  have h : Nat.ModEq (Nat.gcd x y) 0 t := (Nat.modEq_zero_iff_dvd.mpr ht).symm
  let r := Nat.chineseRemainder' h
  have hr : r.val < M :=
    (Nat.chineseRemainder'_lt_lcm h hx.ne' hy.ne').trans_le
      (Nat.le_of_dvd hM (Nat.lcm_dvd hxM hyM))
  have hxR := Nat.modEq_zero_iff_dvd.mp r.property.1
  have hgap : x ≤ M - r.val :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hr) (Nat.dvd_sub hxM hxR)
  have hrt : r.val ≤ t := r.property.2.le_of_lt_add (by omega)
  obtain ⟨i, hi⟩ := hxR
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hrt).mp r.property.2
  exact ⟨i, j, by rw [mul_comm i, mul_comm j, ← hi, ← hj, Nat.add_sub_of_le hrt]⟩

#print axioms coins

end SymmetricFour
