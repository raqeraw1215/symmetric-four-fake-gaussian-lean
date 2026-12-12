/-
Adapted from @PrimordialAA's Open Math Agents proof of Gatzweiler–Krattenthaler
Conjecture 1, proofs/arxiv-2502.06032.lean, lines 4479–6528, Apache-2.0.
Modified for this project. Standalone import, top-level namespaces,
Lean and Mathlib v4.33.1, and axiom audit.
See third_party/open-math-agents for license, notices and provenance.
-/
import Mathlib

namespace M4A

open MvPolynomial Ideal
open scoped Classical

section SubspaceAvoidance

lemma exists_notMem_biUnion_submodule {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] {ι : Type*} (s : Finset ι) (W : ι → Submodule K V)
    (hW : ∀ i ∈ s, W i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ W i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih fun i hi => hW i (Finset.mem_insert_of_mem hi)
    by_cases hua : u ∉ W a
    · exact ⟨u, fun i hi => (Finset.mem_insert.mp hi).elim (fun h => h ▸ hua) (hu i)⟩
    push Not at hua
    have hne : ∃ w : V, w ∉ W a := by
      by_contra hall; push Not at hall
      exact hW a (Finset.mem_insert_self a s) (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨w, hw⟩ := hne
    have hbad : ∀ i ∈ s, ({ c : K | c • u + w ∈ W i }).Subsingleton := by
      intro i hi c₁ hc₁ c₂ hc₂
      have hsub : (c₁ - c₂) • u ∈ W i := by
        have := (W i).sub_mem hc₁ hc₂
        simpa [sub_smul] using this
      by_contra hne_c
      have hunit : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne_c
      have hu_mem : u ∈ W i := by
        have := (W i).smul_mem (c₁ - c₂)⁻¹ hsub
        simpa [hunit] using this
      exact hu i hi hu_mem
    have hfin : (⋃ i ∈ s, { c : K | c • u + w ∈ W i }).Finite :=
      s.finite_toSet.biUnion fun i hi => (hbad i hi).finite
    have hfin' : ({(0 : K)} ∪ ⋃ i ∈ s, { c : K | c • u + w ∈ W i }).Finite :=
      (Set.finite_singleton 0).union hfin
    obtain ⟨c, hc⟩ := hfin'.exists_notMem
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_or, not_exists] at hc
    refine ⟨c • u + w, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with hia | his
    · subst hia
      intro hmem
      have : w ∈ W i := by
        have := (W i).sub_mem hmem ((W i).smul_mem c hua)
        simpa using this
      exact hw this
    · exact hc.2 i his

end SubspaceAvoidance

section WeightedHomog

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def IsWHomogIdeal (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℚ)) : Prop :=
  ∀ p ∈ I, ∀ d : ℕ, weightedHomogeneousComponent w d p ∈ I

omit [Fintype σ] [DecidableEq σ] in
private lemma whomog_monomial_mul (w : σ → ℕ) (d : ℕ) (e : σ →₀ ℕ) (c : ℚ)
    (x : MvPolynomial σ ℚ) :
    weightedHomogeneousComponent w d (monomial e c * x) =
      if Finsupp.weight w e ≤ d then
        monomial e c * weightedHomogeneousComponent w (d - Finsupp.weight w e) x
      else 0 := by
  split_ifs with hle
  · ext m
    rw [coeff_weightedHomogeneousComponent, coeff_monomial_mul', coeff_monomial_mul']
    by_cases he_le : e ≤ m
    · rw [if_pos he_le, if_pos he_le, coeff_weightedHomogeneousComponent]
      have hwt : Finsupp.weight w m = Finsupp.weight w e + Finsupp.weight w (m - e) := by
        rw [← map_add, add_tsub_cancel_of_le he_le]
      split_ifs with h1 h2 h3
      · rfl
      · omega
      · omega
      · simp
    · rw [if_neg he_le, if_neg he_le]; simp
  · ext m
    rw [coeff_weightedHomogeneousComponent, coeff_zero]
    split_ifs with hwt
    · rw [coeff_monomial_mul']
      split_ifs with he_le
      · exfalso
        have : Finsupp.weight w e ≤ Finsupp.weight w m := by
          rw [← add_tsub_cancel_of_le he_le, map_add]; omega
        omega
      · rfl
    · rfl

omit [Fintype σ] [DecidableEq σ] in
lemma isWHomogIdeal_span {w : σ → ℕ} {S : Set (MvPolynomial σ ℚ)}
    (hS : ∀ f ∈ S, ∃ d : ℕ, IsWeightedHomogeneous w f d) :
    IsWHomogIdeal w (Ideal.span S) := by
  intro p hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro f hf d
    rcases hS f hf with ⟨df, hdf⟩
    by_cases h : d = df
    · subst h; rw [hdf.weightedHomogeneousComponent_same]; exact Ideal.subset_span hf
    · rw [hdf.weightedHomogeneousComponent_ne d h]; exact Ideal.zero_mem _
  · intro d; simp
  · intro x y _ _ hx hy d; rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
  · intro a x _ hx d
    rw [smul_eq_mul, a.as_sum, Finset.sum_mul, map_sum]
    refine Ideal.sum_mem _ fun e _ => ?_
    rw [whomog_monomial_mul]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx _)
    · exact Ideal.zero_mem _

omit [Fintype σ] in
lemma whomog_comp_mul (w : σ → ℕ) (n : ℕ) (f g : MvPolynomial σ ℚ) :
    weightedHomogeneousComponent w n (f * g) =
      ∑ i ∈ Finset.range (n + 1),
        weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (n - i) g := by
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_sum]
  simp only [coeff_mul]
  split_ifs with hwt
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hwsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = n := by
      rw [← map_add, hadd, hwt]
    rw [Finset.sum_eq_single (Finsupp.weight w x.1)]
    · rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
        if_pos rfl, if_pos (by omega)]
    · intro i _ hi
      rw [coeff_weightedHomogeneousComponent, if_neg (Ne.symm hi), zero_mul]
    · intro hnm; exfalso; apply hnm; rw [Finset.mem_range]; omega
  · symm
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun x hx => ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    have hadd : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply hwt; rw [← hadd, map_add, h1, h2]; omega
    · simp
    · simp
    · simp

omit [Fintype σ] in
lemma isWHomogIdeal_minimalPrime {w : σ → ℕ} {I q : Ideal (MvPolynomial σ ℚ)}
    (hI : IsWHomogIdeal w I) (hq : q ∈ I.minimalPrimes) : IsWHomogIdeal w q := by
  have hqP : q.IsPrime := hq.1.1
  have hIq : I ≤ q := hq.1.2
  let qstar : Ideal (MvPolynomial σ ℚ) := {
    carrier := { p | ∀ d : ℕ, weightedHomogeneousComponent w d p ∈ q }
    add_mem' := fun ha hb d => by rw [map_add]; exact q.add_mem (ha d) (hb d)
    zero_mem' := fun d => by simp
    smul_mem' := fun a x hx d => by
      change weightedHomogeneousComponent w d (a * x) ∈ q
      rw [a.as_sum, Finset.sum_mul, map_sum]
      refine Ideal.sum_mem _ fun e _ => ?_
      rw [whomog_monomial_mul]
      split_ifs
      · exact q.mul_mem_left _ (hx _)
      · exact q.zero_mem
  }
  have hqstar_le : qstar ≤ q := by
    intro p hp
    rw [← finsum_weightedHomogeneousComponent w p]
    rw [finsum_eq_sum_of_support_subset _ (s := p.support.image (Finsupp.weight w))]
    · exact Ideal.sum_mem _ fun d _ => hp d
    · intro d hd
      simp only [Function.mem_support, ne_eq] at hd
      by_contra hnm; apply hd
      ext e; rw [coeff_weightedHomogeneousComponent, coeff_zero]
      split_ifs with hwe
      · by_contra hne
        exact hnm (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hwe⟩)
      · rfl
  have hI_le : I ≤ qstar := fun p hp d => hIq (hI p hp d)
  have hqstar_prime : qstar.IsPrime := by
    refine ⟨fun htop => hqP.ne_top (eq_top_iff.mpr (htop ▸ hqstar_le)), ?_⟩
    intro f g hfg
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hf, hg⟩
    have hf' : ∃ d, weightedHomogeneousComponent w d f ∉ q := by
      by_contra hall; push Not at hall; exact hf hall
    have hg' : ∃ d, weightedHomogeneousComponent w d g ∉ q := by
      by_contra hall; push Not at hall; exact hg hall
    let df := Nat.find hf'; let dg := Nat.find hg'
    have hdf : weightedHomogeneousComponent w df f ∉ q := Nat.find_spec hf'
    have hdg : weightedHomogeneousComponent w dg g ∉ q := Nat.find_spec hg'
    have hdf_min : ∀ i < df, weightedHomogeneousComponent w i f ∈ q :=
      fun i hi => by_contra fun h => Nat.find_min hf' hi h
    have hdg_min : ∀ j < dg, weightedHomogeneousComponent w j g ∈ q :=
      fun j hj => by_contra fun h => Nat.find_min hg' hj h
    have hmem_sum : ∑ i ∈ Finset.range (df + dg + 1),
        weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (df + dg - i) g ∈ q := by
      rw [← whomog_comp_mul]; exact hfg (df + dg)
    have hother : ∑ i ∈ (Finset.range (df + dg + 1)).erase df,
        weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (df + dg - i) g ∈ q := by
      refine Ideal.sum_mem _ fun i hi => ?_
      have hne : i ≠ df := (Finset.mem_erase.mp hi).1
      have hlt_r : i < df + dg + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
      have hlt : i < df ∨ df + dg - i < dg := by omega
      rcases hlt with h1 | h2
      · exact q.mul_mem_right _ (hdf_min i h1)
      · exact q.mul_mem_left _ (hdg_min _ h2)
    have hprod_mem : weightedHomogeneousComponent w df f *
        weightedHomogeneousComponent w dg g ∈ q := by
      have hsplit := Finset.add_sum_erase (Finset.range (df + dg + 1))
        (fun i => weightedHomogeneousComponent w i f * weightedHomogeneousComponent w (df + dg - i) g)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right df dg)))
      rw [show df + dg - df = dg by omega] at hsplit
      have hsub := q.sub_mem hmem_sum hother
      rw [← hsplit, add_sub_cancel_right] at hsub
      exact hsub
    exact (hqP.mem_or_mem hprod_mem).elim hdf hdg
  have hEq : q = qstar := le_antisymm (hq.2 ⟨hqstar_prime, hI_le⟩ hqstar_le) hqstar_le
  intro p hp d
  have hp' : p ∈ qstar := hEq ▸ hp
  exact hp' d

end WeightedHomog

section HomogeneousParameters

def inSemigroup (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃ c : ℕ →₀ ℕ, (∀ x ∈ c.support, x ∈ S) ∧ c.sum (fun x k => k * x) = n

noncomputable def projI {r : ℕ} (I : Finset (Fin r)) :
    MvPolynomial (Fin r) ℚ →ₐ[ℚ] MvPolynomial {j : Fin r // j ∈ I} ℚ :=
  MvPolynomial.aeval fun j => if hj : j ∈ I then MvPolynomial.X ⟨j, hj⟩ else 0

lemma projI_isWeightedHomogeneous {r : ℕ} (b : Fin r → ℕ) (I : Finset (Fin r))
    {f : MvPolynomial (Fin r) ℚ} {d : ℕ} (hf : IsWeightedHomogeneous b f d) :
    IsWeightedHomogeneous (fun j : {j : Fin r // j ∈ I} => b j.1) (projI I f) d := by
  rw [f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
  have hwt : Finsupp.weight b e = d := hf (MvPolynomial.mem_support_iff.mp he)
  simp only [projI, aeval_monomial, algebraMap_eq]
  rw [Finsupp.prod]
  by_cases hsupp : ∀ j ∈ e.support, j ∈ I
  · have hprod : ∏ j ∈ e.support,
        (if hj : j ∈ I then (X ⟨j, hj⟩ : MvPolynomial {j // j ∈ I} ℚ) else 0) ^ e j =
        monomial (Finsupp.subtypeDomain (· ∈ I) e) 1 := by
      have h1 : ∏ j ∈ e.support,
          (if hj : j ∈ I then (X ⟨j, hj⟩ : MvPolynomial {j // j ∈ I} ℚ) else 0) ^ e j =
          ∏ j ∈ e.support.attach,
            (X ⟨j.1, hsupp j.1 j.2⟩ : MvPolynomial {j // j ∈ I} ℚ) ^ e j.1 := by
        rw [← Finset.prod_attach]
        exact Finset.prod_congr rfl fun j _ => by rw [dif_pos (hsupp j.1 j.2)]
      rw [h1, monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_bij (fun j _ => ⟨j.1, hsupp j.1 j.2⟩) ?_ ?_ ?_ ?_
      · intro j _; simp
      · intro j₁ _ j₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro k hk
        have hk' : k.1 ∈ e.support := by simpa [Finsupp.mem_support_iff] using hk
        exact ⟨⟨k.1, hk'⟩, Finset.mem_attach _ _, rfl⟩
      · intro j _; rfl
    rw [hprod, C_mul_monomial, mul_one]
    apply isWeightedHomogeneous_monomial
    rw [← hwt]
    simp only [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
    · intro k hk; simpa [Finsupp.mem_support_iff] using hk
    · intro k₁ _ k₂ _ h; exact Subtype.ext h
    · intro j hj
      exact ⟨⟨j, hsupp j hj⟩, by simpa [Finsupp.mem_support_iff] using hj, rfl⟩
    · intro k _; rfl
  · push Not at hsupp
    rcases hsupp with ⟨j, hj, hjI⟩
    have h0 : (if h : j ∈ I then (X ⟨j, h⟩ : MvPolynomial {j // j ∈ I} ℚ) else 0) ^ e j = 0 := by
      rw [dif_neg hjI, zero_pow (Finsupp.mem_support_iff.mp hj)]
    rw [Finset.prod_eq_zero hj h0, mul_zero]
    exact isWeightedHomogeneous_zero _ _ _

lemma exists_monomial_in_semigroup {r : ℕ} (b : Fin r → ℕ) (I : Finset (Fin r)) (d : ℕ)
    (hd : inSemigroup (I.image b) d) :
    ∃ e : Fin r →₀ ℕ, (∀ j ∈ e.support, j ∈ I) ∧ Finsupp.weight b e = d := by
  rcases hd with ⟨c, hcI, hcsum⟩
  have hex : ∀ x : ℕ, x ∈ c.support → ∃ j ∈ I, b j = x := fun x hx =>
    Finset.mem_image.mp (hcI x hx)
  choose jfun hjI hjb using hex
  let e : Fin r →₀ ℕ := ∑ x ∈ c.support.attach, Finsupp.single (jfun x.1 x.2) (c x.1)
  refine ⟨e, ?_, ?_⟩
  · intro j hj
    have hsub := Finsupp.support_finsetSum (s := c.support.attach)
      (f := fun x => Finsupp.single (jfun x.1 x.2) (c x.1))
    rcases Finset.mem_biUnion.mp (hsub hj) with ⟨x, _, hxj⟩
    have hEq : j = jfun x.1 x.2 := Finset.mem_singleton.mp (Finsupp.support_single_subset hxj)
    exact hEq ▸ hjI x.1 x.2
  · simp only [e, map_sum, Finsupp.weight_apply, smul_eq_mul]
    have hsum : ∀ x : { x // x ∈ c.support },
        (Finsupp.single (jfun x.1 x.2) (c x.1)).sum (fun i k => k * b i) =
          c x.1 * b (jfun x.1 x.2) := fun x => Finsupp.sum_single_index (zero_mul _)
    calc ∑ x ∈ c.support.attach,
          (Finsupp.single (jfun x.1 x.2) (c x.1)).sum (fun i k => k * b i)
        = ∑ x ∈ c.support.attach, c x.1 * b (jfun x.1 x.2) :=
          Finset.sum_congr rfl fun x _ => hsum x
      _ = ∑ x ∈ c.support.attach, c x.1 * x.1 :=
          Finset.sum_congr rfl fun x _ => by rw [hjb x.1 x.2]
      _ = ∑ x ∈ c.support, c x * x := Finset.sum_attach c.support fun x => c x * x
      _ = d := hcsum

lemma whomog_le_irrelevant {σ : Type*} (w : σ → ℕ)
    (hw : ∀ j, 0 < w j) {q : Ideal (MvPolynomial σ ℚ)} (hq : IsWHomogIdeal w q)
    (hne : q ≠ ⊤) : q ≤ Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ ℚ)) := by
  intro p hp
  have h0 : weightedHomogeneousComponent w 0 p = 0 := by
    have hmem : weightedHomogeneousComponent w 0 p ∈ q := hq p hp 0
    have hdeg0 : weightedHomogeneousComponent w 0 p = C (coeff 0 p) := by
      ext e
      rw [coeff_weightedHomogeneousComponent, coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · have hne0 : (0 : σ →₀ ℕ) ≠ e := fun h => he h.symm
        rcases Finsupp.support_nonempty_iff.mpr he with ⟨j, hj⟩
        have hpos : 0 < Finsupp.weight w e := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          have h1' : 0 < e j * w j :=
            Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (hw j)
          exact lt_of_lt_of_le h1' (Finset.single_le_sum (f := fun a => e a * w a)
            (fun _ _ => Nat.zero_le _) hj)
        rw [if_neg hpos.ne', if_neg hne0]
    rw [hdeg0] at hmem ⊢
    by_cases hc : coeff 0 p = 0
    · simp [hc]
    · exfalso
      apply hne
      rw [eq_top_iff_one]
      have := q.mul_mem_left (C (coeff 0 p)⁻¹) hmem
      rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at this
  have hc0 : coeff 0 p = 0 := by
    have := congrArg (coeff 0) h0
    simpa [coeff_weightedHomogeneousComponent] using this
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun e he => ?_
  have he0 : e ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp he (h ▸ hc0)
  rcases Finsupp.support_nonempty_iff.mpr he0 with ⟨j, hj⟩
  have hej : 0 < e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hfac : monomial e (coeff e p) =
      monomial (e - Finsupp.single j 1) (coeff e p) * X j := by
    rw [X, monomial_mul, mul_one]
    have heeq : e = (e - Finsupp.single j 1) + Finsupp.single j 1 := by
      ext k
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hkj : j = k
      · subst hkj; rw [if_pos rfl]; omega
      · rw [if_neg hkj]; omega
    exact congrArg (fun d => monomial d (coeff e p)) heeq
  rw [hfac]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

lemma irrelevant_isPrime {σ : Type*} [Fintype σ] [DecidableEq σ] :
    (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ ℚ))).IsPrime := by
  have hker : RingHom.ker (MvPolynomial.eval (0 : σ → ℚ)) =
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ ℚ)) := by
    apply le_antisymm
    · intro p hp
      have hc0 : coeff 0 p = 0 := by
        have h1 : eval (0 : σ → ℚ) p = 0 := hp
        rw [eval_zero] at h1
        rwa [← constantCoeff_eq]
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun e he => ?_
      have he0 : e ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp he (h ▸ hc0)
      rcases Finsupp.support_nonempty_iff.mpr he0 with ⟨j, hj⟩
      have hej : 0 < e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hfac : monomial e (coeff e p) =
          monomial (e - Finsupp.single j 1) (coeff e p) * X j := by
        rw [X, monomial_mul, mul_one]
        have heeq : e = (e - Finsupp.single j 1) + Finsupp.single j 1 := by
          ext k
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hkj : j = k
          · subst hkj; rw [if_pos rfl]; omega
          · rw [if_neg hkj]; omega
        exact congrArg (fun d => monomial d (coeff e p)) heeq
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change eval (0 : σ → ℚ) (X j) = 0
      simp
  rw [← hker]
  exact RingHom.ker_isPrime _

-- Inductive step for building homogeneous parameters
private lemma build_homog_param_step {r m : ℕ} (hm : m < r) (a b : Fin r → ℕ)
    (fprev : Fin m → MvPolynomial (Fin r) ℚ)
    (hfprev_h : ∀ i : Fin m, IsWeightedHomogeneous b (fprev i) (a ⟨i.1, by omega⟩))
    (hfprev_inv : ∀ (I : Finset (Fin r)), I.Nonempty →
      ∀ (q : Ideal (MvPolynomial {j // j ∈ I} ℚ)), q.IsPrime →
        IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q →
        Ideal.span (Set.range fun i => projI I (fprev i)) ≤ q →
        (∀ j : {j // j ∈ I}, MvPolynomial.X j ∉ q) →
        ∃ s : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)),
          s.last.asIdeal = q ∧
          ((Finset.univ : Finset (Fin m)).filter fun i =>
            inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card ≤ s.length) :
    ∃ fnew : Fin (m + 1) → MvPolynomial (Fin r) ℚ,
      (∀ i : Fin (m + 1), IsWeightedHomogeneous b (fnew i) (a ⟨i.1, by omega⟩)) ∧
      ∀ (I : Finset (Fin r)), I.Nonempty →
        ∀ (q : Ideal (MvPolynomial {j // j ∈ I} ℚ)), q.IsPrime →
          IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q →
          Ideal.span (Set.range fun i => projI I (fnew i)) ≤ q →
          (∀ j : {j // j ∈ I}, MvPolynomial.X j ∉ q) →
          ∃ s : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)),
            s.last.asIdeal = q ∧
            ((Finset.univ : Finset (Fin (m + 1))).filter fun i =>
              inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card ≤ s.length := by
  set am := a ⟨m, hm⟩
  let V := weightedHomogeneousSubmodule ℚ b am
  let Jof (I : Finset (Fin r)) : Ideal (MvPolynomial {j // j ∈ I} ℚ) :=
    Ideal.span (Set.range fun i : Fin m => projI I (fprev i))
  have hfin : ∀ I : Finset (Fin r), (Jof I).minimalPrimes.Finite :=
    fun I => Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Jof I)
  let goodI : Finset (Finset (Fin r)) :=
    Finset.univ.filter fun I => I.Nonempty ∧ inSemigroup (I.image b) am
  let badPair : Finset (Σ I : Finset (Fin r), Ideal (MvPolynomial {j // j ∈ I} ℚ)) :=
    goodI.sigma fun I => (hfin I).toFinset.filter fun q =>
      ∀ j : {j // j ∈ I}, MvPolynomial.X j ∉ q
  let W : (Σ I : Finset (Fin r), Ideal (MvPolynomial {j // j ∈ I} ℚ)) → Submodule ℚ V :=
    fun p =>
      { carrier := { v : V | projI p.1 v.1 ∈ p.2 }
        add_mem' := fun {v₁ v₂} h1 h2 => by
          change projI p.1 (v₁.1 + v₂.1) ∈ p.2
          rw [map_add]; exact p.2.add_mem h1 h2
        zero_mem' := by change projI p.1 0 ∈ p.2; simp
        smul_mem' := fun c v hv => by
          change projI p.1 (c • v.1) ∈ p.2
          rw [map_smul, Algebra.smul_def]; exact p.2.mul_mem_left _ hv }
  have hWne : ∀ p ∈ badPair, W p ≠ ⊤ := by
    intro p hp htop
    rcases Finset.mem_sigma.mp hp with ⟨hpI, hpq⟩
    have hgood := (Finset.mem_filter.mp hpI).2
    have hqmin : p.2 ∈ (Jof p.1).minimalPrimes :=
      (hfin p.1).mem_toFinset.mp (Finset.mem_filter.mp hpq).1
    have hqX : ∀ j : {j // j ∈ p.1}, MvPolynomial.X j ∉ p.2 :=
      (Finset.mem_filter.mp hpq).2
    have hqP : p.2.IsPrime := hqmin.1.1
    obtain ⟨e, heI, hewt⟩ := exists_monomial_in_semigroup b p.1 am hgood.2
    let mon : V := ⟨monomial e 1,
      (mem_weightedHomogeneousSubmodule ℚ b am _).mpr (isWeightedHomogeneous_monomial b e 1 hewt)⟩
    have hmem : projI p.1 mon.1 ∈ p.2 := by
      have : mon ∈ W p := by rw [htop]; trivial
      exact this
    have hproj : projI p.1 (monomial e (1 : ℚ)) =
        ∏ j ∈ e.support.attach,
          (X ⟨j.1, heI j.1 j.2⟩ : MvPolynomial {j // j ∈ p.1} ℚ) ^ e j.1 := by
      simp only [projI, aeval_monomial, map_one, one_mul, Finsupp.prod]
      rw [← Finset.prod_attach]
      exact Finset.prod_congr rfl fun j _ => by rw [dif_pos (heI j.1 j.2)]
    rw [show mon.1 = monomial e 1 from rfl, hproj] at hmem
    have hnot : (∏ j ∈ e.support.attach,
        (X ⟨j.1, heI j.1 j.2⟩ : MvPolynomial {j // j ∈ p.1} ℚ) ^ e j.1) ∉ p.2 := by
      intro hprod
      rcases hqP.prod_mem_iff.mp hprod with ⟨j, _, hjmem⟩
      exact hqX ⟨j.1, heI j.1 j.2⟩ (hqP.mem_of_pow_mem _ hjmem)
    exact hnot hmem
  obtain ⟨fm, hfm_avoid⟩ := exists_notMem_biUnion_submodule badPair W hWne
  let fnew : Fin (m + 1) → MvPolynomial (Fin r) ℚ := fun i =>
    if hi : i.1 < m then fprev ⟨i.1, hi⟩ else fm.1
  refine ⟨fnew, ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < m
    · simp only [fnew, dif_pos hi]; exact hfprev_h ⟨i.1, hi⟩
    · have him : i.1 = m := by omega
      simp only [fnew, dif_neg hi]
      have h1 : IsWeightedHomogeneous b fm.1 am :=
        (mem_weightedHomogeneousSubmodule ℚ b am fm.1).mp fm.2
      have hidx : (⟨i.1, by omega⟩ : Fin r) = ⟨m, hm⟩ := Fin.ext him
      rw [hidx]; exact h1
  · intro I hI q hqP hqH hJq hqX
    have hJprev : Jof I ≤ q := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      apply hJq; apply Ideal.subset_span
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp [fnew, i.2]
    have hcount_eq :
        ((Finset.univ : Finset (Fin (m + 1))).filter fun i =>
          inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card =
        ((Finset.univ : Finset (Fin m)).filter fun i =>
          inSemigroup (I.image b) (a ⟨i.1, by omega⟩)).card +
          if inSemigroup (I.image b) am then 1 else 0 := by
      let P : Fin (m + 1) → Prop := fun i => inSemigroup (I.image b) (a ⟨i.1, by omega⟩)
      have heq : (Finset.univ : Finset (Fin (m + 1))).filter P =
          ((Finset.univ : Finset (Fin m)).filter fun i => P i.castSucc).map Fin.castSuccEmb ∪
            if P (Fin.last m) then {Fin.last m} else ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Fin.castSuccEmb_apply]
        split_ifs with hPm
        · simp only [Finset.mem_singleton]
          constructor
          · intro hPi
            by_cases him : i.1 < m
            · exact Or.inl ⟨⟨i.1, him⟩, hPi, Fin.ext rfl⟩
            · exact Or.inr (Fin.ext (by simp; omega))
          · rintro (⟨j, hj, rfl⟩ | rfl)
            · exact hj
            · exact hPm
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · intro hPi
            have him : i.1 < m := by
              by_contra hge
              have : i = Fin.last m := Fin.ext (by simp; omega)
              exact hPm (this ▸ hPi)
            exact ⟨⟨i.1, him⟩, hPi, Fin.ext rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
      have hPm_iff : P (Fin.last m) ↔ inSemigroup (I.image b) am := Iff.rfl
      rw [show (Finset.univ.filter fun i : Fin (m + 1) =>
            inSemigroup (I.image b) (a ⟨i.1, by omega⟩)) =
          Finset.univ.filter P from rfl, heq, Finset.card_union_of_disjoint, Finset.card_map]
      · simp only [hPm_iff]
        split_ifs <;> simp [P]
      · split_ifs
        · rw [Finset.disjoint_singleton_right]; simp
        · exact Finset.disjoint_empty_right _
    rw [hcount_eq]
    by_cases ham : inSemigroup (I.image b) am
    · rw [if_pos ham]
      obtain ⟨q0, hq0_min, hq0_le⟩ := Ideal.exists_minimalPrimes_le (J := q) hJprev
      have hJof_hom : IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) (Jof I) := by
        apply isWHomogIdeal_span
        rintro _ ⟨i, rfl⟩
        exact ⟨a ⟨i.1, by omega⟩, projI_isWeightedHomogeneous b I (hfprev_h i)⟩
      have hq0_hom : IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q0 :=
        isWHomogIdeal_minimalPrime hJof_hom hq0_min
      have hq0_X : ∀ j : {j // j ∈ I}, MvPolynomial.X j ∉ q0 :=
        fun j hj => hqX j (hq0_le hj)
      have hbp : (⟨I, q0⟩ : Σ I : Finset (Fin r), Ideal (MvPolynomial {j // j ∈ I} ℚ)) ∈
          badPair :=
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, ham⟩,
          Finset.mem_filter.mpr ⟨(hfin I).mem_toFinset.mpr hq0_min, hq0_X⟩⟩
      have hfm_not : projI I fm.1 ∉ q0 := hfm_avoid ⟨I, q0⟩ hbp
      have hfm_in : projI I fm.1 ∈ q := by
        apply hJq; apply Ideal.subset_span
        refine ⟨Fin.last m, ?_⟩
        simp [fnew]
      have hlt : q0 < q := lt_of_le_of_ne hq0_le fun heq => hfm_not (heq ▸ hfm_in)
      obtain ⟨s0, hs0_last, hs0_len⟩ :=
        hfprev_inv I hI q0 hq0_min.1.1 hq0_hom hq0_min.1.2 hq0_X
      let s1 : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)) :=
        s0.snoc ⟨q, hqP⟩ (by change s0.last.asIdeal < q; rw [hs0_last]; exact hlt)
      refine ⟨s1, by simp [s1], ?_⟩
      simp only [s1, RelSeries.snoc_length]
      omega
    · rw [if_neg ham, add_zero]
      exact hfprev_inv I hI q hqP hqH hJprev hqX

private lemma inclI_whomog_comm {r : ℕ} (b : Fin r → ℕ) (I : Finset (Fin r))
    (d : ℕ) (g : MvPolynomial {j // j ∈ I} ℚ) :
    (MvPolynomial.aeval (fun j : {j // j ∈ I} => (MvPolynomial.X j.1 : MvPolynomial (Fin r) ℚ)))
      (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) =
    weightedHomogeneousComponent b d
      ((MvPolynomial.aeval (fun j : {j // j ∈ I} => (MvPolynomial.X j.1 : MvPolynomial (Fin r) ℚ))) g) := by
  let incl : MvPolynomial {j // j ∈ I} ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
    MvPolynomial.aeval fun j => MvPolynomial.X j.1
  change incl (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) =
    weightedHomogeneousComponent b d (incl g)
  rw [g.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hinc_mon : incl (monomial e (coeff e g)) =
      monomial (Finsupp.mapDomain Subtype.val e) (coeff e g) := by
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, monomial_eq]
    congr 1
    rw [Finsupp.prod, map_prod, Finsupp.prod,
      Finsupp.mapDomain_support_of_injective Subtype.val_injective,
      Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, aeval_X, Finsupp.mapDomain_apply Subtype.val_injective]
  have hwt_eq : Finsupp.weight b (Finsupp.mapDomain Subtype.val e) =
      Finsupp.weight (fun j : {j // j ∈ I} => b j.1) e := by
    simp only [Finsupp.weight_apply, Finsupp.sum,
      Finsupp.mapDomain_support_of_injective Subtype.val_injective]
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.mapDomain_apply Subtype.val_injective]
  by_cases hwe : Finsupp.weight (fun j : {j // j ∈ I} => b j.1) e = d
  · rw [(isWeightedHomogeneous_monomial _ e (coeff e g) hwe).weightedHomogeneousComponent_same,
      hinc_mon,
      (isWeightedHomogeneous_monomial b _ (coeff e g) (hwt_eq.trans hwe)).weightedHomogeneousComponent_same]
  · rw [(isWeightedHomogeneous_monomial _ e (coeff e g) rfl).weightedHomogeneousComponent_ne d (Ne.symm hwe),
      map_zero, hinc_mon,
      (isWeightedHomogeneous_monomial b _ (coeff e g) hwt_eq).weightedHomogeneousComponent_ne d (Ne.symm hwe)]

private lemma incl_projI_sub_mem {r : ℕ} (p0 : Ideal (MvPolynomial (Fin r) ℚ))
    (I : Finset (Fin r)) (hI : ∀ j, j ∉ I → MvPolynomial.X j ∈ p0)
    (g : MvPolynomial (Fin r) ℚ) :
    (MvPolynomial.aeval (fun j : {j // j ∈ I} => (MvPolynomial.X j.1 : MvPolynomial (Fin r) ℚ)))
      (projI I g) - g ∈ p0 := by
  let incl : MvPolynomial {j // j ∈ I} ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
    MvPolynomial.aeval fun j => MvPolynomial.X j.1
  change incl (projI I g) - g ∈ p0
  refine MvPolynomial.induction_on (motive := fun g => incl (projI I g) - g ∈ p0) g ?_ ?_ ?_
  · intro c; simp [projI, incl]
  · intro g₁ g₂ h1 h2
    have : incl (projI I (g₁ + g₂)) - (g₁ + g₂) =
        (incl (projI I g₁) - g₁) + (incl (projI I g₂) - g₂) := by
      simp only [map_add]; ring
    rw [this]; exact p0.add_mem h1 h2
  · intro g₁ j h1
    have hX : incl (projI I (X j)) - X j ∈ p0 := by
      simp only [projI, incl, aeval_X]
      by_cases hj : j ∈ I
      · rw [dif_pos hj, aeval_X, sub_self]; exact p0.zero_mem
      · rw [dif_neg hj, map_zero, zero_sub]; exact p0.neg_mem (hI j hj)
    have : incl (projI I (g₁ * X j)) - g₁ * X j =
        incl (projI I g₁) * (incl (projI I (X j)) - X j) +
        (incl (projI I g₁) - g₁) * X j := by
      simp only [map_mul]; ring
    rw [this]
    exact p0.add_mem (p0.mul_mem_left _ hX) (p0.mul_mem_right _ h1)

private lemma build_homog_param {r : ℕ} (a b : Fin r → ℕ) :
    ∀ m (hm : m ≤ r), ∃ f : Fin m → MvPolynomial (Fin r) ℚ,
      (∀ i : Fin m, IsWeightedHomogeneous b (f i) (a ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)) ∧
      ∀ (I : Finset (Fin r)), I.Nonempty →
        ∀ (q : Ideal (MvPolynomial {j // j ∈ I} ℚ)), q.IsPrime →
          IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q →
          Ideal.span (Set.range fun i => projI I (f i)) ≤ q →
          (∀ j : {j // j ∈ I}, MvPolynomial.X j ∉ q) →
          ∃ s : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)),
            s.last.asIdeal = q ∧
            ((Finset.univ : Finset (Fin m)).filter fun i =>
              inSemigroup (I.image b) (a ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)).card ≤ s.length := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun I _ q hqP _ _ _ => ?_⟩
    exact ⟨RelSeries.singleton _ ⟨q, hqP⟩, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨fprev, hfprev_h, hfprev_inv⟩ := ih (by omega)
    exact build_homog_param_step (by omega) a b fprev hfprev_h hfprev_inv

private lemma ltSeries_length_le_card_mvPolynomial {σ : Type*} [Finite σ]
    (s : LTSeries (PrimeSpectrum (MvPolynomial σ ℚ))) :
    s.length ≤ Nat.card σ := by
  have hdim_ge : (s.length : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ) :=
    le_iSup (fun t : LTSeries (PrimeSpectrum (MvPolynomial σ ℚ)) => (t.length : WithBot ℕ∞)) s
  have hdim_eq : ringKrullDim (MvPolynomial σ ℚ) = (Nat.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  rw [hdim_eq] at hdim_ge
  exact Nat.cast_le.mp (WithBot.coe_le_coe.mp hdim_ge)

lemma exists_homog_param_system {r : ℕ} (a b : Fin r → ℕ)
    (hb : ∀ j, 0 < b j)
    (hhall : ∀ I : Finset (Fin r), I.Nonempty →
      I.card ≤ (Finset.univ.filter fun i : Fin r => inSemigroup (I.image b) (a i)).card) :
    ∃ f : Fin r → MvPolynomial (Fin r) ℚ,
      (∀ i, IsWeightedHomogeneous b (f i) (a i)) ∧
      ∀ p : Ideal (MvPolynomial (Fin r) ℚ), p.IsPrime →
        Ideal.span (Set.range f) ≤ p →
        ∀ j : Fin r, MvPolynomial.X j ∈ p := by
  obtain ⟨f, hf_hom, hf_inv⟩ := build_homog_param a b r le_rfl
  refine ⟨f, fun i => by simpa using hf_hom i, ?_⟩
  intro p hpP hfp
  obtain ⟨p0, hp0_min, hp0_le⟩ := Ideal.exists_minimalPrimes_le (J := p) hfp
  suffices hall : ∀ j : Fin r, MvPolynomial.X j ∈ p0 by exact fun j => hp0_le (hall j)
  have hp0P : p0.IsPrime := hp0_min.1.1
  have hspan_hom : IsWHomogIdeal b (Ideal.span (Set.range f)) :=
    isWHomogIdeal_span fun _ ⟨i, hi⟩ => ⟨a i, hi ▸ hf_hom i⟩
  have hp0_hom : IsWHomogIdeal b p0 := isWHomogIdeal_minimalPrime hspan_hom hp0_min
  obtain ⟨I, hImem⟩ : ∃ I : Finset (Fin r), ∀ j : Fin r, j ∈ I ↔ MvPolynomial.X j ∉ p0 :=
    ⟨Finset.univ.filter fun j => MvPolynomial.X j ∉ p0, fun j => by simp⟩
  by_contra hnot; push Not at hnot
  have hI : I.Nonempty := by
    rcases hnot with ⟨j, hj⟩
    exact ⟨j, (hImem j).mpr hj⟩
  let incl : MvPolynomial {j // j ∈ I} ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
    MvPolynomial.aeval fun j => MvPolynomial.X j.1
  let q : Ideal (MvPolynomial {j // j ∈ I} ℚ) := Ideal.comap incl.toRingHom p0
  have hqP : q.IsPrime := by have : p0.IsPrime := hp0P; exact Ideal.comap_isPrime incl.toRingHom p0
  have hJq : Ideal.span (Set.range fun i => projI I (f i)) ≤ q := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change incl (projI I (f i)) ∈ p0
    have hfi : f i ∈ p0 := hp0_min.1.2 (Ideal.subset_span ⟨i, rfl⟩)
    have hsub := incl_projI_sub_mem p0 I (fun j hj => by
      by_contra hnm; exact hj ((hImem j).mpr hnm)) (f i)
    have : incl (projI I (f i)) = (incl (projI I (f i)) - f i) + f i := by ring
    rw [this]; exact p0.add_mem hsub hfi
  have hqX : ∀ j : {j // j ∈ I}, MvPolynomial.X j ∉ q := fun j hj =>
    (hImem j.1).mp j.2 (by
      change incl (MvPolynomial.X j) ∈ p0 at hj
      simpa [incl] using hj)
  have hqH : IsWHomogIdeal (fun j : {j // j ∈ I} => b j.1) q := fun g hg d => by
    change incl (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) ∈ p0
    have hcomm := inclI_whomog_comm b I d g
    change incl (weightedHomogeneousComponent (fun j : {j // j ∈ I} => b j.1) d g) =
      weightedHomogeneousComponent b d (incl g) at hcomm
    rw [hcomm]
    exact hp0_hom (incl g) hg d
  obtain ⟨s0, hs0_last, hs0_len⟩ := hf_inv I hI q hqP hqH hJq hqX
  have hhallI := hhall I hI
  let mI : Ideal (MvPolynomial {j // j ∈ I} ℚ) :=
    Ideal.span (Set.range (MvPolynomial.X : {j // j ∈ I} → MvPolynomial {j // j ∈ I} ℚ))
  have hmIP : mI.IsPrime := irrelevant_isPrime
  have hq_le_mI : q ≤ mI :=
    whomog_le_irrelevant (fun j : {j // j ∈ I} => b j.1) (fun j => hb j.1) hqH hqP.ne_top
  rcases hI with ⟨j0, hj0⟩
  have hq_lt_mI : q < mI := lt_of_le_of_ne hq_le_mI fun heq =>
    hqX ⟨j0, hj0⟩ (heq.symm ▸ Ideal.subset_span ⟨⟨j0, hj0⟩, rfl⟩)
  let s1 : LTSeries (PrimeSpectrum (MvPolynomial {j // j ∈ I} ℚ)) :=
    s0.snoc ⟨mI, hmIP⟩ (by change s0.last.asIdeal < mI; rw [hs0_last]; exact hq_lt_mI)
  have hcard_eq :
      ((Finset.univ : Finset (Fin r)).filter fun i =>
        inSemigroup (I.image b) (a ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩)).card =
      (Finset.univ.filter fun i : Fin r => inSemigroup (I.image b) (a i)).card := by
    congr 1
  have hs0_len' : I.card ≤ s0.length := hhallI.trans (hcard_eq ▸ hs0_len)
  have hlen_le : s1.length ≤ I.card := by
    have h1 := ltSeries_length_le_card_mvPolynomial s1
    have h2 : Nat.card {j // j ∈ I} = I.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype I (fun _ => Iff.rfl)]
    exact h1.trans_eq h2
  have hs1_len : s1.length = s0.length + 1 := RelSeries.snoc_length s0 _ _
  omega

end HomogeneousParameters

end M4A

namespace M4B

open MvPolynomial Ideal RingTheory.Sequence IsLocalRing CategoryTheory
open scoped Classical Pointwise

-- Helper: transport Subsingleton (Ext N Y i) along an isomorphism Y ≃ₗ[R] Z
private lemma subsingleton_ext_of_linearEquiv {R : Type} [CommRing R]
    (N : ModuleCat R) {Y Z : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (e : Y ≃ₗ[R] Z) (i : ℕ)
    (h : Subsingleton (Abelian.Ext N (ModuleCat.of R Y) i)) :
    Subsingleton (Abelian.Ext N (ModuleCat.of R Z) i) := by
  refine ⟨fun a b => ?_⟩
  let iso := e.toModuleIso
  have h1 : a.comp (Abelian.Ext.mk₀ iso.inv) (add_zero i) =
      b.comp (Abelian.Ext.mk₀ iso.inv) (add_zero i) := Subsingleton.elim _ _
  have h2 := congrArg (fun x => x.comp (Abelian.Ext.mk₀ iso.hom) (add_zero i)) h1
  simp only [Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id] at h2
  exact h2

-- Substep 3.2: Matsumura Theorem 17.2
lemma length_le_ringKrullDim_quotient_of_isAssociatedPrime
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (rs : List R) :
    ∀ {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
      {p : Ideal R}, IsAssociatedPrime p M →
      (∀ r ∈ rs, r ∈ maximalIdeal R) →
      RingTheory.Sequence.IsRegular M rs →
      (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs with
  | nil =>
    intro M _ _ _ p hp _ _
    have hpP : p.IsPrime := hp.1
    have hntr : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.ne_top
    change (0 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (R ⧸ p))
    exact Order.krullDim_nonneg
  | cons x rs ih =>
    intro M _ _ _ p hp hmem hreg
    have hpP : p.IsPrime := hp.1
    have hx_mem : x ∈ maximalIdeal R := hmem x List.mem_cons_self
    have hrs_mem : ∀ r ∈ rs, r ∈ maximalIdeal R :=
      fun r hr => hmem r (List.mem_cons_of_mem x hr)
    rw [isRegular_cons_iff] at hreg
    rcases hreg with ⟨hx_reg, hrs_reg⟩
    have hp' := (isAssociatedPrime_iff (R := R) (M := M) (I := p)).mp hp
    rcases hp'.2 with ⟨y, hy_eq⟩
    have hy_ne : y ≠ 0 := by
      intro h0; subst h0
      apply hp.1.ne_top
      rw [hy_eq, eq_top_iff]
      intro a _; simp [Submodule.mem_colon]
    have hx_nmem : x ∉ p := by
      intro hxp
      rw [hy_eq] at hxp
      have hxy : x • y = 0 := by simpa [Submodule.mem_colon] using hxp
      exact hy_ne (hx_reg.right_eq_zero_of_smul hxy)
    let N : Submodule R M :=
      { carrier := { m : M | ∀ a ∈ p, a • m = 0 }
        add_mem' := fun {m₁ m₂} h1 h2 a ha => by rw [smul_add, h1 a ha, h2 a ha, add_zero]
        zero_mem' := fun a _ => smul_zero a
        smul_mem' := fun c m hm a ha => by rw [smul_comm, hm a ha, smul_zero] }
    have hyN : y ∈ N := fun a ha => by
      rw [hy_eq] at ha; simpa [Submodule.mem_colon] using ha
    have hN_ne : N ≠ ⊥ := fun hbot => hy_ne (by
      have : y ∈ (⊥ : Submodule R M) := hbot ▸ hyN
      simpa using this)
    have hN_fg : N.FG := IsNoetherian.noetherian N
    have hN_nontriv : Nontrivial (QuotSMulTop x N) := by
      apply Submodule.Quotient.nontrivial_iff.mpr
      intro htop
      apply hN_ne
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) N hN_fg
      · intro m hm
        have hm' : (⟨m, hm⟩ : N) ∈ x • (⊤ : Submodule R N) := by rw [htop]; trivial
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm' with ⟨⟨n, hn⟩, _, hEq⟩
        have hEq' : x • n = m := congrArg Subtype.val hEq
        rw [← hEq', Submodule.ideal_span_singleton_smul]
        exact Submodule.smul_mem_pointwise_smul n x N hn
      · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact hx_mem
    let f : QuotSMulTop x N →ₗ[R] QuotSMulTop x M :=
      Submodule.mapQ (x • (⊤ : Submodule R N)) (x • (⊤ : Submodule R M)) N.subtype (by
        intro z hz
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz with ⟨w, _, rfl⟩
        exact Submodule.smul_mem_pointwise_smul w.1 x ⊤ trivial)
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        have hmem : n.1 ∈ x • (⊤ : Submodule R M) := by
          have : f (Submodule.Quotient.mk n) = 0 := LinearMap.mem_ker.mp hz
          exact (Submodule.Quotient.mk_eq_zero _).mp this
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem with ⟨m, _, hm⟩
        have hmN : m ∈ N := fun a ha => by
          apply hx_reg.right_eq_zero_of_smul
          rw [smul_comm, hm]
          exact n.2 a ha
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨m, hmN⟩, trivial, Subtype.ext hm⟩
    obtain ⟨q, hq_ass⟩ := associatedPrimes.nonempty R (QuotSMulTop x N)
    have hq_assM : IsAssociatedPrime q (QuotSMulTop x M) := hq_ass.map_of_injective f hf_inj
    have hqP : q.IsPrime := hq_ass.1
    have hp_le_q : p ≤ q := by
      have hann := hq_ass.annihilator_le
      intro a ha
      apply hann
      rw [Submodule.mem_annihilator]
      intro z _
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        have : a • n = 0 := Subtype.ext (n.2 a ha)
        rw [this]; exact Submodule.zero_mem _
    have hx_mem_q : x ∈ q := by
      have hann := hq_ass.annihilator_le
      apply hann
      rw [Submodule.mem_annihilator]
      intro z _
      induction z using Submodule.Quotient.induction_on with
      | _ n =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul n x ⊤ trivial
    have hIH := ih hq_assM hrs_mem hrs_reg
    let xbar : R ⧸ p := Ideal.Quotient.mk p x
    have hxbar_ne : xbar ≠ 0 := fun h0 => hx_nmem ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hxbar_nzd : xbar ∈ nonZeroDivisors (R ⧸ p) := mem_nonZeroDivisors_of_ne_zero hxbar_ne
    have hdim1 : ringKrullDim ((R ⧸ p) ⧸ Ideal.span {xbar}) + 1 ≤ ringKrullDim (R ⧸ p) :=
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxbar_nzd
    let φ1 : R ⧸ p →+* R ⧸ q := Ideal.quotientMap q (RingHom.id R) (by simpa using hp_le_q)
    have hφ1_surj : Function.Surjective φ1 := Ideal.quotientMap_surjective Function.surjective_id
    have hker : Ideal.span {xbar} ≤ RingHom.ker φ1 := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem_q
    let φ2 : (R ⧸ p) ⧸ Ideal.span {xbar} →+* R ⧸ q :=
      Ideal.Quotient.lift _ φ1 (fun _ ha => hker ha)
    have hφ2_surj : Function.Surjective φ2 := fun z => by
      rcases hφ1_surj z with ⟨w, rfl⟩
      exact ⟨Ideal.Quotient.mk _ w, rfl⟩
    have hdim2 : ringKrullDim (R ⧸ q) ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span {xbar}) :=
      ringKrullDim_le_of_surjective φ2 hφ2_surj
    have hlen : ((x :: rs).length : WithBot ℕ∞) = (rs.length : WithBot ℕ∞) + 1 := by
      simp [Nat.cast_add]
    rw [hlen]
    exact (add_le_add (hIH.trans hdim2) le_rfl).trans hdim1

-- Substep 3.3 helper: f_k is regular on R ⧸ span {f_0, ..., f_{k-1}}
private lemma isSMulRegular_step_of_only_maximalPrime
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {r k : ℕ} (hk : k < r) (f : Fin r → R)
    (hf_mem : ∀ i, f i ∈ maximalIdeal R)
    (hf_rad : ∀ p : Ideal R, p.IsPrime → Ideal.span (Set.range f) ≤ p → p = maximalIdeal R)
    (Ik : Ideal R) (hIk_eq : Ik = Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x })
    (hys : ∃ ys : List R, ys.length = r - k ∧ (∀ y ∈ ys, y ∈ maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular (R ⧸ Ik) ys) :
    IsSMulRegular (R ⧸ Ik) (f ⟨k, hk⟩) := by
  rcases hys with ⟨ys, hys_len, hys_mem, hys_reg⟩
  by_contra hnot
  have hmem_compl : f ⟨k, hk⟩ ∈ { x : R | IsSMulRegular (R ⧸ Ik) x }ᶜ := hnot
  rw [← biUnion_associatedPrimes_eq_compl_regular R (R ⧸ Ik)] at hmem_compl
  rcases Set.mem_iUnion₂.mp hmem_compl with ⟨p, hp_ass, hfk_p⟩
  have hpP : p.IsPrime := hp_ass.1
  have hdim_ge : ((r - k : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
    rw [← hys_len]
    exact length_le_ringKrullDim_quotient_of_isAssociatedPrime ys hp_ass hys_mem hys_reg
  have hI_le_p : Ik ≤ p := by
    refine le_trans ?_ hp_ass.annihilator_le
    intro a ha
    rw [Submodule.mem_annihilator]
    intro z _
    induction z using Submodule.Quotient.induction_on with
    | _ b =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Ik.mul_mem_right b ha
  let S : Finset (R ⧸ p) :=
    (Finset.univ.filter fun i : Fin r => k < i.1).image (fun i => Ideal.Quotient.mk p (f i))
  have hS_card : S.card ≤ r - k - 1 := by
    calc S.card ≤ (Finset.univ.filter fun i : Fin r => k < i.1).card := Finset.card_image_le
      _ = r - k - 1 := by
        have heq : (Finset.univ.filter fun i : Fin r => k < i.1).card =
            (Finset.Ioo k r).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢; exact ⟨hi.2, i.2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro m hm; simp only [Finset.mem_Ioo] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [heq, Nat.card_Ioo]
  have hloc : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hS_max : (S : Set (R ⧸ p)) ⊆ maximalIdeal (R ⧸ p) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    change Ideal.Quotient.mk p (f i) ∈ maximalIdeal (R ⧸ p)
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    rcases Ideal.Quotient.mk_surjective v with ⟨u, rfl⟩
    have h1 : 1 - f i * u ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hv, sub_self]
    have hp_le_m : p ≤ maximalIdeal R := le_maximalIdeal hp_ass.1.ne_top
    have h1m : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).add_mem (hp_le_m h1) ((maximalIdeal R).mul_mem_right u (hf_mem i))
      simp at this
    exact (maximalIdeal.isMaximal R).ne_top (by
      rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a h1m)
  have hdim_quot : ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) ≤ 0 := by
    apply iSup_le
    intro l
    have hlen0 : l.length = 0 := by
      by_contra hne
      have hlt : l.head < l.last := l.strictMono (Fin.pos_of_ne_zero fun h =>
        hne (congrArg Fin.val h))
      let π : R →+* (R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p)) :=
        (Ideal.Quotient.mk (Ideal.span (S : Set (R ⧸ p)))).comp (Ideal.Quotient.mk p)
      have hπ_surj : Function.Surjective π :=
        Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      have hall_f : ∀ (Q : PrimeSpectrum ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p)))),
          Ideal.comap π Q.asIdeal = maximalIdeal R := by
        intro Q
        apply hf_rad _ (Ideal.comap_isPrime π Q.asIdeal)
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change π (f i) ∈ Q.asIdeal
        by_cases hik : i.1 < k
        · have hmem : f i ∈ Ik := by
            rw [hIk_eq]; exact Ideal.subset_span ⟨i, hik, rfl⟩
          have h0 : Ideal.Quotient.mk p (f i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le_p hmem)
          simp [π, h0]
        · by_cases heq : i.1 = k
          · have hfi : f i = f ⟨k, hk⟩ := congrArg f (Fin.ext heq)
            have h0 : Ideal.Quotient.mk p (f i) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (hfi ▸ hfk_p)
            simp [π, h0]
          · have hgt : k < i.1 := by omega
            have hmemS : Ideal.Quotient.mk p (f i) ∈ S :=
              Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
            have h0 : π (f i) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hmemS)
            simp [h0]
      have hEq_comap : Ideal.comap π l.head.asIdeal = Ideal.comap π l.last.asIdeal := by
        rw [hall_f l.head, hall_f l.last]
      have hEq : l.head.asIdeal = l.last.asIdeal := by
        ext z; rcases hπ_surj z with ⟨a, rfl⟩; exact SetLike.ext_iff.mp hEq_comap a
      exact hlt.ne (PrimeSpectrum.ext hEq)
    rw [hlen0]; simp
  have hkrull : ringKrullDim (R ⧸ p) ≤
      ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + (S.card : WithBot ℕ∞) :=
    ringKrullDim_le_ringKrullDim_quotient_add_card S
      (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
  have hdim_le : ringKrullDim (R ⧸ p) ≤ ((r - k - 1 : ℕ) : WithBot ℕ∞) := by
    calc ringKrullDim (R ⧸ p)
        ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span (S : Set (R ⧸ p))) + (S.card : WithBot ℕ∞) := hkrull
      _ ≤ 0 + ((r - k - 1 : ℕ) : WithBot ℕ∞) :=
          add_le_add hdim_quot (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hS_card))
      _ = ((r - k - 1 : ℕ) : WithBot ℕ∞) := zero_add _
  have hbad : r - k ≤ r - k - 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp (hdim_ge.trans hdim_le))
  omega

-- Substep 3.3 main: every prefix f_k is regular on R ⧸ span {f_0, ..., f_{k-1}}
lemma isRegular_prefix_of_only_maximalPrime
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {r : ℕ}
    (hdepth : ∃ xs : List R, xs.length = r ∧ (∀ x ∈ xs, x ∈ maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R xs)
    (f : Fin r → R)
    (hf_mem : ∀ i, f i ∈ maximalIdeal R)
    (hf_rad : ∀ p : Ideal R, p.IsPrime → Ideal.span (Set.range f) ≤ p → p = maximalIdeal R) :
    ∀ k (hk : k < r),
      IsSMulRegular (R ⧸ Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x }) (f ⟨k, hk⟩) := by
  let N := ModuleCat.of R (R ⧸ maximalIdeal R)
  have hN_supp : Module.support R N = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [Module.support_eq_zeroLocus, annihilator_quotient]
  have hsmul_lt_R : maximalIdeal R • (⊤ : Submodule R (ModuleCat.of R R)) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have h1 : (1 : R) ∈ maximalIdeal R • (⊤ : Submodule R R) := by rw [htop]; trivial
    rw [smul_eq_mul, Ideal.mul_top] at h1
    exact (maximalIdeal.isMaximal R).ne_top (by
      rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a h1)
  rcases hdepth with ⟨xs, hxs_len, hxs_mem, hxs_reg⟩
  have hext0 : ∀ i < r, Subsingleton (Abelian.Ext N (ModuleCat.of R R) i) := fun i hi =>
    ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R) N hN_supp.subset
      (ModuleCat.of R R) hsmul_lt_R xs hxs_mem hxs_reg i (hxs_len.symm ▸ hi)
  let Iof (k : ℕ) : Ideal R := Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ f i = x }
  have hind : ∀ k (hk : k ≤ r),
      (∀ i < r - k, Subsingleton (Abelian.Ext N (ModuleCat.of R (R ⧸ Iof k)) i)) ∧
      (∀ j (hj : j < k), IsSMulRegular (R ⧸ Iof j) (f ⟨j, lt_of_lt_of_le hj hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun i hi => ?_, fun j hj => by omega⟩
      have hbot : Iof 0 = ⊥ := by
        simp [Iof]
      let e : R ≃ₗ[R] R ⧸ Iof 0 :=
        ((Submodule.quotEquivOfEq (Iof 0) ⊥ hbot).trans (Submodule.quotEquivOfEqBot ⊥ rfl)).symm
      exact subsingleton_ext_of_linearEquiv N e i (hext0 i (by omega))
    | succ k ih =>
      obtain ⟨hext_k, hreg_prev⟩ := ih (by omega)
      have hk_lt : k < r := by omega
      have hI_le : Iof k ≤ maximalIdeal R := by
        rw [Ideal.span_le]
        rintro _ ⟨i, _, rfl⟩
        exact hf_mem i
      have hsmul_lt_Mk : maximalIdeal R • (⊤ : Submodule R (ModuleCat.of R (R ⧸ Iof k))) < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro htop
        have h1 : (Ideal.Quotient.mk (Iof k) 1 : R ⧸ Iof k) ∈
            maximalIdeal R • (⊤ : Submodule R (R ⧸ Iof k)) := by rw [htop]; trivial
        have hcomap : (1 : R) ∈ (maximalIdeal R • (⊤ : Submodule R (R ⧸ Iof k))).comap
            (Submodule.mkQ (Iof k)) := h1
        rw [Submodule.comap_smul_top_of_surjective (maximalIdeal R) _
          (Submodule.mkQ_surjective _), Submodule.ker_mkQ] at hcomap
        have hle : maximalIdeal R • (⊤ : Submodule R R) ⊔ Iof k ≤ maximalIdeal R :=
          sup_le (by rw [smul_eq_mul, Ideal.mul_top]) hI_le
        exact (maximalIdeal.isMaximal R).ne_top (by
          rw [eq_top_iff]; intro a _; simpa using (maximalIdeal R).mul_mem_left a (hle hcomap))
      have hys := ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) (r - k)
        (ModuleCat.of R (R ⧸ Iof k)) hsmul_lt_Mk N hN_supp hext_k
      have hfk_reg : IsSMulRegular (R ⧸ Iof k) (f ⟨k, hk_lt⟩) :=
        isSMulRegular_step_of_only_maximalPrime hk_lt f hf_mem hf_rad (Iof k) rfl hys
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have hzero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k i (by omega))
        have hzero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext_k (i + 1) (by omega))
        have hsub_q : Subsingleton (Abelian.Ext N
            (ModuleCat.of R (QuotSMulTop (f ⟨k, hk_lt⟩) (R ⧸ Iof k))) i) :=
          AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
            ((Abelian.Ext.covariant_sequence_exact₃' N
              (hfk_reg.smulShortComplex_shortExact (M := ModuleCat.of R (R ⧸ Iof k)))) i (i + 1) rfl)
            (hzero1.eq_zero_of_src _) (hzero2.eq_zero_of_tgt _)
        have hsup : Iof k ⊔ Ideal.span {f ⟨k, hk_lt⟩} = Iof (k + 1) := by
          simp only [Iof, ← Ideal.span_union]
          congr 1; ext x
          simp only [Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · exact ⟨i, by omega, rfl⟩
            · exact ⟨⟨k, hk_lt⟩, by simp, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            by_cases hik : i.1 < k
            · exact Or.inl ⟨i, hik, rfl⟩
            · exact Or.inr (congrArg f (Fin.ext (show i.1 = k by omega)))
        have hmap : (f ⟨k, hk_lt⟩ • (⊤ : Submodule R (R ⧸ Iof k))) =
            Submodule.map (Submodule.mkQ (Iof k)) (Iof (k + 1)) := by
          rw [← hsup, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
          ext x
          induction x using Submodule.Quotient.induction_on with
          | _ a =>
            simp only [Submodule.mem_map, Submodule.mkQ_apply, Ideal.mem_span_singleton]
            constructor
            · intro hx
              rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨z, _, hz⟩
              induction z using Submodule.Quotient.induction_on with
              | _ b =>
                refine ⟨f ⟨k, hk_lt⟩ * b, ⟨b, rfl⟩, ?_⟩
                change Ideal.Quotient.mk (Iof k) (f ⟨k, hk_lt⟩ * b) = Ideal.Quotient.mk (Iof k) a
                exact hz
            · rintro ⟨_, ⟨b, rfl⟩, hEq⟩
              rw [← hEq]
              exact Submodule.smul_mem_pointwise_smul (Submodule.Quotient.mk b) (f ⟨k, hk_lt⟩) ⊤ trivial
        let e1 : QuotSMulTop (f ⟨k, hk_lt⟩) (R ⧸ Iof k) ≃ₗ[R] R ⧸ Iof (k + 1) :=
          (Submodule.quotEquivOfEq _ _ hmap).trans
            (Submodule.quotientQuotientEquivQuotient (Iof k) (Iof (k + 1))
              (by rw [← hsup]; exact le_sup_left))
        exact subsingleton_ext_of_linearEquiv N e1 i hsub_q
      · by_cases hjk : j < k
        · exact hreg_prev j hjk
        · have heq : j = k := by omega
          subst heq
          exact hfk_reg
  exact (hind r le_rfl).2

end M4B

namespace M4C

open MvPolynomial Ideal RingTheory.Sequence IsLocalRing
open scoped Classical Pointwise Polynomial

/-! ### Piece 1: Regularity of X_0, ..., X_{r-1} in MvPolynomial (Fin r) ℚ and Localization -/

private lemma isWeaklyRegular_of_addEquiv {A B : Type*}
    [CommRing A] [CommRing B]
    (φ : A →+* B) (rs : List A) :
    ∀ {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
      (e : M ≃+ N), (∀ (a : A) (m : M), e (a • m) = φ a • e m) →
      RingTheory.Sequence.IsWeaklyRegular N (rs.map φ) →
      RingTheory.Sequence.IsWeaklyRegular M rs := by
  induction rs with
  | nil =>
    intro M N _ _ _ _ _ _ _
    simp
  | cons x rs ih =>
    intro M N _ _ _ _ e hsmul hreg
    simp only [List.map_cons, isWeaklyRegular_cons_iff] at hreg ⊢
    rcases hreg with ⟨hx_reg, hrs_reg⟩
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ h
      apply e.injective
      apply hx_reg
      change φ x • e m₁ = φ x • e m₂
      rw [← hsmul, ← hsmul]
      exact congrArg e h
    · have hmap_mem : ∀ m : M, m ∈ (x • (⊤ : Submodule A M)) →
          e m ∈ (φ x • (⊤ : Submodule B N)) := by
        intro m hm
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm with ⟨w, _, rfl⟩
        rw [hsmul]
        exact Submodule.smul_mem_pointwise_smul (e w) (φ x) ⊤ trivial
      have hinv_mem : ∀ n : N, n ∈ (φ x • (⊤ : Submodule B N)) →
          e.symm n ∈ (x • (⊤ : Submodule A M)) := by
        intro n hn
        rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hn with ⟨w, _, rfl⟩
        have h1 : e.symm (φ x • w) = x • e.symm w := by
          apply e.injective; rw [e.apply_symm_apply, hsmul, e.apply_symm_apply]
        rw [h1]
        exact Submodule.smul_mem_pointwise_smul (e.symm w) x ⊤ trivial
      let f : QuotSMulTop x M →+ QuotSMulTop (φ x) N :=
        QuotientAddGroup.lift (x • (⊤ : Submodule A M)).toAddSubgroup
          ((QuotientAddGroup.mk' (φ x • (⊤ : Submodule B N)).toAddSubgroup).comp e.toAddMonoidHom)
          (fun m hm => (QuotientAddGroup.eq_zero_iff _).mpr (hmap_mem m hm))
      let g : QuotSMulTop (φ x) N →+ QuotSMulTop x M :=
        QuotientAddGroup.lift (φ x • (⊤ : Submodule B N)).toAddSubgroup
          ((QuotientAddGroup.mk' (x • (⊤ : Submodule A M)).toAddSubgroup).comp e.symm.toAddMonoidHom)
          (fun n hn => (QuotientAddGroup.eq_zero_iff _).mpr (hinv_mem n hn))
      let e' : QuotSMulTop x M ≃+ QuotSMulTop (φ x) N :=
        { toFun := f
          invFun := g
          left_inv := fun z => by
            induction z using Submodule.Quotient.induction_on with
            | _ m =>
              change Submodule.Quotient.mk (e.symm (e m)) = Submodule.Quotient.mk m
              simp
          right_inv := fun z => by
            induction z using Submodule.Quotient.induction_on with
            | _ n =>
              change Submodule.Quotient.mk (e (e.symm n)) = Submodule.Quotient.mk n
              simp
          map_add' := f.map_add }
      apply ih e' _ hrs_reg
      intro a z
      induction z using Submodule.Quotient.induction_on with
      | _ m =>
        change (Submodule.Quotient.mk (e (a • m)) : QuotSMulTop (φ x) N) =
          φ a • (Submodule.Quotient.mk (e m) : QuotSMulTop (φ x) N)
        rw [hsmul]
        rfl

private lemma ker_evalZero_eq_span_X0 (r : ℕ) :
    RingHom.ker (MvPolynomial.aeval (R := ℚ)
      (Fin.cases (0 : MvPolynomial (Fin r) ℚ) MvPolynomial.X)).toRingHom =
    Ideal.span {MvPolynomial.X (0 : Fin (r + 1))} := by
  let ev : MvPolynomial (Fin (r + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
    MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin r) ℚ) MvPolynomial.X)
  apply le_antisymm
  · intro p hp
    have hsub : ∀ q : MvPolynomial (Fin (r + 1)) ℚ,
        q - MvPolynomial.rename Fin.succ (ev q) ∈ Ideal.span {MvPolynomial.X (0 : Fin (r + 1))} := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp only [ev, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, rename_C, sub_self]
        exact Submodule.zero_mem _
      | add p₁ p₂ h₁ h₂ =>
        have : p₁ + p₂ - rename Fin.succ (ev (p₁ + p₂)) =
            (p₁ - rename Fin.succ (ev p₁)) + (p₂ - rename Fin.succ (ev p₂)) := by
          simp only [map_add]; ring
        rw [this]; exact Ideal.add_mem _ h₁ h₂
      | mul_X p₁ i h₁ =>
        refine Fin.cases ?_ ?_ i
        · simp only [ev, map_mul, MvPolynomial.aeval_X, Fin.cases_zero, mul_zero, map_zero, sub_zero]
          exact Ideal.mul_mem_left _ p₁ (Ideal.subset_span (Set.mem_singleton _))
        · intro j
          have hev_j : rename Fin.succ (ev (p₁ * X j.succ)) =
              rename Fin.succ (ev p₁) * X j.succ := by
            simp [ev, map_mul, rename_X]
          have : p₁ * X j.succ - rename Fin.succ (ev (p₁ * X j.succ)) =
              (p₁ - rename Fin.succ (ev p₁)) * X j.succ := by
            rw [hev_j]; ring
          rw [this]; exact Ideal.mul_mem_right _ _ h₁
    have hp0 : ev p = 0 := hp
    simpa [hp0] using hsub p
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp

lemma isWeaklyRegular_mvPolynomial_X :
    ∀ r : ℕ, RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin r) ℚ)
      (List.ofFn (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)) := by
  intro r
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff]
    refine ⟨?_, ?_⟩
    · intro p q h
      exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin (r + 1))) h
    · let ev : MvPolynomial (Fin (r + 1)) ℚ →+* MvPolynomial (Fin r) ℚ :=
        (MvPolynomial.aeval (R := ℚ)
          (Fin.cases (0 : MvPolynomial (Fin r) ℚ) MvPolynomial.X)).toRingHom
      have hev_surj : Function.Surjective ev := fun q => by
        refine ⟨MvPolynomial.rename Fin.succ q, ?_⟩
        induction q using MvPolynomial.induction_on with
        | C c => simp [ev]
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p₁ j h₁ =>
          rw [map_mul, rename_X, map_mul, h₁]
          simp [ev]
      have hker : RingHom.ker ev =
          (MvPolynomial.X (0 : Fin (r + 1)) : MvPolynomial (Fin (r + 1)) ℚ) •
            (⊤ : Submodule (MvPolynomial (Fin (r + 1)) ℚ) (MvPolynomial (Fin (r + 1)) ℚ)) := by
        rw [ker_evalZero_eq_span_X0]
        ext p
        rw [Ideal.mem_span_singleton]
        constructor
        · rintro ⟨q, rfl⟩
          exact Submodule.smul_mem_pointwise_smul q _ ⊤ trivial
        · intro hp
          rcases (Submodule.mem_smul_pointwise_iff_exists p (MvPolynomial.X (0 : Fin (r + 1)))
            (⊤ : Submodule (MvPolynomial (Fin (r + 1)) ℚ) (MvPolynomial (Fin (r + 1)) ℚ))).mp hp with ⟨q, _, rfl⟩
          exact ⟨q, rfl⟩
      let e1 : QuotSMulTop (MvPolynomial.X (0 : Fin (r + 1))) (MvPolynomial (Fin (r + 1)) ℚ) ≃+*
          MvPolynomial (Fin r) ℚ :=
        (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hev_surj)
      have hmap_list : (List.ofFn (fun i : Fin r => MvPolynomial.X i.succ :
          Fin r → MvPolynomial (Fin (r + 1)) ℚ)).map ev =
          List.ofFn (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ) := by
        rw [List.map_ofFn]
        congr 1; ext i; simp [ev]
      apply isWeaklyRegular_of_addEquiv ev _ e1.toAddEquiv _ (hmap_list.symm ▸ ih)
      intro a z
      induction z using Submodule.Quotient.induction_on with
      | _ b =>
        change e1 (Ideal.Quotient.mk _ (a * b)) = ev a * e1 (Ideal.Quotient.mk _ b)
        rw [map_mul, map_mul]
        congr 1

private lemma ker_constantCoeff_eq_irrelevant (r : ℕ) :
    RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin r) ℚ →+* ℚ) =
      Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)) := by
  apply le_antisymm
  · intro p hp
    have hsub : ∀ q : MvPolynomial (Fin r) ℚ,
        q - C (constantCoeff q) ∈ Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ h₁ h₂ =>
        have : p₁ + p₂ - C (constantCoeff (p₁ + p₂)) =
            (p₁ - C (constantCoeff p₁)) + (p₂ - C (constantCoeff p₂)) := by
          simp only [map_add]; ring
        rw [this]; exact Ideal.add_mem _ h₁ h₂
      | mul_X p₁ j _ =>
        simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p₁ (Ideal.subset_span ⟨j, rfl⟩)
    have hp0 : constantCoeff p = 0 := hp
    simpa [hp0] using hsub p
  · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; simp [RingHom.mem_ker]

lemma exists_regular_seq_localization_at_irrelevant (r : ℕ)
    (m : Ideal (MvPolynomial (Fin r) ℚ))
    (hm_eq : m = Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)))
    [m.IsPrime] :
    ∃ xs : List (Localization.AtPrime m),
      xs.length = r ∧
      (∀ x ∈ xs, x ∈ maximalIdeal (Localization.AtPrime m)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime m) xs := by
  let S := MvPolynomial (Fin r) ℚ
  let xs : List (Localization.AtPrime m) :=
    (List.ofFn (MvPolynomial.X : Fin r → S)).map (algebraMap S (Localization.AtPrime m))
  refine ⟨xs, by simp [xs], ?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
    have hXm : MvPolynomial.X i ∈ m := by rw [hm_eq]; exact Ideal.subset_span ⟨i, rfl⟩
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m (Localization.AtPrime m)]
    exact Ideal.mem_map_of_mem _ hXm
  · exact (isWeaklyRegular_mvPolynomial_X r).isRegular_of_isLocalization_of_mem
      (Localization.AtPrime m) m (fun y hy => by
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
        rw [hm_eq]; exact Ideal.subset_span ⟨i, rfl⟩)

/-! ### Piece 2 & 3: Local-to-global for weighted-homogeneous ideals -/

def IsWHomogIdeal {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℚ)) : Prop :=
  ∀ p ∈ I, ∀ d : ℕ, weightedHomogeneousComponent w d p ∈ I

private lemma whomog_comp_mul {σ : Type*} (w : σ → ℕ) (f g : MvPolynomial σ ℚ) (d : ℕ) :
    weightedHomogeneousComponent w d (f * g) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
        weightedHomogeneousComponent w x.1 f * weightedHomogeneousComponent w x.2 g := by
  classical
  ext e
  rw [coeff_weightedHomogeneousComponent]
  simp only [coeff_sum, coeff_mul]
  by_cases he : Finsupp.weight w e = d
  · rw [if_pos he]
    have hswap :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal e,
            coeff a.1 (weightedHomogeneousComponent w x.1 f) *
              coeff a.2 (weightedHomogeneousComponent w x.2 g) =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal e,
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            coeff a.1 (weightedHomogeneousComponent w x.1 f) *
              coeff a.2 (weightedHomogeneousComponent w x.2 g) := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    have hsum_w : Finsupp.weight w a.1 + Finsupp.weight w a.2 = d := by
      rw [← map_add, ha, he]
    rw [Finset.sum_eq_single (Finsupp.weight w a.1, Finsupp.weight w a.2)]
    · simp [coeff_weightedHomogeneousComponent]
    · intro x hx hne
      rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
      split_ifs with h1 h2
      · exfalso; exact hne (Prod.ext h1.symm h2.symm)
      · ring
      · ring
      · ring
    · intro hnot
      exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_w)
  · rw [if_neg he]
    symm
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ha
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply he; rw [← ha, map_add, h1, h2, hx]
    · ring
    · ring
    · ring

private lemma whomog_comp_zero_eq_C {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (s : MvPolynomial (Fin r) ℚ) :
    weightedHomogeneousComponent b 0 s = C (constantCoeff s) := by
  ext e
  rw [coeff_weightedHomogeneousComponent, coeff_C]
  by_cases he : e = 0
  · subst he; simp [constantCoeff_eq]
  · have hpos : 0 < Finsupp.weight b e := by
      have hne : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
      rcases hne with ⟨j, hj⟩
      have h1 : 0 < e j * b j := Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (hb j)
      have h2 : e j * b j ≤ ∑ k ∈ e.support, e k * b k :=
        Finset.single_le_sum (f := fun k => e k * b k) (fun k _ => Nat.zero_le _) hj
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
      omega
    rw [if_neg (Nat.ne_of_gt hpos), if_neg (Ne.symm he)]

lemma local_to_global_isSMulRegular {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (I : Ideal (MvPolynomial (Fin r) ℚ)) (hI : IsWHomogIdeal b I)
    (g0 : MvPolynomial (Fin r) ℚ)
    (m : Ideal (MvPolynomial (Fin r) ℚ))
    (hm_eq : m = Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℚ)))
    [hmP : m.IsPrime]
    (hreg : IsSMulRegular
      (Localization.AtPrime m ⧸ Ideal.map (algebraMap (MvPolynomial (Fin r) ℚ) (Localization.AtPrime m)) I)
      (algebraMap (MvPolynomial (Fin r) ℚ) (Localization.AtPrime m) g0)) :
    IsSMulRegular (MvPolynomial (Fin r) ℚ ⧸ I) g0 := by
  let S := MvPolynomial (Fin r) ℚ
  let R := Localization.AtPrime m
  let ι : S →+* R := algebraMap S R
  intro z₁ z₂ hz
  induction z₁ using Submodule.Quotient.induction_on with
  | _ p₁ =>
    induction z₂ using Submodule.Quotient.induction_on with
    | _ p₂ =>
      have hdiff : g0 * (p₁ - p₂) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change Ideal.Quotient.mk I (g0 * (p₁ - p₂)) = 0
        rw [map_mul, map_sub, mul_sub, sub_eq_zero]
        exact hz
      suffices hmem : p₁ - p₂ ∈ I by
        exact (Ideal.Quotient.eq).mpr hmem
      set h := p₁ - p₂
      have hloc_zero : (ι g0) • Ideal.Quotient.mk (Ideal.map ι I) (ι h) = 0 := by
        change Ideal.Quotient.mk (Ideal.map ι I) (ι g0 * ι h) = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem ι hdiff
      have hloc_h : Ideal.Quotient.mk (Ideal.map ι I) (ι h) = 0 :=
        hreg.right_eq_zero_of_smul hloc_zero
      have hmem_map : ι h ∈ Ideal.map ι I := Ideal.Quotient.eq_zero_iff_mem.mp hloc_h
      rcases (IsLocalization.mem_map_algebraMap_iff m.primeCompl R).mp hmem_map with ⟨⟨⟨y, hyI⟩, ⟨s, hs⟩⟩, hsy⟩
      -- s * h - y is killed by some t ∉ m, hence (t * s) * h = t * y ∈ I
      have hts_eq : ι (s * h - y) = 0 := by
        have hsy' : ι h * ι s = ι y := hsy
        rw [map_sub, map_mul, mul_comm (ι s) (ι h), hsy', sub_self]
      rcases (IsLocalization.map_eq_zero_iff m.primeCompl R _).mp hts_eq with ⟨⟨t, ht⟩, hts0⟩
      have hts_nmem : t * s ∉ m := m.primeCompl.mul_mem ht hs
      have hmul_I : (t * s) * h ∈ I := by
        have hEq : (t * s) * h = t * y := by
          have h0 : t * (s * h - y) = 0 := hts0
          rw [mul_sub, sub_eq_zero, ← mul_assoc] at h0
          exact h0
        rw [hEq]
        exact I.mul_mem_left t hyI
      set u := t * s
      have hu_cc : constantCoeff u ≠ 0 := by
        intro h0
        apply hts_nmem
        rw [hm_eq, ← ker_constantCoeff_eq_irrelevant r]
        exact h0
      have hcomp_I : ∀ d : ℕ, weightedHomogeneousComponent b d h ∈ I := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          have hcomp_mul : weightedHomogeneousComponent b d (u * h) ∈ I := hI (u * h) hmul_I d
          rw [whomog_comp_mul] at hcomp_mul
          have h0d : (0, d) ∈ Finset.HasAntidiagonal.antidiagonal d := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)
          rw [← Finset.add_sum_erase _ _ h0d] at hcomp_mul
          have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d),
              weightedHomogeneousComponent b x.1 u * weightedHomogeneousComponent b x.2 h ∈ I := by
            refine I.sum_mem fun x hx => ?_
            have hx_ne : x ≠ (0, d) := (Finset.mem_erase.mp hx).1
            have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
            have hx2_lt : x.2 < d := by
              by_contra hge
              have hx1 : x.1 = 0 := by omega
              have hx2 : x.2 = d := by omega
              exact hx_ne (Prod.ext hx1 hx2)
            exact I.mul_mem_left _ (ih x.2 hx2_lt)
          have hlead : weightedHomogeneousComponent b 0 u * weightedHomogeneousComponent b d h ∈ I := by
            have := I.sub_mem hcomp_mul hrest
            simpa using this
          rw [whomog_comp_zero_eq_C b hb u] at hlead
          have hinv := I.mul_mem_left (C (constantCoeff u)⁻¹) hlead
          have hsimp : C (constantCoeff u)⁻¹ * (C (constantCoeff u) * weightedHomogeneousComponent b d h) =
              weightedHomogeneousComponent b d h := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_cc, map_one, one_mul]
          rwa [hsimp] at hinv
      rw [← sum_weightedHomogeneousComponent b h]
      rw [finsum_eq_sum_of_support_subset _ (s := h.support.image (Finsupp.weight b))]
      · exact I.sum_mem fun d _ => hcomp_I d
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        by_contra hnm; apply hd
        ext e; rw [coeff_weightedHomogeneousComponent, coeff_zero]
        split_ifs with hwe
        · by_contra hne
          exact hnm (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, hwe⟩)
        · rfl

/-! ### Piece 4: Graded Hilbert Series in PowerSeries ℚ -/

private lemma whomog_comp_mul_homog {r : ℕ} (b : Fin r → ℕ)
    {f : MvPolynomial (Fin r) ℚ} {a : ℕ} (hf : IsWeightedHomogeneous b f a)
    (v : MvPolynomial (Fin r) ℚ) (d : ℕ) :
    weightedHomogeneousComponent b d (f * v) =
      if a ≤ d then f * weightedHomogeneousComponent b (d - a) v else 0 := by
  rw [whomog_comp_mul]
  split_ifs with had
  · rw [Finset.sum_eq_single (a, d - a)]
    · rw [hf.weightedHomogeneousComponent_same]
    · intro x hx hne
      have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1_ne : x.1 ≠ a := fun h1 => hne (Prod.ext h1 (by omega))
      rw [hf.weightedHomogeneousComponent_ne x.1 hx1_ne, zero_mul]
    · intro hnot
      exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le had))
  · refine Finset.sum_eq_zero fun x hx => ?_
    have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx1_ne : x.1 ≠ a := by omega
    rw [hf.weightedHomogeneousComponent_ne x.1 hx1_ne, zero_mul]

private lemma finrank_piece_step {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j)
    (I J : Ideal (MvPolynomial (Fin r) ℚ)) (hI : IsWHomogIdeal b I)
    (f : MvPolynomial (Fin r) ℚ) (a : ℕ) (hf : IsWeightedHomogeneous b f a)
    (hJ : J = I ⊔ Ideal.span {f})
    (hreg : IsSMulRegular (MvPolynomial (Fin r) ℚ ⧸ I) f) (d : ℕ) :
    let PI (n : ℕ) := Submodule.map ((Submodule.mkQ I).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b n)
    let PJ (n : ℕ) := Submodule.map ((Submodule.mkQ J).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b n)
    Module.finrank ℚ (PJ d) + (if a ≤ d then Module.finrank ℚ (PI (d - a)) else 0) =
      Module.finrank ℚ (PI d) := by
  subst hJ
  intro PI PJ
  have hfin_w : ∀ n, Module.Finite ℚ (weightedHomogeneousSubmodule ℚ b n) := fun n =>
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg ℚ b (fun j => (hb j).ne') n)
  have hfin_PI : ∀ n, Module.Finite ℚ (PI n) := fun n => Module.Finite.map _ _
  have hfin_PJ : Module.Finite ℚ (PJ d) := Module.Finite.map _ _
  let qmap : (MvPolynomial (Fin r) ℚ ⧸ I) →ₗ[ℚ] (MvPolynomial (Fin r) ℚ ⧸ (I ⊔ Ideal.span {f})) :=
    (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {f})).restrictScalars ℚ
  let φ : PI d →ₗ[ℚ] PJ d :=
    { toFun := fun x => ⟨qmap x.1, by
        rcases x.2 with ⟨g, hg, hgx⟩
        refine ⟨g, hg, ?_⟩
        rw [← hgx]; rfl⟩
      map_add' := fun x y => Subtype.ext (qmap.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (qmap.map_smul c x.1) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, ⟨g, hg, rfl⟩⟩
    exact ⟨⟨(Submodule.mkQ I) g, ⟨g, hg, rfl⟩⟩, Subtype.ext rfl⟩
  have hrange_φ : Module.finrank ℚ (LinearMap.range φ) = Module.finrank ℚ (PJ d) := by
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_φ] at hrank_null
  split_ifs with had
  · let μ : PI (d - a) →ₗ[ℚ] PI d :=
      { toFun := fun x => ⟨f • x.1, by
          rcases x.2 with ⟨g, hg, hgx⟩
          refine ⟨f * g, ?_, ?_⟩
          · change f * g ∈ weightedHomogeneousSubmodule ℚ b d
            rw [mem_weightedHomogeneousSubmodule]
            have hg' : IsWeightedHomogeneous b g (d - a) :=
              (mem_weightedHomogeneousSubmodule ℚ b (d - a) g).mp hg
            have hmul := hf.mul hg'
            rwa [Nat.add_sub_of_le had] at hmul
          · rw [← hgx]; rfl⟩
        map_add' := fun x y => Subtype.ext (smul_add f x.1 y.1)
        map_smul' := fun c x => Subtype.ext (by
          change f • (c • x.1) = c • (f • x.1)
          exact smul_comm f c x.1) }
    have hμ_inj : Function.Injective μ := fun x y h => by
      apply Subtype.ext
      exact hreg (congrArg Subtype.val h)
    have hker_eq : LinearMap.ker φ = LinearMap.range μ := by
      ext ⟨x, hx⟩
      rcases hx with ⟨g, hg, hgx⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        have hq0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := by
          have h1 : qmap x = 0 := congrArg Subtype.val h0
          rw [← hgx] at h1
          exact h1
        have hgJ : g ∈ I ⊔ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp hq0
        rcases Submodule.mem_sup.mp hgJ with ⟨u, huI, w, hw, huw⟩
        rcases Ideal.mem_span_singleton.mp hw with ⟨v, rfl⟩
        have hgd : weightedHomogeneousComponent b d g = g :=
          ((mem_weightedHomogeneousSubmodule ℚ b d g).mp hg).weightedHomogeneousComponent_same
        have hcomp : g = weightedHomogeneousComponent b d u +
            f * weightedHomogeneousComponent b (d - a) v := by
          rw [← hgd, ← huw, map_add, whomog_comp_mul_homog b hf v d, if_pos had]
        refine ⟨⟨(Submodule.mkQ I) (weightedHomogeneousComponent b (d - a) v),
          ⟨_, weightedHomogeneousComponent_mem _ _ _, rfl⟩⟩, Subtype.ext ?_⟩
        change f • Ideal.Quotient.mk I (weightedHomogeneousComponent b (d - a) v) = x
        rw [← hgx]
        change Ideal.Quotient.mk I (f * weightedHomogeneousComponent b (d - a) v) = Ideal.Quotient.mk I g
        rw [hcomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hI u huI d), zero_add]
      · rintro ⟨⟨y, ⟨v, hv, hyv⟩⟩, hEq⟩
        apply Subtype.ext
        have hxEq : x = f • y := (congrArg Subtype.val hEq).symm
        change qmap x = 0
        rw [hxEq, ← hyv]
        change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) (f * v) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact (le_sup_right : Ideal.span {f} ≤ I ⊔ Ideal.span {f})
          (Ideal.mul_mem_right v _ (Ideal.subset_span (Set.mem_singleton f)))
    have hker_dim : Module.finrank ℚ (LinearMap.ker φ) = Module.finrank ℚ (PI (d - a)) := by
      rw [hker_eq]
      exact LinearMap.finrank_range_of_inj hμ_inj
    rw [hker_dim] at hrank_null
    exact hrank_null
  · have hker_bot : LinearMap.ker φ = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x, hx⟩ h0
      rcases hx with ⟨g, hg, hgx⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hq0 : Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 := by
        have h1 : qmap x = 0 := congrArg Subtype.val h0
        rw [← hgx] at h1
        exact h1
      have hgJ : g ∈ I ⊔ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp hq0
      rcases Submodule.mem_sup.mp hgJ with ⟨u, huI, w, hw, huw⟩
      rcases Ideal.mem_span_singleton.mp hw with ⟨v, rfl⟩
      have hgd : weightedHomogeneousComponent b d g = g :=
        ((mem_weightedHomogeneousSubmodule ℚ b d g).mp hg).weightedHomogeneousComponent_same
      have hcomp : g = weightedHomogeneousComponent b d u := by
        rw [← hgd, ← huw, map_add, whomog_comp_mul_homog b hf v d, if_neg had, add_zero]
      change x = 0
      rw [← hgx]
      change Ideal.Quotient.mk I g = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hcomp]
      exact hI u huI d
    rw [hker_bot, finrank_bot, add_zero] at hrank_null
    simpa using hrank_null

private lemma finite_weight_eq {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j) (d : ℕ) :
    Set.Finite {e : Fin r →₀ ℕ | Finsupp.weight b e = d} := by
  refine Set.Finite.subset (s := (DFunLike.coe ⁻¹' Set.pi Set.univ fun _ : Fin r => Set.Iic d)) ?_ ?_
  · have hbij : Set.Finite (Set.pi Set.univ fun _ : Fin r => Set.Iic d) :=
      Set.Finite.pi fun _ => Set.finite_Iic d
    exact hbij.preimage (fun e₁ _ e₂ _ h => Finsupp.ext (congrFun h))
  · intro e he j _
    change e j ≤ d
    have he' : Finsupp.weight b e = d := he
    have h1 : e j * b j ≤ Finsupp.weight b e := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      by_cases hj : j ∈ e.support
      · exact Finset.single_le_sum (f := fun k => e k * b k) (fun k _ => Nat.zero_le _) hj
      · have h0 : e j = 0 := Finsupp.notMem_support_iff.mp hj
        simp [h0]
    have h2 : e j ≤ e j * b j := Nat.le_mul_of_pos_right (e j) (hb j)
    omega

private lemma finrank_weightedHomogeneousSubmodule {r : ℕ} (b : Fin r → ℕ) (hb : ∀ j, 0 < b j) (d : ℕ) :
    Module.finrank ℚ (weightedHomogeneousSubmodule ℚ b d) =
      Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b e = d} := by
  let s : Set (Fin r →₀ ℕ) := {e : Fin r →₀ ℕ | Finsupp.weight b e = d}
  have : Finite s := (finite_weight_eq b hb d).to_subtype
  let _ : Fintype s := Fintype.ofFinite s
  let e : weightedHomogeneousSubmodule ℚ b d ≃ₗ[ℚ] (s → ℚ) :=
    { toFun := fun p x => MvPolynomial.coeff x.1 p.1
      invFun := fun f => ⟨∑ x : s, MvPolynomial.monomial x.1 (f x), by
        rw [mem_weightedHomogeneousSubmodule]
        refine IsWeightedHomogeneous.sum _ _ _ fun x _ => ?_
        exact isWeightedHomogeneous_monomial b x.1 (f x) x.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext m
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        by_cases hm : Finsupp.weight b m = d
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro x _ hne
            have : x.1 ≠ m := fun h => hne (Subtype.ext h)
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_zero]
          · symm
            by_contra hne
            exact hm (((mem_weightedHomogeneousSubmodule _ _ _ _).mp p.2) hne)
          · intro x _
            have : x.1 ≠ m := fun h => hm (h ▸ x.2)
            simp [this]
      right_inv := fun f => by
        ext x
        dsimp only
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hne
          have : y.1 ≠ x.1 := fun h => hne (Subtype.ext h)
          simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      map_add' := fun p q => by ext x; simp
      map_smul' := fun c p => by ext x; simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

private lemma powerSeries_div_mul_one_sub_X_pow (c : ℕ) (hc : 0 < c) :
    PowerSeries.mk (fun d : ℕ => if c ∣ d then (1 : ℚ) else 0) *
      (1 - PowerSeries.X ^ c) = 1 := by
  ext d
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff d
      (PowerSeries.mk (fun n : ℕ => if c ∣ n then (1 : ℚ) else 0) * PowerSeries.X ^ c) =
      if c ≤ d then (if c ∣ d - c then (1 : ℚ) else 0) else 0 := by
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hcd : c ≤ d
    · rw [if_pos hcd, if_pos hcd, PowerSeries.coeff_mk]
    · rw [if_neg hcd, if_neg hcd]
  rw [hmul]
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ c ≤ 0 := by omega
    simp [hnot]
  · rw [if_neg hd0]
    by_cases hcd : c ≤ d
    · rw [if_pos hcd]
      have hiff : c ∣ d ↔ c ∣ d - c := by
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          have : 1 ≤ q := by
            rcases q with _ | q
            · omega
            · omega
          rw [Nat.mul_sub_left_distrib, mul_one, hq]
        · rintro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hcd]
      by_cases hdvd : c ∣ d
      · rw [if_pos hdvd, if_pos (hiff.mp hdvd), sub_self]
      · rw [if_neg hdvd, if_neg (mt hiff.mpr hdvd), sub_self]
    · rw [if_neg hcd]
      have hndvd : ¬ c ∣ d := fun ⟨q, hq⟩ => by
        rcases q with _ | q
        · omega
        · have : c ≤ c * (q + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos q)
          omega
      rw [if_neg hndvd, sub_zero]

private lemma powerSeries_weight_count_mul_prod :
    ∀ (r : ℕ) (b : Fin r → ℕ), (∀ j, 0 < b j) →
      PowerSeries.mk (fun d : ℕ => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b e = d} : ℚ)) *
        ∏ j : Fin r, (1 - PowerSeries.X ^ b j) = 1 := by
  intro r
  induction r with
  | zero =>
    intro b _
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd
      have hcard : Nat.card {e : Fin 0 →₀ ℕ | Finsupp.weight b e = 0} = 1 := by
        let _ : Unique {e : Fin 0 →₀ ℕ | Finsupp.weight b e = 0} :=
          { default := ⟨0, by simp⟩
            uniq := fun ⟨e, _⟩ => Subtype.ext (Finsupp.ext fun i => Fin.elim0 i) }
        exact Nat.card_unique
      rw [hcard]; simp
    · have hempty : IsEmpty {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} :=
        ⟨fun ⟨e, he⟩ => by
          have h0 : e = 0 := Finsupp.ext fun i => Fin.elim0 i
          have he' : Finsupp.weight b e = d := he
          rw [h0, map_zero] at he'
          exact hd he'.symm⟩
      have hcard0 : Nat.card {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} = 0 := by
        let _ : Fintype {e : Fin 0 →₀ ℕ | Finsupp.weight b e = d} := Fintype.ofIsEmpty
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      rw [if_neg hd, hcard0]; simp
  | succ r ih =>
    intro b hb
    let b' : Fin r → ℕ := fun j => b j.succ
    have hb' : ∀ j, 0 < b' j := fun j => hb j.succ
    have hsplit : PowerSeries.mk (fun d : ℕ =>
        (Nat.card {e : Fin (r + 1) →₀ ℕ | Finsupp.weight b e = d} : ℚ)) =
      PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) *
        PowerSeries.mk (fun d : ℕ =>
          (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ)) := by
      ext d
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      let S := {e : Fin (r + 1) →₀ ℕ | Finsupp.weight b e = d}
      have hfinS : Finite S := (finite_weight_eq b hb d).to_subtype
      let _ : Fintype S := Fintype.ofFinite S
      have hcardS : (Nat.card S : ℚ) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          (if b 0 ∣ x.1 then (1 : ℚ) else 0) *
            (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} : ℚ) := by
        -- Partition S by x.1 = e 0 * b 0
        have hpart : S.ncard = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            (if b 0 ∣ x.1 then Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} else 0) := by
          let _ : ∀ x : ℕ × ℕ, Fintype {e : Fin r →₀ ℕ | Finsupp.weight b' e = x.2} := fun x =>
            @Fintype.ofFinite _ (finite_weight_eq b' hb' x.2).to_subtype
          rw [Set.ncard_eq_toFinset_card S (finite_weight_eq b hb d)]
          let fiber (x : ℕ × ℕ) : Finset (Fin (r + 1) →₀ ℕ) :=
            (finite_weight_eq b hb d).toFinset.filter fun e => e 0 * b 0 = x.1
          have hdisj : (Finset.HasAntidiagonal.antidiagonal d : Set (ℕ × ℕ)).PairwiseDisjoint fiber := by
            intro x hx y hy hxy
            change Disjoint (fiber x) (fiber y)
            rw [Finset.disjoint_left]
            intro e he1 he2
            simp only [fiber, Finset.mem_filter] at he1 he2
            have hx1 : x.1 = y.1 := he1.2.symm.trans he2.2
            have hx_s : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            have hy_s : y.1 + y.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
            exact hxy (Prod.ext hx1 (by omega))
          have hbiU : (finite_weight_eq b hb d).toFinset = (Finset.HasAntidiagonal.antidiagonal d).biUnion fiber := by
            ext e
            simp only [Finset.mem_biUnion, fiber, Finset.mem_filter, Set.Finite.mem_toFinset,
              Finset.HasAntidiagonal.mem_antidiagonal]
            constructor
            · intro he
              have hle : e 0 * b 0 ≤ d := by
                have h1 : e 0 * b 0 ≤ Finsupp.weight b e := by
                  rw [Finsupp.weight_apply, Finsupp.sum]
                  by_cases h0 : (0 : Fin (r + 1)) ∈ e.support
                  · exact Finset.single_le_sum (f := fun k => e k * b k) (fun k _ => Nat.zero_le _) h0
                  · simp [Finsupp.notMem_support_iff.mp h0]
                have he' : Finsupp.weight b e = d := he
                omega
              exact ⟨(e 0 * b 0, d - e 0 * b 0), Nat.add_sub_of_le hle, he, rfl⟩
            · rintro ⟨x, _, he, _⟩; exact he
          rw [hbiU, Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx_sum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          split_ifs with hdvd
          · rcases hdvd with ⟨q, hq⟩
            rw [Nat.card_eq_fintype_card]
            symm
            refine Finset.card_bij (s := Finset.univ) (t := fiber x)
              (fun e' _ => Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) ?_ ?_ ?_
            · intro e' _
              simp only [fiber, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
              have h0val : (Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) 0 = q := by
                simp
              have hw : Finsupp.weight b (Finsupp.equivFunOnFinite.symm (Fin.cases q (fun j => e'.1 j))) =
                  q * b 0 + Finsupp.weight b' e'.1 := by
                rw [Finsupp.weight_apply, Finsupp.weight_apply,
                  Finsupp.sum_fintype _ _ (fun _ => by simp),
                  Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_succ]
                simp [b']
              refine ⟨?_, ?_⟩
              · rw [hw, mul_comm q (b 0), ← hq, e'.2, hx_sum]
              · rw [h0val, mul_comm, ← hq]
            · intro e₁ _ e₂ _ hEq
              apply Subtype.ext; ext j
              have := congrArg (fun f : Fin (r + 1) →₀ ℕ => f j.succ) hEq
              simpa using this
            · intro e he
              simp only [fiber, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
              have he0 : e 0 = q := by
                have hmul : e 0 * b 0 = q * b 0 := by rw [he.2, hq, mul_comm]
                exact Nat.eq_of_mul_eq_mul_right (hb 0) hmul
              let e' : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => e j.succ)
              have hw' : Finsupp.weight b' e' = x.2 := by
                have hw : Finsupp.weight b e = e 0 * b 0 + Finsupp.weight b' e' := by
                  rw [Finsupp.weight_apply, Finsupp.weight_apply,
                    Finsupp.sum_fintype _ _ (fun _ => by simp),
                    Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_succ]
                  simp [b', e']
                omega
              refine ⟨⟨e', hw'⟩, Finset.mem_univ _, ?_⟩
              ext i
              refine Fin.cases ?_ ?_ i
              · simp [he0]
              · intro j; simp [e']
          · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he
            simp only [fiber, Finset.mem_filter] at he
            exact hdvd ⟨e 0, by rw [← he.2, mul_comm]⟩
        have hnc : Nat.card S = S.ncard := (Set.ncard_def S).symm
        rw [hnc, hpart, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      exact hcardS
    rw [hsplit, Fin.prod_univ_succ]
    calc (PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) *
            PowerSeries.mk (fun d : ℕ => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ))) *
            ((1 - PowerSeries.X ^ b 0) * ∏ i : Fin r, (1 - PowerSeries.X ^ b' i))
        = (PowerSeries.mk (fun d : ℕ => if b 0 ∣ d then (1 : ℚ) else 0) * (1 - PowerSeries.X ^ b 0)) *
          (PowerSeries.mk (fun d : ℕ => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b' e = d} : ℚ)) *
            ∏ i : Fin r, (1 - PowerSeries.X ^ b' i)) := by ring
      _ = 1 * 1 := by rw [powerSeries_div_mul_one_sub_X_pow (b 0) (hb 0), ih b' hb']
      _ = 1 := one_mul 1

lemma gly_positivity_of_regular_seq {r : ℕ} (a b : Fin r → ℕ)
    (hb : ∀ j, 0 < b j)
    (f : Fin r → MvPolynomial (Fin r) ℚ)
    (hf_hom : ∀ i, IsWeightedHomogeneous b (f i) (a i))
    (hf_reg : ∀ k (hk : k < r),
      IsSMulRegular
        (MvPolynomial (Fin r) ℚ ⧸ Ideal.span { x : MvPolynomial (Fin r) ℚ | ∃ i : Fin r, i.1 < k ∧ f i = x })
        (f ⟨k, hk⟩))
    (P : ℚ[X])
    (hP : P * ∏ j : Fin r, (1 - Polynomial.X ^ b j) = ∏ i : Fin r, (1 - Polynomial.X ^ a i)) :
    ∀ d : ℕ, 0 ≤ P.coeff d := by
  let S := MvPolynomial (Fin r) ℚ
  let Iof (k : ℕ) : Ideal S := Ideal.span { x : S | ∃ i : Fin r, i.1 < k ∧ f i = x }
  let piece (k d : ℕ) : Submodule ℚ (S ⧸ Iof k) :=
    Submodule.map ((Submodule.mkQ (Iof k)).restrictScalars ℚ) (weightedHomogeneousSubmodule ℚ b d)
  let H (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun d => (Module.finrank ℚ (piece k d) : ℚ)
  have hI_hom : ∀ k, IsWHomogIdeal b (Iof k) := by
    intro k p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hik, rfl⟩ d
      by_cases hda : d = a i
      · rw [hda, (hf_hom i).weightedHomogeneousComponent_same]
        exact Ideal.subset_span ⟨i, hik, rfl⟩
      · rw [(hf_hom i).weightedHomogeneousComponent_ne d hda]
        exact Submodule.zero_mem _
    · intro d; simp
    · intro x y _ _ hx hy d; rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
    · intro c x _ hx d
      rw [smul_eq_mul, whomog_comp_mul]
      exact (Iof k).sum_mem fun y _ => Ideal.mul_mem_left _ _ (hx y.2)
  have hstep : ∀ k (hk : k < r), H (k + 1) = (1 - PowerSeries.X ^ a ⟨k, hk⟩) * H k := by
    intro k hk
    have hsup : Iof k ⊔ Ideal.span {f ⟨k, hk⟩} = Iof (k + 1) := by
      simp only [Iof, ← Ideal.span_union]
      congr 1; ext x
      simp only [Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨⟨k, hk⟩, by simp, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i.1 < k
        · exact Or.inl ⟨i, hik, rfl⟩
        · exact Or.inr (congrArg f (Fin.ext (show i.1 = k by omega)))
    ext d
    rw [PowerSeries.coeff_mk, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul']
    have hdim := finrank_piece_step b hb (Iof k) (Iof (k + 1)) (hI_hom k) (f ⟨k, hk⟩) (a ⟨k, hk⟩)
      (hf_hom ⟨k, hk⟩) hsup.symm (hf_reg k hk) d
    split_ifs with had
    · rw [PowerSeries.coeff_mk]
      have hcast : (Module.finrank ℚ (piece (k + 1) d) : ℚ) +
          (Module.finrank ℚ (piece k (d - a ⟨k, hk⟩)) : ℚ) =
          (Module.finrank ℚ (piece k d) : ℚ) := by
        exact_mod_cast (by simpa [had] using hdim)
      linarith
    · have hcast : (Module.finrank ℚ (piece (k + 1) d) : ℚ) = (Module.finrank ℚ (piece k d) : ℚ) := by
        exact_mod_cast (by simpa [had] using hdim)
      linarith
  have hind : ∀ k (hk : k ≤ r),
      H k = (∏ i : Fin k, (1 - PowerSeries.X ^ a ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) * H 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep k (by omega), ih (by omega), Fin.prod_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      ring
  have hHr : H r = (∏ i : Fin r, (1 - PowerSeries.X ^ a i)) * H 0 := by
    have := hind r le_rfl
    simpa using this
  have hH0 : H 0 = PowerSeries.mk (fun d => (Nat.card {e : Fin r →₀ ℕ | Finsupp.weight b e = d} : ℚ)) := by
    ext d
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hbot : Iof 0 = ⊥ := by simp [Iof]
    have hinj : Function.Injective ((Submodule.mkQ (Iof 0)).restrictScalars ℚ) := by
      intro x y h
      have h0 : x - y ∈ Iof 0 := (Submodule.Quotient.eq _).mp h
      rw [hbot] at h0
      exact sub_eq_zero.mp h0
    have hdim : Module.finrank ℚ (piece 0 d) = Module.finrank ℚ (weightedHomogeneousSubmodule ℚ b d) := by
      let e := LinearEquiv.ofInjective (((Submodule.mkQ (Iof 0)).restrictScalars ℚ).comp
        (weightedHomogeneousSubmodule ℚ b d).subtype) (hinj.comp Subtype.val_injective)
      have hrange : LinearMap.range (((Submodule.mkQ (Iof 0)).restrictScalars ℚ).comp
          (weightedHomogeneousSubmodule ℚ b d).subtype) = piece 0 d := by
        ext x
        simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Subtype.exists, piece, Submodule.mem_map]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rw [← hrange, ← LinearEquiv.finrank_eq e]
    rw [hdim, finrank_weightedHomogeneousSubmodule b hb d]
  have hprod_ps : (P : PowerSeries ℚ) * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) =
      ∏ i : Fin r, (1 - PowerSeries.X ^ a i) := by
    have hmap := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hP
    simpa [map_mul, map_prod, map_sub, map_one, map_pow] using hmap
  have hHr_mul : H r * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) =
      (P : PowerSeries ℚ) * ∏ j : Fin r, (1 - PowerSeries.X ^ b j) := by
    rw [hHr, mul_assoc, hH0, powerSeries_weight_count_mul_prod r b hb, mul_one, hprod_ps]
  have hden_unit : IsUnit (∏ j : Fin r, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b j)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : PowerSeries.constantCoeff (∏ j : Fin r, (1 - (PowerSeries.X : PowerSeries ℚ) ^ b j)) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (hb j).ne', sub_zero]
    rw [h1]
    exact isUnit_one
  have hEq : H r = (P : PowerSeries ℚ) := hden_unit.mul_left_inj.mp hHr_mul
  intro d
  have hcd := congrArg (PowerSeries.coeff d) hEq
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe] at hcd
  rw [← hcd]
  exact Nat.cast_nonneg _


lemma gly_positivity {r : ℕ} (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hhall : ∀ I : Finset (Fin r), I.Nonempty →
      I.card ≤ (Finset.univ.filter fun i : Fin r => M4A.inSemigroup (I.image b) (a i)).card)
    (P : ℚ[X])
    (hP : P * ∏ j : Fin r, (1 - Polynomial.X ^ b j) = ∏ i : Fin r, (1 - Polynomial.X ^ a i)) :
    ∀ d : ℕ, 0 ≤ P.coeff d := by
  let S := MvPolynomial (Fin r) ℚ
  obtain ⟨f, hf_hom, hf_zero⟩ := M4A.exists_homog_param_system a b hb hhall
  let m : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin r → S))
  have hmP : m.IsPrime := M4A.irrelevant_isPrime
  let R := Localization.AtPrime m
  let ι : S →+* R := algebraMap S R
  have hf_mem_m : ∀ i, f i ∈ m := by
    intro i
    have h0 : weightedHomogeneousComponent b 0 (f i) = 0 :=
      (hf_hom i).weightedHomogeneousComponent_ne 0 (ha i).ne
    have hcc : constantCoeff (f i) = 0 := by
      have h1 := whomog_comp_zero_eq_C b hb (f i)
      rw [h0] at h1
      have h2 := congrArg MvPolynomial.constantCoeff h1.symm
      simpa using h2
    have hker : f i ∈ RingHom.ker (MvPolynomial.constantCoeff : S →+* ℚ) := hcc
    rwa [ker_constantCoeff_eq_irrelevant r] at hker
  have hf_mem : ∀ i, ι (f i) ∈ maximalIdeal R := by
    intro i
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m R]
    exact Ideal.mem_map_of_mem ι (hf_mem_m i)
  have hf_rad : ∀ Q : Ideal R, Q.IsPrime → Ideal.span (Set.range (ι ∘ f)) ≤ Q → Q = maximalIdeal R := by
    intro Q hQP hspanQ
    let p : Ideal S := Ideal.comap ι Q
    have hpP : p.IsPrime := Ideal.comap_isPrime ι Q
    have hfp : Ideal.span (Set.range f) ≤ p := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hspanQ (Ideal.subset_span ⟨i, rfl⟩)
    have hm_le_p : m ≤ p := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hf_zero p hpP hfp j
    have hp_le_m : p ≤ m := by
      intro s hs
      by_contra hsm
      have hu : IsUnit (ι s) := IsLocalization.map_units (M := m.primeCompl) R ⟨s, hsm⟩
      have h1 : (1 : R) ∈ Q := by
        rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
        simpa [hv] using Q.mul_mem_right v hs
      exact hQP.ne_top (by rw [Ideal.eq_top_iff_one]; exact h1)
    have hpm : p = m := le_antisymm hp_le_m hm_le_p
    rw [← IsLocalization.map_under m.primeCompl R Q]
    change Ideal.map ι p = maximalIdeal R
    rw [hpm, IsLocalization.AtPrime.map_eq_maximalIdeal m R]
  have hdepth := exists_regular_seq_localization_at_irrelevant r m rfl
  have hreg_loc := M4B.isRegular_prefix_of_only_maximalPrime hdepth (ι ∘ f) hf_mem hf_rad
  have hreg_glob : ∀ k (hk : k < r),
      IsSMulRegular
        (S ⧸ Ideal.span { x : S | ∃ i : Fin r, i.1 < k ∧ f i = x }) (f ⟨k, hk⟩) := by
    intro k hk
    let Ik : Ideal S := Ideal.span { x : S | ∃ i : Fin r, i.1 < k ∧ f i = x }
    have hIk_hom : IsWHomogIdeal b Ik := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, hik, rfl⟩ d
        by_cases hda : d = a i
        · rw [hda, (hf_hom i).weightedHomogeneousComponent_same]
          exact Ideal.subset_span ⟨i, hik, rfl⟩
        · rw [(hf_hom i).weightedHomogeneousComponent_ne d hda]
          exact Submodule.zero_mem _
      · intro d; simp
      · intro x y _ _ hx hy d; rw [map_add]; exact Ideal.add_mem _ (hx d) (hy d)
      · intro c x _ hx d
        rw [smul_eq_mul, whomog_comp_mul]
        exact Ik.sum_mem fun y _ => Ideal.mul_mem_left _ _ (hx y.2)
    have hmap_eq : Ideal.map ι Ik = Ideal.span { x : R | ∃ i : Fin r, i.1 < k ∧ (ι ∘ f) i = x } := by
      rw [Ideal.map_span]
      congr 1; ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨f i, ⟨i, hi, rfl⟩, rfl⟩
    have hloc_k := hreg_loc k hk
    rw [← hmap_eq] at hloc_k
    exact local_to_global_isSMulRegular b hb Ik hIk_hom (f ⟨k, hk⟩) m rfl hloc_k
  exact gly_positivity_of_regular_seq a b hb f hf_hom hreg_glob P hP

end M4C

#print axioms M4C.gly_positivity

