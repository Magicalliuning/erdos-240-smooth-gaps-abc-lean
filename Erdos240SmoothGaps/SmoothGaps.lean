module

public import Erdos240SmoothGaps.Upstream
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Pólya's Smooth-Number Gap Theorem (`Erdos240.erdos_240.variants.finite`) via `abc`

Proves the exact statement of `Erdos240.erdos_240.variants.finite` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/240.lean`):
for any finite nonempty set `P` of primes, writing `a P i` for the `i`-th smallest positive
integer all of whose prime factors belong to `P`, we have
`Tendsto (fun i ↦ a P (i + 1) - a P i) atTop atTop`,
and in fact an explicit power lower bound `(a P i : ℝ) ≤ C * ((a P (i + 1) - a P i : ℕ) : ℝ) ^ (3 / 2)`.
-/


@[expose] public section

namespace Erdos240SmoothGaps

open Filter UniqueFactorizationMonoid

/-- Positive integers all of whose prime factors lie in `P`, matching `Erdos675.composedOf` verbatim. -/
def composedOf (P : Set ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ P}

/-- The `i`-th smallest element of `composedOf P`, matching `Erdos240.a` verbatim. -/
noncomputable def a (P : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ composedOf P) i

/-- If every prime factor of `m > 0` divides `Q > 0`, then `radical m ≤ Q`. -/
theorem radical_le_of_prime_dvd {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ Q) : (radical m : ℕ) ≤ Q := by
  have hdvd : m ∣ Q ^ m := by
    rw [← Nat.factorization_le_iff_dvd hm.ne' (pow_ne_zero m hQ.ne')]
    intro p
    by_cases hp : p ∈ m.primeFactors
    · obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpQ : p ∣ Q := h p hp_prime hp_dvd
      have h1 : 1 ≤ Q.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hQ.ne' hpQ
      have h2 : m.factorization p ≤ m := by
        calc m.factorization p
            ≤ p ^ m.factorization p := (Nat.lt_pow_self hp_prime.one_lt).le
          _ ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    · have hzero : m.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      simp [hzero]
  have hr : radical m ∣ radical (Q ^ m) := radical_dvd_radical hdvd (pow_ne_zero m hQ.ne')
  rw [radical_pow Q hm.ne'] at hr
  exact Nat.le_of_dvd hQ (hr.trans radical_dvd_self)

/-- When `P` is a nonempty set of primes, `composedOf P` is infinite. -/
theorem composedOf_infinite {P : Set ℕ} (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    (composedOf P).Infinite := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀_prime : p₀.Prime := hpr hp₀
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => p₀ ^ k)
    (Nat.pow_right_injective hp₀_prime.two_le) fun k => ?_
  refine ⟨pow_pos hp₀_prime.pos k, fun q hq hqdvd => ?_⟩
  have hqp : q = p₀ := (Nat.prime_dvd_prime_iff_eq hq hp₀_prime).mp (hq.dvd_of_dvd_pow hqdvd)
  exact hqp ▸ hp₀

/-- Explicit `abc` power gap bound for `P`-smooth numbers:
there exists `C > 0` such that `(a P i : ℝ) ≤ C * ((a P (i + 1) - a P i : ℕ) : ℝ) ^ (3 / 2)`
for all `i : ℕ`. -/
theorem smooth_gap_power_lower_bound (hAbc : AbcStatement)
    {P : Set ℕ} (hP : P.Finite) (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      (a P i : ℝ) ≤ C * ((a P (i + 1) - a P i : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  have hinf : (composedOf P).Infinite := composedOf_infinite hne hpr
  have hstrict : StrictMono (a P) := Nat.nth_strictMono hinf
  have hmem : ∀ i, a P i ∈ composedOf P := fun i => Nat.nth_mem_of_infinite hinf i
  obtain ⟨K, hK⟩ := hAbc (ε := (1 : ℝ) / 2) (by norm_num)
  let M : ℕ := ∏ p ∈ hP.toFinset, p
  have hM_pos : 0 < M :=
    Finset.prod_pos fun p hp => (hpr (hP.mem_toFinset.mp hp)).pos
  let K₀ : ℝ := max K 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let C : ℝ := K₀ * (M : ℝ) ^ ((3 : ℝ) / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun i => ?_⟩
  have hai_pos : 0 < a P i := (hmem i).1
  have hai_lt : a P i < a P (i + 1) := hstrict (Nat.lt_succ_self i)
  have hai1_pos : 0 < a P (i + 1) := lt_trans hai_pos hai_lt
  let d : ℕ := Nat.gcd (a P i) (a P (i + 1))
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hai_pos
  let u : ℕ := a P i / d
  let v : ℕ := a P (i + 1) / d
  have hdu : d * u = a P i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hdv : d * v = a P (i + 1) := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu_pos : 0 < u := by nlinarith
  have huv : u < v := by nlinarith
  let g : ℕ := v - u
  have hg_pos : 0 < g := by omega
  have hugv : u + g = v := by omega
  have hcop_uv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd_pos
  have hcop_ug : u.Coprime g := by
    rw [← Nat.coprime_self_add_right]
    simpa [hugv] using hcop_uv
  have habc_i := hK u g v hu_pos hg_pos hcop_ug hugv
  have h32 : (1 : ℝ) + (1 : ℝ) / 2 = (3 : ℝ) / 2 := by norm_num
  rw [h32] at habc_i
  have hrad_le : (radical (u * g * v) : ℕ) ≤ M * g := by
    have hv_pos : 0 < v := lt_trans hu_pos huv
    have hugv_pos : 0 < u * g * v := Nat.mul_pos (Nat.mul_pos hu_pos hg_pos) hv_pos
    refine radical_le_of_prime_dvd hugv_pos (Nat.mul_pos hM_pos hg_pos) fun p hp hpdvd => ?_
    rcases hp.dvd_mul.mp hpdvd with hug | hv
    · rcases hp.dvd_mul.mp hug with hu | hg
      · have hp_ai : p ∣ a P i := hu.trans ⟨d, by linarith⟩
        have hp_P : p ∈ hP.toFinset := hP.mem_toFinset.mpr ((hmem i).2 p hp hp_ai)
        exact (Finset.dvd_prod_of_mem _ hp_P).trans (dvd_mul_right M g)
      · exact hg.trans (dvd_mul_left g M)
    · have hp_ai1 : p ∣ a P (i + 1) := hv.trans ⟨d, by linarith⟩
      have hp_P : p ∈ hP.toFinset := hP.mem_toFinset.mpr ((hmem (i + 1)).2 p hp hp_ai1)
      exact (Finset.dvd_prod_of_mem _ hp_P).trans (dvd_mul_right M g)
  have hrad_r : ((radical (u * g * v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
      ((M * g : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
  have hv_bound : (v : ℝ) ≤ K₀ * (M : ℝ) ^ ((3 : ℝ) / 2) * (g : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (v : ℝ)
        ≤ K * ((radical (u * g * v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := habc_i
      _ ≤ K₀ * ((radical (u * g * v) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ K₀ * ((M * g : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hrad_r hK₀_pos.le
      _ = K₀ * (M : ℝ) ^ ((3 : ℝ) / 2) * (g : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg g), mul_assoc]
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hd_le_rpow : (d : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (d : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  have hdg_eq : d * g = a P (i + 1) - a P i := by
    have : d * u + d * g = d * v := by rw [← mul_add, hugv]
    omega
  calc (a P i : ℝ)
      ≤ (a P (i + 1) : ℝ) := by exact_mod_cast hai_lt.le
    _ = (d : ℝ) * (v : ℝ) := by exact_mod_cast hdv.symm
    _ ≤ (d : ℝ) * (C * (g : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hv_bound (Nat.cast_nonneg d)
    _ = C * ((d : ℝ) * (g : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ C * ((d : ℝ) ^ ((3 : ℝ) / 2) * (g : ℝ) ^ ((3 : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        exact mul_le_mul_of_nonneg_right hd_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg g) _)
    _ = C * ((a P (i + 1) - a P i : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg g)]
        congr 2
        exact_mod_cast hdg_eq

/-- **Pólya's Smooth-Number Gap Theorem (`Erdos240.erdos_240.variants.finite`)**:
Assuming `AbcStatement` (`lsernau/abc-lean@6b1a33c1`), for every finite nonempty set `P` of primes,
the gaps `a P (i + 1) - a P i` between consecutive `P`-smooth numbers tend to infinity. -/
theorem erdos_240_variants_finite (hAbc : AbcStatement)
    {P : Set ℕ} (hP : P.Finite) (hne : P.Nonempty) (hpr : P ⊆ {p : ℕ | p.Prime}) :
    Tendsto (fun i ↦ a P (i + 1) - a P i) atTop atTop := by
  obtain ⟨C, hC_pos, hbound⟩ := smooth_gap_power_lower_bound hAbc hP hne hpr
  have ha_tendsto : Tendsto (a P) atTop atTop :=
    (Nat.nth_strictMono (composedOf_infinite hne hpr)).tendsto_atTop
  rw [Filter.tendsto_atTop_atTop] at ha_tendsto ⊢
  intro B
  let M : ℕ := Nat.ceil (C * (B : ℝ) ^ ((3 : ℝ) / 2)) + 1
  obtain ⟨N, hN⟩ := ha_tendsto M
  refine ⟨N, fun i hi => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : ((a P (i + 1) - a P i : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ (B : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) (by norm_num)
  have h2 : (a P i : ℝ) ≤ C * (B : ℝ) ^ ((3 : ℝ) / 2) :=
    (hbound i).trans (mul_le_mul_of_nonneg_left h1 hC_pos.le)
  have h3 : (M : ℝ) ≤ (a P i : ℝ) := by exact_mod_cast hN i hi
  have h4 : C * (B : ℝ) ^ ((3 : ℝ) / 2) < (M : ℝ) := by
    have hc : C * (B : ℝ) ^ ((3 : ℝ) / 2) ≤ (Nat.ceil (C * (B : ℝ) ^ ((3 : ℝ) / 2)) : ℝ) :=
      Nat.le_ceil _
    have hm : (Nat.ceil (C * (B : ℝ) ^ ((3 : ℝ) / 2)) : ℝ) + 1 = (M : ℝ) := by
      simp [M]
    linarith
  linarith

end Erdos240SmoothGaps
end
