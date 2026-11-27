import Mathlib
import Conjectures.QuadraticPrimes.MiddleCoarse
import PEqualNP.Outside.L_quadratic_primes_mid_repeat_block_cost

namespace QuadraticMidSmallUniform

open Finset
noncomputable section

def block (x : ℕ) := Ioc x (2*x)
def width (x : ℕ) := x/100+1
def edges (x : ℕ) := Ioc x (x+width x) ∪ Ioc (2*x-width x) (2*x)

def profile (t : ℝ) := Real.smoothTransition (200*(t-1)-1) *
  Real.smoothTransition (200*(2-t)-1)

theorem profile_smooth (k : ℕ) : ContDiff ℝ k profile := by unfold profile; fun_prop

theorem profile_bounds (t : ℝ) : 0 ≤ profile t ∧ profile t ≤ 1 := by
  unfold profile
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)).trans
      (by simpa only [one_mul] using Real.smoothTransition.le_one (200*(2-t)-1))⟩

theorem profile_zero {t : ℝ} (h : t ≤ 201/200 ∨ 399/200 ≤ t) : profile t = 0 := by
  unfold profile
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (show 200*(t-1)-1 ≤ 0 by linarith),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 200*(2-t)-1 ≤ 0 by linarith),mul_zero]

theorem plateau {x n : ℕ} (hx : 0 < x) (hn : n ∈ block x) (he : n ∉ edges x) :
    profile ((n:ℝ)/x) = 1 := by
  have hw := mem_Ioc.mp hn
  simp only [edges,mem_union,mem_Ioc,not_or] at he
  have hd : x < 100*width x := by unfold width; omega
  have h1 : 101*x ≤ 100*n := by omega
  have h2 : 100*n ≤ 199*x := by omega
  have hxp : 0 < (x:ℝ) := by exact_mod_cast hx
  have h1' : (101:ℝ)*x ≤ 100*n := by exact_mod_cast h1
  have h2' : (100:ℝ)*n ≤ 199*x := by exact_mod_cast h2
  have hlo : (101/100:ℝ) ≤ (n:ℝ)/x := (le_div_iff₀ hxp).mpr (by linarith)
  have hhi : (n:ℝ)/x ≤ (199/100:ℝ) := (div_le_iff₀ hxp).mpr (by linarith)
  unfold profile
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 200*((n:ℝ)/x-1)-1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 200*(2-(n:ℝ)/x)-1 by linarith),one_mul]

def original (x n : ℕ) := (n^2+1).primeFactors.filter fun p =>
  x < p ∧ p^100000 ≤ n^132301 ∧ p^20 ≤ n^23

def box (x n : ℕ) := (n^2+1).primeFactors.filter fun p => x < p ∧ p^6 ≤ x^7
def distinctMass (x n : ℕ) : ℝ := ∑ p ∈ box x n, Real.log (p:ℕ)
def extra (x n : ℕ) : ℝ := ∑ p ∈ (n^2+1).primeFactors.filter (x < ·),
  (((n^2+1).factorization p - 1:ℕ):ℝ)*Real.log (p:ℕ)
def full (x n : ℕ) : ℝ := ∑ p ∈ original x n, ((n^2+1).factorization p:ℝ)*Real.log (p:ℕ)
def smoothMass (x : ℕ) : ℝ := ∑ n ∈ block x, profile ((n:ℝ)/x)*distinctMass x n

/-- Moving endpoints fit into a fixed exponent range for the sieve. -/
theorem cutoff {x n p : ℕ} (hx : 2^69 ≤ x) (hn : n ≤ 2*x) (hp : p^20 ≤ n^23) :
    p^6 ≤ x^7 := by
  have h : (p^6)^10 ≤ (x^7)^10 := calc
    _ = (p^20)^3 := by ring
    _ ≤ (n^23)^3 := Nat.pow_le_pow_left hp 3
    _ = n^69 := by ring
    _ ≤ (2*x)^69 := Nat.pow_le_pow_left hn 69
    _ = 2^69*x^69 := mul_pow ..
    _ ≤ x*x^69 := Nat.mul_le_mul_right _ hx
    _ = _ := by ring
  by_contra! H
  exact (Nat.pow_lt_pow_left H (by decide : 10 ≠ 0)).not_ge h

theorem once_plus_extra {x n : ℕ} (hx : 2^69 ≤ x) (hn : n ∈ block x) :
    full x n ≤ distinctMass x n + extra x n := by
  have hbox : original x n ⊆ box x n := by
    intro p hp
    obtain ⟨hf,hx',_,hpow⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hf,hx',cutoff hx (mem_Ioc.mp hn).2 hpow⟩
  have hsub : original x n ⊆ (n^2+1).primeFactors.filter (x < ·) := by
    intro p hp
    obtain ⟨hf,hx',_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hf,hx'⟩
  let e := fun p : ℕ => (((n^2+1).factorization p - 1:ℕ):ℝ)*Real.log (p:ℕ)
  have eq : full x n = (∑ p ∈ original x n, Real.log (p:ℕ)) + ∑ p ∈ original x n, e p := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have hne : (n^2+1).factorization p ≠ 0 :=
      (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using (mem_filter.mp hp).1))
    have hcast : (((n^2+1).factorization p:ℕ):ℝ) = 1 + (((n^2+1).factorization p-1:ℕ):ℝ) := by
      exact_mod_cast (show (n^2+1).factorization p = 1+((n^2+1).factorization p-1) by omega)
    dsimp [e]
    rw [hcast, add_mul,one_mul]
  rw [eq]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hbox (fun p _ _ => Real.log_natCast_nonneg _))
    (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))

theorem log_mass_le {x n : ℕ} (hx : 5 ≤ x) (hn : n ≤ 2*x) :
    distinctMass x n ≤ 3*Real.log x := by
  have h0 : 0 < n^2+1 := by omega
  have hsum : (∑ p ∈ (n^2+1).primeFactors, Real.log (p:ℕ)) ≤ Real.log ((n^2+1:ℕ):ℝ) := by
    rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),← Nat.cast_prod]
    exact Real.log_le_log (by exact_mod_cast prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
      (by exact_mod_cast Nat.le_of_dvd h0 (Nat.prod_primeFactors_dvd _))
  have hsize : n^2+1 ≤ x^3 := by
    have h1 := Nat.pow_le_pow_left hn 2
    have h2 := Nat.mul_le_mul_right (x^2) hx
    have h3 := Nat.pow_le_pow_left hx 2
    nlinarith only [h1,h2,h3]
  calc _ ≤ ∑ p ∈ (n^2+1).primeFactors, Real.log (p:ℕ) :=
         sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => Real.log_natCast_nonneg _)
       _ ≤ Real.log ((n^2+1:ℕ):ℝ) := hsum
       _ ≤ Real.log ((x:ℝ)^3) := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hsize)
       _ = _ := by simp only [Real.log_pow,Nat.cast_ofNat]

theorem edge_card (x : ℕ) : ((block x).filter fun n => n ∈ edges x).card ≤ 2*width x := by
  have H : (block x).filter (fun n => n ∈ edges x) ⊆ edges x := fun n hn => (mem_filter.mp hn).2
  have A := (card_le_card H).trans (card_union_le ..)
  simp only [Nat.card_Ioc] at A
  omega

theorem transfer {x : ℕ} (hx : 2^69 ≤ x) :
    (∑ n ∈ block x, full x n) ≤ smoothMass x + (6*width x+3)*Real.log x := by
  have hx5 : 5 ≤ x := by omega
  have term (n : ℕ) (hn : n ∈ block x) : distinctMass x n ≤
      profile ((n:ℝ)/x)*distinctMass x n + (if n ∈ edges x then 3*Real.log x else 0) := by
    by_cases he : n ∈ edges x
    · rw [ite_eq_left he]
      have hd : 0 ≤ distinctMass x n := sum_nonneg fun p _ => Real.log_natCast_nonneg _
      linarith only [log_mass_le hx5 (mem_Ioc.mp hn).2,mul_nonneg (profile_bounds ((n:ℝ)/x)).1 hd]
    · rw [ite_eq_right he,plateau (by omega) hn he,one_mul,add_zero]
  have L := sum_le_sum (s:=block x) (fun n hn => once_plus_extra hx hn)
  have D := sum_le_sum (s:=block x) term
  rw [sum_add_distrib] at L D
  have R := PEqualNP.Outside.L_quadratic_primes_mid_repeat_block_cost x (by omega)
  have hR : (∑ n ∈ block x, extra x n) ≤ 3*Real.log x := by
    apply R.trans
    have H : (2*x)^2+1 ≤ x^3 := by
      have h := Nat.mul_le_mul_right (x^2) hx5
      have h' := Nat.pow_le_pow_left hx5 2
      nlinarith only [h,h']
    have z := Real.log_le_log (show 0 < (((2*x)^2+1:ℕ):ℝ) by positivity) (by exact_mod_cast H : (((2*x)^2+1:ℕ):ℝ) ≤ (x:ℝ)^3)
    simpa only [Real.log_pow,Nat.cast_ofNat] using z
  have E : (∑ n ∈ block x, if n ∈ edges x then 3*Real.log (x:ℝ) else 0) ≤ (2*width x:ℕ)*(3*Real.log x) := by
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast edge_card x) (by positivity)
  change _ ≤ (∑ n ∈ block x, profile ((n:ℝ)/x)*distinctMass x n) + _
  push_cast at E ⊢
  linarith only [L,D,hR,E]


def trimmedMass (x : ℕ) : ℝ := ∑ n ∈ block x, profile ((n:ℝ)/x) *
  ∑ p ∈ (box x n).filter (4*x < ·), Real.log (p:ℕ)

private theorem box_mem_fib {x n p : ℕ} (hn : n ∈ block x) (hp : p ∈ box x n) :
    p ∈ QpMiddleCoarse.fib x n := by
  obtain ⟨hf, hxp, hpow⟩ := mem_filter.mp hp
  have hnx := (mem_Ioc.mp hn).1
  have lift (k : ℕ) : p^(6*k) ≤ n^(7*k) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (hpow.trans (Nat.pow_le_pow_left hnx.le 7)) k
  refine mem_filter.mpr ⟨hf, hxp, ?_⟩
  calc p^100000 ≤ p^(6*17000) := pow_le_pow_right' (by omega) (by decide)
       _ ≤ n^(7*17000) := lift 17000
       _ ≤ n^132301 := pow_le_pow_right' (by omega) (by decide)

/-- Removing the lowest dyadic primes costs only a constant times x. -/
theorem trim (x : ℕ) : smoothMass x ≤ trimmedMass x + 8*Real.log 4*x := by
  classical
  let F := fun n => (box x n).filter (· ≤ 4*x)
  let U := (block x).biUnion F
  have split : smoothMass x ≤ trimmedMass x + ∑ n ∈ block x, ∑ p ∈ F n, Real.log (p:ℕ) := by
    unfold smoothMass trimmedMass
    rw [← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hs : distinctMass x n = (∑ p ∈ (box x n).filter (4*x < ·), Real.log (p:ℕ)) +
          ∑ p ∈ F n, Real.log (p:ℕ) := by
      simp only [distinctMass, F, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      by_cases h : 4*x < p
      · simp [h, Nat.not_le_of_gt h]
      · simp [h, Nat.le_of_not_gt h]
    rw [hs, mul_add]
    refine add_le_add le_rfl ?_
    exact (mul_le_mul_of_nonneg_right (profile_bounds _).2
      (sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans_eq (one_mul _)
  have hsupp : U ⊆ Nat.primesLE (4*x) := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hb,hl⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl,(QpMiddleCoarse.mem_fib (box_mem_fib hn hb)).1⟩
  have bound : (∑ n ∈ block x, ∑ p ∈ F n, Real.log (p:ℕ)) ≤ 8*Real.log 4*x := by
    rw [QpMiddleCoarse.swap_sum (fun p : ℕ => Real.log p)]
    calc _ ≤ ∑ p ∈ U, 2*Real.log (p:ℕ) := by
           refine sum_le_sum fun p hp => ?_
           obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
           have hxp := (QpMiddleCoarse.mem_fib (box_mem_fib hn (mem_filter.mp hp).1)).2.2
           have hcard : ((block x).filter (fun n => p ∈ F n)).card ≤ 2 := by
             apply le_trans _ (QpMiddleCoarse.card_fibre_le_two hxp)
             apply card_le_card
             intro m hm
             obtain ⟨hm, hpm⟩ := mem_filter.mp hm
             exact mem_filter.mpr ⟨hm,box_mem_fib hm (mem_filter.mp hpm).1⟩
           rw [nsmul_eq_mul]
           exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_natCast_nonneg p)
         _ ≤ ∑ p ∈ Nat.primesLE (4*x), 2*Real.log (p:ℕ) :=
           sum_le_sum_of_subset_of_nonneg hsupp (fun p _ _ => by positivity)
         _ = 2*Chebyshev.theta (4*x:ℕ) := by rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum]
         _ ≤ _ := by
           have H := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ ((4*x:ℕ):ℝ) by positivity)
           push_cast at H ⊢
           linarith
  exact split.trans (add_le_add le_rfl bound)

/-- The linear lower-end cost fits in the difference between the two budgets. -/
theorem smooth_bound_of_trimmed
    (h : ∃ N : ℕ, ∀ x ≥ N, trimmedMass x ≤ (368/1000:ℝ)*x*Real.log x) :
    ∃ N : ℕ, ∀ x ≥ N, smoothMass x ≤ (37/100:ℝ)*x*Real.log x := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨Y,hY⟩ := exists_nat_ge (Real.exp (4000*Real.log 4))
  refine ⟨max N (Y+1),?_⟩
  intro x hx
  have hyx : Y+1 ≤ x := (le_max_right ..).trans hx
  have hxpos : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hy : (Y:ℝ) ≤ x := by exact_mod_cast (show Y ≤ x by omega)
  have hl : 4000*Real.log 4 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 (hY.trans hy)
  have hcost := mul_le_mul_of_nonneg_right hl (show 0 ≤ (x:ℝ) from Nat.cast_nonneg x)
  have H := hN x ((le_max_left ..).trans hx)
  nlinarith only [trim x, H, hcost]

/-- The rational upper bounds on the first four sieve deficiencies in
Pascadi, Forum of Mathematics, Pi 14 (2026), e8, section 6, fit inside the
trimmed budget (DOI 10.1017/fmp.2026.10025). -/
theorem pascadi_budget :
    (1/6:ℝ) + 2093/100000 + 10528/100000 + 7319/100000 + 163/100000 < 368/1000 := by norm_num

/-- The only analytic premise is the uniform first-power estimate for the
displayed fixed profile and rectangular prime interval. -/
theorem of_smooth_bound (h : ∃ N : ℕ, ∀ x ≥ N, smoothMass x ≤ (37/100:ℝ)*x*Real.log x) :
    let w := fun n p : ℕ => ((n^2+1).factorization p : ℝ)*Real.log (p:ℝ)
    let _middle := fun x : ℕ => ∑ n ∈ Ioc x (2*x), ∑ p ∈ (n^2+1).primeFactors.filter
      (fun p => x < p ∧ p^100000 ≤ n^132301), w n p
    let band := fun (x : ℕ) (first : Bool) => ∑ n ∈ Ioc x (2*x),
      ∑ p ∈ (n^2+1).primeFactors.filter
        (fun p => x < p ∧ p^100000 ≤ n^132301 ∧ (if first then p^20 ≤ n^23 else n^23 < p^20)), w n p
    ∃ X : ℕ, ∀ x ≥ X, band x true ≤ (46/100:ℝ)*x*Real.log x := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (2^69),?_⟩
  intro x hx
  have hlarge := (le_max_right N (2^69)).trans hx
  have T := transfer hlarge
  have S := hN x ((le_max_left ..).trans hx)
  have hw : 100*width x ≤ x+100 := by unfold width; omega
  have hx300 : 300 ≤ x := by omega
  have h1 : 100*(6*width x+3) ≤ 9*x := by omega
  have h2 : (6*(width x:ℝ)+3) ≤ (9/100:ℝ)*x := by
    have hh : 100*(6*(width x:ℝ)+3) ≤ 9*(x:ℝ) := by exact_mod_cast h1
    linarith
  change (∑ n ∈ block x, full x n) ≤ _
  nlinarith only [T,S,mul_le_mul_of_nonneg_right h2 (Real.log_natCast_nonneg x)]

end
end QuadraticMidSmallUniform
