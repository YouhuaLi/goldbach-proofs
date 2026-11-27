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

def firstMass (x n : ℕ) : ℝ := ∑ p ∈ original x n, Real.log (p:ℕ)

theorem original_subset_box {x n : ℕ} (hx : 2^69 ≤ x) (hn : n ∈ block x) :
    original x n ⊆ box x n := by
  intro p hp
  obtain ⟨hf,hx',_,hpow⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hf,hx',cutoff hx (mem_Ioc.mp hn).2 hpow⟩

theorem full_le_first_extra (x n : ℕ) : full x n ≤ firstMass x n + extra x n := by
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
  exact add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))

theorem first_le_distinct {x n : ℕ} (hx : 2^69 ≤ x) (hn : n ∈ block x) :
    firstMass x n ≤ distinctMass x n :=
  sum_le_sum_of_subset_of_nonneg (original_subset_box hx hn) (fun p _ _ => Real.log_natCast_nonneg p)

theorem once_plus_extra {x n : ℕ} (hx : 2^69 ≤ x) (hn : n ∈ block x) :
    full x n ≤ distinctMass x n + extra x n :=
  (full_le_first_extra x n).trans (add_le_add (first_le_distinct hx hn) le_rfl)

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

private theorem transfer_rows {x : ℕ} (hx : 2^69 ≤ x) (row : ℕ → ℝ)
    (hrow : ∀ n ∈ block x, 0 ≤ row n ∧ row n ≤ distinctMass x n ∧ full x n ≤ row n + extra x n) :
    (∑ n ∈ block x, full x n) ≤
      (∑ n ∈ block x, profile ((n:ℝ)/x)*row n) + (6*width x+3)*Real.log x := by
  have hx5 : 5 ≤ x := by omega
  have term (n : ℕ) (hn : n ∈ block x) : row n ≤
      profile ((n:ℝ)/x)*row n + (if n ∈ edges x then 3*Real.log x else 0) := by
    by_cases he : n ∈ edges x
    · rw [ite_eq_left he]
      have hd : 0 ≤ row n := (hrow n hn).1
      linarith only [(hrow n hn).2.1.trans (log_mass_le hx5 (mem_Ioc.mp hn).2),mul_nonneg (profile_bounds ((n:ℝ)/x)).1 hd]
    · rw [ite_eq_right he,plateau (by omega) hn he,one_mul,add_zero]
  have L := sum_le_sum (s:=block x) (fun n hn => (hrow n hn).2.2)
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
  change _ ≤ (∑ n ∈ block x, profile ((n:ℝ)/x)*row n) + _
  push_cast at E ⊢
  linarith only [L,D,hR,E]


theorem transfer {x : ℕ} (hx : 2^69 ≤ x) :
    (∑ n ∈ block x, full x n) ≤ smoothMass x + (6*width x+3)*Real.log x := by
  apply transfer_rows hx
  intro n hn
  exact ⟨sum_nonneg (fun p _ => Real.log_natCast_nonneg p),le_rfl,once_plus_extra hx hn⟩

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

private theorem short_box (x : ℕ) :
    (∑ n ∈ block x, ∑ p ∈ (box x n).filter (· ≤ 4*x), Real.log (p:ℕ)) ≤ 8*Real.log 4*x := by
  classical
  let F := fun n => (box x n).filter (· ≤ 4*x)
  let U := (block x).biUnion F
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
  exact bound

/-- Removing the lowest dyadic primes costs only a constant times x. -/
theorem trim (x : ℕ) : smoothMass x ≤ trimmedMass x + 8*Real.log 4*x := by
  classical
  let F := fun n => (box x n).filter (· ≤ 4*x)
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
  exact split.trans (add_le_add le_rfl (short_box x))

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

open scoped ContDiff

/-- A single smooth window supplies all the dyadic weights in Pascadi, §6.3. -/
def sieveWindow (t : ℝ) : ℝ :=
  Real.smoothTransition (t-1) - Real.smoothTransition (t/2-1)

theorem sieveWindow_zero {t : ℝ} (ht : t ≤ 1 ∨ 4 ≤ t) : sieveWindow t = 0 := by
  unfold sieveWindow
  rcases ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t-1 ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : t/2-1 ≤ 0), sub_self]
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t/2-1), sub_self]

theorem sieveWindow_nonneg (t : ℝ) : 0 ≤ sieveWindow t := by
  by_cases h : t ≤ 1
  · rw [sieveWindow_zero (Or.inl h)]
  · exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem sieveWindow_derivatives (k : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv k sieveWindow t| ≤ C := by
  have hc : HasCompactSupport sieveWindow := by
    refine HasCompactSupport.intro (isCompact_Icc (a:=(1:ℝ)) (b:=4)) fun t ht => ?_
    apply sieveWindow_zero
    by_contra! H
    exact ht ⟨H.1.le,H.2.le⟩
  have hs : ContDiff ℝ ∞ sieveWindow := by unfold sieveWindow; fun_prop
  obtain ⟨C,_,hC⟩ := hc.exists_bound_iteratedFDeriv hs k
  exact ⟨C,fun t => by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
                         using hC k le_rfl t⟩


private theorem rescale_derivatives {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (h : ∃ C : ℝ, ∀ t, |iteratedDeriv k f t| ≤ C) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ t, |iteratedDeriv k (fun y => f (y/R)) t| ≤ C/R^k := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun R hR t => ?_⟩
  have he : (fun y : ℝ => f (y/R)) = fun y => f (R⁻¹*y) := by
    funext y
    rw [div_eq_inv_mul]
  rw [he, iteratedDeriv_comp_const_mul hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (R⁻¹)^k)]
  calc _ ≤ (R⁻¹)^k*C := mul_le_mul_of_nonneg_left (hC _) (by positivity)
       _ = _ := by rw [inv_pow, div_eq_mul_inv, mul_comm]

/-- Derivative bounds at the scales of both the integer and prime windows. -/
theorem scaled_windows (k : ℕ) :
    (∃ C : ℝ, ∀ x : ℝ, 0 < x → ∀ t, |iteratedDeriv k (fun y => profile (y/x)) t| ≤ C/x^k) ∧
    (∃ C : ℝ, ∀ P : ℝ, 0 < P → ∀ t, |iteratedDeriv k (fun y => sieveWindow (y/P)) t| ≤ C/P^k) := by
  constructor
  · apply rescale_derivatives (profile_smooth k)
    have hc : HasCompactSupport profile := by
      refine HasCompactSupport.intro (isCompact_Icc (a:=(1:ℝ)) (b:=2)) fun t ht => ?_
      apply profile_zero
      by_contra! h
      exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
    have hs : ContDiff ℝ ∞ profile := by unfold profile; fun_prop
    obtain ⟨C,_,hC⟩ := hc.exists_bound_iteratedFDeriv hs k
    exact ⟨C,fun t => by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
                           using hC k le_rfl t⟩
  · exact rescale_derivatives (by unfold sieveWindow; fun_prop) (sieveWindow_derivatives k)

def scale (x j : ℕ) := 2^j*x
def scaleCount (x : ℕ) := Nat.log 64 x + 1

private theorem scale_pow (x j : ℕ) : (scale x j)^6 = 64^j*x^6 := by
  unfold scale
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 6, pow_mul]
  rfl

theorem scale_in_range {x j : ℕ} (hx : 0 < x) :
    j < scaleCount x ↔ (scale x j)^6 ≤ x^7 := by
  rw [scale_pow, show x^7 = x*x^6 by ring, mul_le_mul_iff_left₀ (by positivity : 0 < x^6)]
  exact Nat.lt_succ_iff.trans (Nat.le_log_iff_pow_le (by decide : 1 < 64) hx.ne')

private theorem window_sum (x p J : ℕ) :
    (∑ j ∈ range J, sieveWindow ((p:ℝ)/scale x j)) =
      Real.smoothTransition ((p:ℝ)/x-1) -
        Real.smoothTransition ((p:ℝ)/scale x J-1) := by
  induction J with
  | zero => simp [scale]
  | succ j h =>
    rw [sum_range_succ, h]
    have hnext : (p:ℝ)/scale x (j+1) = (p:ℝ)/scale x j/2 := by
      simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      rw [div_div]
      ring_nf
    rw [hnext]
    unfold sieveWindow
    ring

theorem partition_prime {x p : ℕ} (hx : 0 < x) (hlo : 4*x < p) (hhi : p^6 ≤ x^7) :
    (∑ j ∈ range (scaleCount x), sieveWindow ((p:ℝ)/scale x j)) = 1 := by
  have hlast : x^7 < (scale x (scaleCount x))^6 :=
    lt_of_not_ge (fun h => (lt_irrefl _ <| (scale_in_range hx).mpr h))
  have htop : p ≤ scale x (scaleCount x) := by
    by_contra! h
    exact (hlast.trans_le (Nat.pow_le_pow_left h.le 6)).not_ge hhi
  have hpos : 0 < (scale x (scaleCount x):ℝ) := by
    have H : 0 < scale x (scaleCount x) := Nat.mul_pos (by positivity) hx
    exact_mod_cast H
  have upper : (p:ℝ)/scale x (scaleCount x) ≤ 1 :=
    (div_le_one hpos).mpr (by exact_mod_cast htop)
  have lower : (2:ℝ) ≤ (p:ℝ)/x :=
    (le_div_iff₀ (show 0 < (x:ℝ) by exact_mod_cast hx)).mpr (by exact_mod_cast (show 2*x ≤ p by omega))
  rw [window_sum, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

def divisorMass (x d : ℕ) : ℝ :=
  ∑ n ∈ block x, if d ∣ n^2+1 then profile ((n:ℝ)/x) else 0


/-- The row count is precisely the integer congruence sum in the sieve papers. -/
theorem divisorMass_eq_integer_sum {x : ℕ} (hx : 0 < x) (d : ℕ) :
    divisorMass x d = ∑' n : ℤ,
      if (d:ℤ) ∣ n^2+1 then profile ((n:ℝ)/x) else 0 := by
  classical
  let emb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hxR : 0 < (x:ℝ) := by exact_mod_cast hx
  rw [tsum_eq_sum (s:=(block x).map emb)]
  · rw [sum_map]
    apply sum_congr rfl
    intro n hn
    have hcast : ((n^2+1:ℕ):ℤ) = (n:ℤ)^2+1 := by push_cast; rfl
    have hd : (d:ℤ) ∣ (n:ℤ)^2+1 ↔ d ∣ n^2+1 := calc
      _ ↔ ((d:ℤ) ∣ ((n^2+1:ℕ):ℤ)) := by rw [hcast]
      _ ↔ _ := Int.natCast_dvd_natCast
    change (if d ∣ n^2+1 then profile ((n:ℝ)/x) else 0) =
      if (d:ℤ) ∣ (n:ℤ)^2+1 then profile (((n:ℤ):ℝ)/x) else 0
    simp only [hd, Int.cast_natCast]
  · intro i hi
    have hout : i ≤ (x:ℤ) ∨ 2*(x:ℤ) < i := by
      by_contra! h
      have hi0 : 0 ≤ i := by omega
      have he : (i.toNat:ℤ) = i := Int.toNat_of_nonneg hi0
      apply hi
      exact mem_map.mpr ⟨i.toNat, mem_Ioc.mpr ⟨by omega, by omega⟩, he⟩
    have hz : profile ((i:ℝ)/x) = 0 := by
      apply profile_zero
      rcases hout with hl|hr
      · have h : (i:ℝ)/x ≤ 1 := (div_le_one hxR).mpr (by exact_mod_cast hl)
        exact Or.inl (by linarith)
      · have h : (2:ℝ) ≤ (i:ℝ)/x := (le_div_iff₀ hxR).mpr (by exact_mod_cast hr.le)
        exact Or.inr (by linarith)
    simp [hz]

def sieveWeight (P m : ℕ) := sieveWindow ((m:ℝ)/P)*Real.log (m:ℕ)

def primeBlock (x P : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE (4*P), sieveWeight P p * divisorMass x p

private theorem weight_zero {P m : ℕ} (hP : 0 < P) (hm : 4*P ≤ m) :
    sieveWeight P m = 0 := by
  have H : (4:ℝ) ≤ (m:ℝ)/P :=
    (le_div_iff₀ (show 0 < (P:ℝ) by exact_mod_cast hP)).mpr (by exact_mod_cast hm)
  simp only [sieveWeight, sieveWindow_zero (Or.inr H), zero_mul]

private theorem primeBlock_rows (x P : ℕ) (hP : 0 < P) :
    primeBlock x P = ∑ n ∈ block x, profile ((n:ℝ)/x) *
      ∑ p ∈ (n^2+1).primeFactors, sieveWeight P p := by
  classical
  unfold primeBlock divisorMass
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hfac : ((Nat.primesLE (4*P)).filter fun p => p ∣ n^2+1) =
      (n^2+1).primeFactors.filter (· ≤ 4*P) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    have hn0 : n^2+1 ≠ 0 := by omega
    tauto
  calc _ = ∑ p ∈ (Nat.primesLE (4*P)).filter (fun p => p ∣ n^2+1),
              profile ((n:ℝ)/x)*sieveWeight P p := by
             rw [sum_filter]
             apply sum_congr rfl
             intro p hp
             split <;> simp [mul_comm]
       _ = _ := by
             rw [hfac]
             apply sum_subset (filter_subset ..)
             intro p hp hnot
             have h : 4*P ≤ p := by
               by_contra! H
               exact hnot (mem_filter.mpr ⟨hp,H.le⟩)
             simp [weight_zero hP h]

/-- Only scales with P^6 ≤ x^7 are present, including when the last scale
is exactly at the endpoint. The sieve sums on the right have no prime cutoff. -/
theorem trimmed_le_primeBlocks {x : ℕ} (hx : 0 < x) :
    trimmedMass x ≤ ∑ j ∈ range (scaleCount x), primeBlock x (scale x j) := by
  classical
  have hpos (j : ℕ) : 0 < scale x j := Nat.mul_pos (by positivity) hx
  simp_rw [primeBlock_rows x _ (hpos _)]
  rw [sum_comm]
  unfold trimmedMass
  refine sum_le_sum fun n hn => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (profile_bounds _).1
  rw [sum_comm]
  let s := (box x n).filter (4*x < ·)
  have hsub : s ⊆ (n^2+1).primeFactors := (filter_subset ..).trans (filter_subset ..)
  calc _ = ∑ p ∈ s, ∑ j ∈ range (scaleCount x), sieveWeight (scale x j) p := by
           apply sum_congr rfl
           intro p hp
           obtain ⟨hbox,hlo⟩ := mem_filter.mp hp
           have hhi := (mem_filter.mp hbox).2.2
           simp only [sieveWeight, ← sum_mul, partition_prime hx hlo hhi, one_mul]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
         sum_nonneg fun j _ => mul_nonneg (sieveWindow_nonneg _) (Real.log_natCast_nonneg _))

/-- The cofactor 1 survives every sieve level. -/
abbrev roughHit (u z m : ℕ) : Prop :=
  u ∣ m ∧ (m/u = 1 ∨ z ≤ (m/u).minFac)

def siftedSum (P u z : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Ioc 0 (4*P), if roughHit u z m then W m else 0

private theorem child_iff {u q m : ℕ} (hu : 0 < u) (hq : q.Prime) :
    roughHit (u*q) q m ↔ u ∣ m ∧ m/u ≠ 1 ∧ (m/u).minFac = q := by
  constructor
  · rintro ⟨⟨k,rfl⟩,h⟩
    rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hu hq.pos)] at h
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hu]
    have hd : q ∣ q*k := dvd_mul_right _ _
    have hn : q*k ≠ 1 := fun he => hq.not_dvd_one (he ▸ hd)
    have hr : q*k = 1 ∨ q ≤ (q*k).minFac := Nat.le_minFac.mpr (by
      intro r hr hdiv
      rcases hr.dvd_mul.mp hdiv with hq'|hk
      · exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp hq').ge
      · exact Nat.le_minFac.mp h r hr hk)
    exact ⟨dvd_mul_right _ _, hn, (Nat.minFac_le_of_dvd hq.two_le hd).antisymm (hr.resolve_left hn)⟩
  · rintro ⟨⟨k,rfl⟩,hn,hmin⟩
    rw [Nat.mul_div_cancel_left _ hu] at hn hmin
    have hd : q ∣ k := hmin ▸ Nat.minFac_dvd k
    obtain ⟨a,rfl⟩ := hd
    rw [← Nat.mul_assoc]
    refine ⟨dvd_mul_right _ _,?_⟩
    rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hu hq.pos)]
    apply Nat.le_minFac.mpr
    intro r hr hra
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hr.two_le (dvd_mul_of_dvd_right hra _)

/-- Finite Buchstab identity. The new level q allows a repeated least prime. -/
theorem buchstab (P u z Z : ℕ) (hu : 0 < u) (hz : z ≤ Z) (W : ℕ → ℝ) :
    siftedSum P u z W = siftedSum P u Z W +
      ∑ q ∈ (Ico z Z).filter Nat.Prime, siftedSum P (u*q) q W := by
  classical
  let Q := (Ico z Z).filter Nat.Prime
  have children (m : ℕ) :
      (∑ q ∈ Q, if roughHit (u*q) q m then W m else 0) =
        if u ∣ m ∧ m/u ≠ 1 ∧ (m/u).minFac ∈ Q then W m else 0 := by
    by_cases hm : u ∣ m ∧ m/u ≠ 1
    · calc _ = ∑ q ∈ Q, if (m/u).minFac = q then W m else 0 := by
                  refine sum_congr rfl fun q hq => ?_
                  have H := child_iff (m:=m) hu (mem_filter.mp hq).2
                  have heq : roughHit (u*q) q m ↔ (m/u).minFac = q :=
                    ⟨fun h => (H.mp h).2.2, fun h => H.mpr ⟨hm.1,hm.2,h⟩⟩
                  simp only [heq]
           _ = _ := by simp [hm.1,hm.2]
    · have nope (q) (hq : q ∈ Q) : ¬roughHit (u*q) q m := fun h =>
        hm ⟨((child_iff hu (mem_filter.mp hq).2).mp h).1,
            ((child_iff hu (mem_filter.mp hq).2).mp h).2.1⟩
      rw [sum_eq_zero (fun q hq => ite_eq_right (nope q hq)), ite_eq_right (fun h => hm ⟨h.1,h.2.1⟩)]
  change _ = _ + ∑ q ∈ Q, _
  unfold siftedSum
  rw [sum_comm (s:=Q), ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [children]
  by_cases hd : u ∣ m
  · by_cases h1 : m/u = 1
    · simp [roughHit,hd,h1]
    · have hp := Nat.minFac_prime h1
      by_cases hZ : Z ≤ (m/u).minFac
      · simp [roughHit,hd,h1,Q,hZ,hz.trans hZ,not_lt_of_ge hZ]
      · have hlt := lt_of_not_ge hZ
        by_cases hlow : z ≤ (m/u).minFac <;> simp [roughHit,hd,h1,Q,hZ,hlt,hlow,hp]
  · simp [roughHit,hd]

def blockWeight (x P m : ℕ) : ℝ := sieveWeight P m * divisorMass x m

/-- Sieving beyond the square root of the support leaves the prime sum. -/
theorem terminal_sieve (x P : ℕ) (hP : 4 ≤ P) :
    siftedSum P 1 (Nat.sqrt (4*P)+1) (blockWeight x P) = primeBlock x P := by
  classical
  have hpos : 0 < P := by omega
  have hcut : Nat.sqrt (4*P) ≤ P := by
    have h := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right P hP)
    simpa only [Nat.sqrt_eq] using h
  have hs : (Ioc 0 (4*P)).filter Nat.Prime = Nat.primesLE (4*P) := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  unfold siftedSum primeBlock
  rw [← hs, sum_filter]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hmpos, hmax⟩ := mem_Ioc.mp hm
  by_cases hmP : m ≤ P
  · have H : (m:ℝ)/P ≤ 1 := (div_le_one (show 0 < (P:ℝ) by exact_mod_cast hpos)).mpr (by exact_mod_cast hmP)
    simp [blockWeight,sieveWeight,sieveWindow_zero (Or.inl H)]
  · have hm1 : m ≠ 1 := by omega
    have hiff : roughHit 1 (Nat.sqrt (4*P)+1) m ↔ m.Prime := by
      simp only [roughHit,one_dvd,true_and,Nat.div_one,hm1,false_or]
      constructor
      · intro h
        by_contra hn
        have hsq := (Nat.minFac_sq_le_self hmpos hn).trans hmax
        have hl : m.minFac ≤ Nat.sqrt (4*P) := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
        omega
      · intro hp
        rw [hp.minFac_eq]
        omega
    simp only [hiff, blockWeight]

theorem primeBlock_buchstab (x P z : ℕ) (hP : 4 ≤ P) (hz : z ≤ Nat.sqrt (4*P)+1) :
    primeBlock x P = siftedSum P 1 z (blockWeight x P) -
      ∑ q ∈ (Ico z (Nat.sqrt (4*P)+1)).filter Nat.Prime,
        siftedSum P q q (blockWeight x P) := by
  have H := buchstab P 1 z (Nat.sqrt (4*P)+1) (by decide) hz (blockWeight x P)
  rw [terminal_sieve x P hP] at H
  simp only [one_mul] at H
  linarith only [H]

/-- Merikoski, On the largest prime factor of n²+1, §§2.4.2–2.4.3:
the published ranges meet at 249/224 and extend to 182/157 (DOI 10.4171/JEMS/1216). -/
def merikoskiScales (x : ℕ) :=
  (range (scaleCount x)).filter fun j => (scale x j)^157 ≤ x^182

private theorem moving_merikoski {x n p : ℕ} (hx : 2^125 ≤ x)
    (hn : n ≤ 2*x) (hp : p^20 ≤ n^23) : p^157 ≤ x^182 := by
  have coeff (a b : ℕ) (hab : a ≤ 125*b) : (2:ℕ)^a ≤ x^b := calc
    _ ≤ 2^(125*b) := Nat.pow_le_pow_right (by decide) hab
    _ = (2^125)^b := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left hx b
  have stretch (k : ℕ) : n^k ≤ 2^k*x^k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hn k
  have absorb (a b r : ℕ) (hab : a*b ≤ 125*r) : (n^a)^b ≤ x^(r+a*b) := calc
    _ = n^(a*b) := (pow_mul n a b).symm
    _ ≤ 2^(a*b)*x^(a*b) := stretch _
    _ ≤ x^r*x^(a*b) := Nat.mul_le_mul_right _ (coeff _ _ hab)
    _ = _ := (pow_add ..).symm
  have hprod := (Nat.pow_le_pow_left hp 157).trans (absorb 23 157 29 (by decide))
  have hpowers : (p^157)^20 = (p^20)^157 := by rw [← pow_mul, ← pow_mul]
  have xpowers := (pow_mul x 182 20).symm.trans
    (congrArg (fun k : ℕ => x^k) (by decide : 182*20 = 29+23*157))
  have H : (p^157)^20 ≤ (x^182)^20 := hpowers.trans_le (hprod.trans_eq xpowers.symm)
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : 20 ≠ 0)).not_ge H

private theorem merikoski_partition {x n p : ℕ} (hx : 2^125 ≤ x) (hn : n ∈ block x)
    (hp : p ∈ original x n) (hlo : 4*x < p) :
    (∑ j ∈ merikoskiScales x, sieveWindow ((p:ℝ)/scale x j)) = 1 := by
  obtain ⟨_,_,_,hp20⟩ := mem_filter.mp hp
  have hx69 : 2^69 ≤ x := (Nat.pow_le_pow_right (by decide) (by decide : 69 ≤ 125)).trans hx
  have hx0 : 0 < x := (Nat.pow_pos (by decide : 0 < 2)).trans_le hx
  have hhi := moving_merikoski hx (mem_Ioc.mp hn).2 hp20
  rw [← partition_prime hx0 hlo (cutoff hx69 (mem_Ioc.mp hn).2 hp20)]
  apply sum_subset (filter_subset ..)
  intro j hj hnot
  have hP : x^182 < (scale x j)^157 := lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨hj,h⟩))
  have hpP : p ≤ scale x j := by
    by_contra! h
    exact (hP.trans_le (Nat.pow_le_pow_left h.le _)).not_ge hhi
  have hp0 : 0 < scale x j := Nat.mul_pos (by positivity) hx0
  exact sieveWindow_zero (Or.inl ((div_le_one (by exact_mod_cast hp0)).mpr (by exact_mod_cast hpP)))

/-- The sharper scale cutoff is taken before enlarging the set of prime factors. -/
theorem transfer_merikoski {x : ℕ} (hx : 2^125 ≤ x) :
    (∑ n ∈ block x, full x n) ≤ (∑ j ∈ merikoskiScales x, primeBlock x (scale x j)) +
      8*Real.log 4*x + (6*width x+3)*Real.log x := by
  classical
  have hx69 : 2^69 ≤ x := (Nat.pow_le_pow_right (by decide) (by decide : 69 ≤ 125)).trans hx
  have hx0 : 0 < x := (Nat.pow_pos (by decide : 0 < 2)).trans_le hx
  have hpos (j : ℕ) : 0 < scale x j := Nat.mul_pos (by positivity) hx0
  let low := fun n => (box x n).filter (· ≤ 4*x)
  let J := merikoskiScales x
  let K := fun p : ℕ => ∑ j ∈ J, sieveWeight (scale x j) p
  have hK (p : ℕ) : 0 ≤ K p :=
    sum_nonneg fun j _ => mul_nonneg (sieveWindow_nonneg _) (Real.log_natCast_nonneg _)
  have row (n : ℕ) (hn : n ∈ block x) :
      firstMass x n ≤ (∑ p ∈ (n^2+1).primeFactors, K p) + ∑ p ∈ low n, Real.log (p:ℕ) := by
    calc _ ≤ ∑ p ∈ original x n, (K p + if p ≤ 4*x then Real.log (p:ℕ) else 0) := by
           refine sum_le_sum fun p hp => ?_
           by_cases hl : p ≤ 4*x
           · simp only [ite_eq_left hl]
             linarith only [hK p]
           · have H := merikoski_partition hx hn hp (lt_of_not_ge hl)
             simp only [K,J,sieveWeight,← sum_mul,H,one_mul,ite_eq_right hl,add_zero,le_refl]
         _ ≤ _ := by
           rw [sum_add_distrib, ← sum_filter]
           apply add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => hK p))
           apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => Real.log_natCast_nonneg p)
           intro p hp
           exact mem_filter.mpr ⟨original_subset_box hx69 hn (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hsum : (∑ n ∈ block x, profile ((n:ℝ)/x)*firstMass x n) ≤
      (∑ j ∈ J, primeBlock x (scale x j)) + ∑ n ∈ block x, ∑ p ∈ low n, Real.log (p:ℕ) := by
    simp_rw [primeBlock_rows x _ (hpos _)]
    rw [sum_comm (s:=J), ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    rw [← mul_sum, sum_comm (s:=J)]
    have h := mul_le_mul_of_nonneg_left (row n hn) (profile_bounds ((n:ℝ)/x)).1
    rw [mul_add] at h
    apply h.trans
    refine add_le_add le_rfl ?_
    exact (mul_le_mul_of_nonneg_right (profile_bounds _).2
      (sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans_eq (one_mul _)
  have ht := transfer_rows hx69 (firstMass x) (fun n hn =>
    ⟨sum_nonneg (fun p _ => Real.log_natCast_nonneg p),first_le_distinct hx69 hn,full_le_first_extra x n⟩)
  exact ht.trans (add_le_add (hsum.trans (add_le_add le_rfl (short_box x))) le_rfl)

def lowerBlocks (x : ℕ) : ℝ :=
  ∑ j ∈ (merikoskiScales x).filter (fun j => (scale x j)^224 < x^249), primeBlock x (scale x j)

def upperBlocks (x : ℕ) : ℝ :=
  ∑ j ∈ (merikoskiScales x).filter (fun j => ¬ (scale x j)^224 < x^249), primeBlock x (scale x j)

theorem merikoski_budget :
    (25/224:ℝ) + 1745/100000 + 11478/100000 < 244/1000 ∧
    (182/157:ℝ) - 249/224 + 93754/1000000 + 57/10000 < 148/1000 := by norm_num


open MeasureTheory

/-- Continuous mass X of the smoothing used in the two published estimates. -/
def mainMass (x : ℕ) : ℝ := x * ∫ t : ℝ, profile t

theorem mainMass_le (x : ℕ) : mainMass x ≤ x := by
  have hs : ∀ t : ℝ, t ∉ Set.Icc (1:ℝ) 2 → profile t = 0 := by
    intro t ht
    apply profile_zero
    by_contra! h
    exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have hc := (profile_smooth 1).continuous
  have h : (∫ t : ℝ, profile t) ≤ 1 := calc
    _ = ∫ t in Set.Icc (1:ℝ) 2, profile t := (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm
    _ ≤ ∫ _t in Set.Icc (1:ℝ) 2, (1:ℝ) :=
      setIntegral_mono_on hc.integrableOn_Icc continuous_const.integrableOn_Icc
        measurableSet_Icc (fun t _ => (profile_bounds t).2)
    _ = _ := by norm_num [setIntegral_const, Real.volume_real_Icc]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x)).trans_eq (mul_one _)

/-- An upper bound with an arbitrarily small error in its coefficient. -/
def asymptoticRange (mass : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x ≥ N, mass x ≤ (c+ε)*mainMass x*Real.log x

private theorem round_range {mass : ℕ → ℝ} {c b : ℝ} (hab : c < b) (hb : 0 ≤ b)
    (h : asymptoticRange mass c) : ∃ N : ℕ, ∀ x ≥ N, mass x ≤ b*x*Real.log x := by
  obtain ⟨N,hN⟩ := h (b-c) (sub_pos.mpr hab)
  refine ⟨N,fun x hx => ?_⟩
  have H := hN x hx
  rw [show c+(b-c)=b by ring] at H
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mainMass_le x) hb)
    (Real.log_natCast_nonneg x))

/-- Two eventual sieve estimates on the exact dyadic ranges suffice. -/
theorem of_merikoski_ranges
    (hlo : asymptoticRange lowerBlocks (25/224 + 1745/100000 + 11478/100000))
    (hhi : asymptoticRange upperBlocks (182/157 - 249/224 + 93754/1000000 + 57/10000)) :
    let w := fun n p : ℕ => ((n^2+1).factorization p : ℝ)*Real.log (p:ℝ)
    let _middle := fun x : ℕ => ∑ n ∈ Ioc x (2*x), ∑ p ∈ (n^2+1).primeFactors.filter
      (fun p => x < p ∧ p^100000 ≤ n^132301), w n p
    let band := fun (x : ℕ) (first : Bool) => ∑ n ∈ Ioc x (2*x),
      ∑ p ∈ (n^2+1).primeFactors.filter
        (fun p => x < p ∧ p^100000 ≤ n^132301 ∧ (if first then p^20 ≤ n^23 else n^23 < p^20)), w n p
    ∃ X : ℕ, ∀ x ≥ X, band x true ≤ (46/100:ℝ)*x*Real.log x := by
  obtain ⟨L,hL⟩ := round_range merikoski_budget.1 (by norm_num) hlo
  obtain ⟨U,hU⟩ := round_range merikoski_budget.2 (by norm_num) hhi
  obtain ⟨Y,hY⟩ := exists_nat_ge (Real.exp (8000*Real.log 4))
  refine ⟨max (max L U) (max (2^125) (Y+1)),?_⟩
  intro x hx
  have hLX := (le_max_left L U).trans ((le_max_left ..).trans hx)
  have hUX := (le_max_right L U).trans ((le_max_left ..).trans hx)
  have hbig : 2^125 ≤ x := (le_max_left ..).trans ((le_max_right ..).trans hx)
  have hyx : Y+1 ≤ x := (le_max_right ..).trans ((le_max_right ..).trans hx)
  have hpos : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlog : 8000*Real.log 4 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hpos).mpr (hY.trans (by exact_mod_cast (show Y ≤ x by omega)))
  have hshort := mul_le_mul_of_nonneg_right hlog (show 0 ≤ (x:ℝ) from hpos.le)
  have hw : 100*width x ≤ x+100 := by unfold width; omega
  have hedge : (6*(width x:ℝ)+3) ≤ (67/1000:ℝ)*x := by
    have h : 1000*(6*width x+3) ≤ 67*x := by omega
    have H : 1000*(6*(width x:ℝ)+3) ≤ 67*(x:ℝ) := by exact_mod_cast h
    linarith
  have hsplit : lowerBlocks x + upperBlocks x =
      ∑ j ∈ merikoskiScales x, primeBlock x (scale x j) := by
    unfold lowerBlocks upperBlocks
    exact sum_filter_add_sum_filter_not (merikoskiScales x)
      (fun j => (scale x j)^224 < x^249) (fun j => primeBlock x (scale x j))
  have H := transfer_merikoski hbig
  rw [← hsplit] at H
  change (∑ n ∈ block x, full x n) ≤ _
  nlinarith only [H,hL x hLX,hU x hUX,hshort,
    mul_le_mul_of_nonneg_right hedge (Real.log_natCast_nonneg x)]

end
end QuadraticMidSmallUniform
