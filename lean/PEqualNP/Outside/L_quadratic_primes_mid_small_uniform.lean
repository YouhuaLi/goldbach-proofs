import Mathlib
import PEqualNP.Outside.L_quadratic_primes_levent_root_card_splitting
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


/- The analytic inputs follow Merikoski, On the largest prime factor of n²+1,
DOI 10.4171/JEMS/1216, §§2.1, 2.4 and 3. The local root count is the
verified community root-card-splitting theorem. The progression prime
number theorem and Schwartz Poisson summation are from Mathlib. -/

/-- Merikoski's comparison sequence B has local density rho(d)/d. -/
def rootResidues (d : ℕ) := (range d).filter fun r => d ∣ r^2+1

private theorem root_card_le_two {p : ℕ} (hp : p.Prime) : (rootResidues p).card ≤ 2 := by
  have H := PEqualNP.Outside.L_quadratic_primes_levent_root_card_splitting p hp
  change (rootResidues p).card = _ at H
  rw [H]
  split_ifs <;> decide

private theorem sieveWindow_le_one (t : ℝ) : sieveWindow t ≤ 1 := by
  unfold sieveWindow
  linarith only [Real.smoothTransition.le_one (t-1), Real.smoothTransition.nonneg (t/2-1)]

def modelAtom (p : ℕ) : ℝ := (rootResidues p).card * Real.log (p:ℕ) / p

def modelBlock (x P : ℕ) : ℝ := mainMass x *
  ∑ p ∈ Nat.primesLE (4*P), sieveWindow ((p:ℝ)/P)*modelAtom p

private theorem mainMass_nonneg (x : ℕ) : 0 ≤ mainMass x :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun t => (profile_bounds t).1)

private def splitLog (n : ℕ) : ℝ := if n.Prime ∧ n % 4 = 1 then Real.log (n:ℕ) else 0
private def splitTheta (n : ℕ) := ∑ p ∈ Ioc 0 n, splitLog p

private theorem splitTheta_eventual {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, splitTheta n ≤ (1/2+η)*n := by
  have H := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q:=4) (a:=1) (by decide)
  have ht : Nat.totient 4 = 2 := by decide
  rw [ht] at H
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.mp (H.eventually
    (gt_mem_nhds (show ((2:ℕ):ℝ)⁻¹ < 1/2+η by push_cast; linarith)))
  refine ⟨max 1 ⌈Y⌉₊,?_⟩
  intro n hn
  have hn1 := (le_max_left ..).trans hn
  have hy := Nat.ceil_le.mp ((le_max_right ..).trans hn)
  have h := hY n hy
  rw [Nat.floor_natCast] at h
  have e : (∑ p ∈ (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4]), Real.log (p:ℕ)) =
      splitTheta n := by
    unfold splitTheta splitLog
    rw [sum_filter]
    simp [Nat.ModEq]
  rw [e] at h
  exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp h).le

/-- Uniform Abel bound on a moving interval in the split residue class.
The additive constant is independent of both endpoints. -/
private theorem split_interval {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → a ≤ b →
      (∑ p ∈ Ioc a b, 2*(splitLog p / p)) ≤
        (1+2*η)*(1 + Real.log b - Real.log a) := by
  obtain ⟨N,hN⟩ := splitTheta_eventual hη
  refine ⟨max 1 N,?_⟩
  intro a b ha hab
  let c := 1/2+η
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have ha1 : 1 ≤ a := (le_max_left ..).trans ha
  have hNa : N ≤ a := (le_max_right ..).trans ha
  have key : ∑ p ∈ Ioc a b, splitLog p / p ≤
      splitTheta b/b + c*(Real.log b-Real.log a) := by
    induction b, hab using Nat.le_induction with
    | base =>
      have h0 : 0 ≤ splitTheta a := sum_nonneg fun p _ => by
        unfold splitLog
        split <;> positivity
      simpa using div_nonneg h0 (show 0 ≤ (a:ℝ) from Nat.cast_nonneg a)
    | succ b hb ih =>
      have hbpos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hnext : splitTheta (b+1) = splitTheta b + splitLog (b+1) := by
        unfold splitTheta
        rw [sum_Ioc_succ_top (Nat.zero_le b)]
      have he : ∑ p ∈ Ioc a (b+1), splitLog p/p =
          (∑ p ∈ Ioc a b, splitLog p/p) + splitLog (b+1)/(b+1:ℕ) := by
        rw [sum_Ioc_succ_top hb]
      have hrecip : 1/((b:ℝ)+1) ≤ Real.log ((b:ℝ)+1)-Real.log b := by
        have h := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : 0 < (b:ℝ)+1) hbpos)
        rw [Real.log_div (by positivity) hbpos.ne'] at h
        convert h using 1; field_simp; ring
      have htheta := hN b (hNa.trans hb)
      change splitTheta b ≤ c*b at htheta
      have hdiff : splitTheta b / b - splitTheta b / ((b:ℝ)+1) =
          (splitTheta b / b) / ((b:ℝ)+1) := by field_simp; ring
      have hbound : splitTheta b / b - splitTheta b / ((b:ℝ)+1) ≤
          c*(Real.log ((b:ℝ)+1)-Real.log b) := calc
        _ = _ := hdiff
        _ ≤ c/((b:ℝ)+1) := div_le_div_of_nonneg_right ((div_le_iff₀ hbpos).mpr htheta) (by positivity)
        _ ≤ _ := by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hrecip hc
      rw [he,hnext]
      push_cast
      rw [add_div]
      linarith only [ih,hbound]
  have htop : splitTheta b/b ≤ c := (div_le_iff₀
      (by exact_mod_cast (show 0 < b by omega))).mpr (hN b (hNa.trans hab))
  rw [← mul_sum]
  dsimp [c] at key htop
  nlinarith only [key,htop]

private theorem modelAtom_split {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    modelAtom p = 2*(splitLog p/p) := by
  have H := PEqualNP.Outside.L_quadratic_primes_levent_root_card_splitting p hp
  change (rootResidues p).card = _ at H
  unfold modelAtom splitLog
  by_cases hs : p % 4 = 1 <;> simp [H,hodd.ne',hp,hs,mul_div_assoc]

private theorem modelAtom_nonneg (p : ℕ) : 0 ≤ modelAtom p :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

/-- The overlapping smooth scales cost at most one copy of each prime. -/
private theorem model_cover {x : ℕ} {J : Finset ℕ} (hJ : J ⊆ range (scaleCount x))
    {a b : ℕ} (ha : 2 ≤ a) (hlo : ∀ j ∈ J, a ≤ scale x j)
    (hhi : ∀ j ∈ J, 4*scale x j ≤ b) :
    (∑ j ∈ J, modelBlock x (scale x j)) ≤
      mainMass x * ∑ p ∈ Ioc a b, 2*(splitLog p/p) := by
  classical
  have hxP (j : ℕ) (hj : j ∈ J) : 0 < scale x j := by have := hlo j hj; omega
  have zeroLow {j p : ℕ} (hj : j ∈ J) (hp : p ≤ a) :
      sieveWindow ((p:ℝ)/scale x j) = 0 :=
    sieveWindow_zero (Or.inl ((div_le_one (by exact_mod_cast hxP j hj)).mpr
      (by exact_mod_cast hp.trans (hlo j hj))))
  have zeroHigh {j p : ℕ} (hj : j ∈ J) (hp : 4*scale x j < p) :
      sieveWindow ((p:ℝ)/scale x j) = 0 :=
    sieveWindow_zero (Or.inr ((le_div_iff₀ (by exact_mod_cast hxP j hj)).mpr
      (by exact_mod_cast hp.le)))
  let primes := (Ioc a b).filter Nat.Prime
  have expand (j : ℕ) (hj : j ∈ J) :
      modelBlock x (scale x j) = mainMass x *
        ∑ p ∈ primes, sieveWindow ((p:ℝ)/scale x j) * modelAtom p := by
    unfold modelBlock
    congr 1
    apply sum_congr_of_eq_on_inter
    · intro p hp hnot
      have hd := Nat.mem_primesLE.mp hp
      have hpa : p ≤ a := by
        by_contra! H
        exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨H,hd.1.trans (hhi j hj)⟩,hd.2⟩)
      simp [zeroLow hj hpa]
    · intro p hp hnot
      have hpr := (mem_filter.mp hp).2
      have hpb : 4*scale x j < p := lt_of_not_ge (fun h => hnot (Nat.mem_primesLE.mpr ⟨h,hpr⟩))
      simp [zeroHigh hj hpb]
    · intros; rfl
  have weights (p : ℕ) : (∑ j ∈ J, sieveWindow ((p:ℝ)/scale x j)) ≤ 1 := calc
    _ ≤ ∑ j ∈ range (scaleCount x), sieveWindow ((p:ℝ)/scale x j) :=
      sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => sieveWindow_nonneg _)
    _ ≤ _ := by
      rw [window_sum]
      linarith only [Real.smoothTransition.le_one ((p:ℝ)/x-1),
        Real.smoothTransition.nonneg ((p:ℝ)/scale x (scaleCount x)-1)]
  rw [sum_congr rfl expand, ← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (mainMass_nonneg _)
  calc _ ≤ ∑ p ∈ primes, 2*(splitLog p/p) := by
           refine sum_le_sum fun p hp => ?_
           rw [← sum_mul, ← modelAtom_split (mem_filter.mp hp).2
             (lt_of_le_of_lt ha (mem_Ioc.mp (mem_filter.mp hp).1).1)]
           simpa only [one_mul] using mul_le_mul_of_nonneg_right (weights p) (modelAtom_nonneg p)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => by
         unfold splitLog
         split <;> positivity)

private theorem model_range (J : ℕ → Finset ℕ) (α β : ℝ)
    (hwidth : 0 ≤ β-α ∧ β-α ≤ 1)
    (hJ : ∀ x, J x ⊆ range (scaleCount x))
    (hP : ∀ x ≥ 3, ∀ j ∈ J x,
      α*Real.log x ≤ Real.log (scale x j) ∧ Real.log (scale x j) ≤ β*Real.log x) :
    asymptoticRange (fun x => ∑ j ∈ J x, modelBlock x (scale x j)) (β-α) := by
  intro ε hε
  let η := ε/8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := split_interval hη
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
    (hl.eventually (Filter.eventually_ge_atTop ((1+2*η)*(1+Real.log 4)/η)))
  refine ⟨max 3 (max N L),?_⟩
  intro x hx
  have hx3 := (le_max_left ..).trans hx
  have hxN := (le_max_left N L).trans ((le_max_right ..).trans hx)
  have hxL := (le_max_right N L).trans ((le_max_right ..).trans hx)
  have hlog := Real.log_natCast_nonneg x
  have hX := mainMass_nonneg x
  by_cases hne : (J x).Nonempty
  · let S := (J x).image (scale x)
    have hs : S.Nonempty := hne.image _
    let a := S.min' hs
    let t := S.max' hs
    obtain ⟨i,hi,hai⟩ := mem_image.mp (S.min'_mem hs)
    obtain ⟨k,hk,htk⟩ := mem_image.mp (S.max'_mem hs)
    change scale x i = a at hai
    change scale x k = t at htk
    have hxA : x ≤ a := by
      rw [← hai]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hat : a ≤ t := S.min'_le _ (S.max'_mem hs)
    have htpos : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hlo := (hP x hx3 i hi).1
    have hhi := (hP x hx3 k hk).2
    rw [hai] at hlo
    rw [htk] at hhi
    have hcover := model_cover (hJ x) (a:=a) (b:=4*t) (by omega)
      (fun j hj => S.min'_le _ (mem_image.mpr ⟨j,hj,rfl⟩))
      (fun j hj => Nat.mul_le_mul_left _ (S.le_max' _ (mem_image.mpr ⟨j,hj,rfl⟩)))
    have hbound := hN a (4*t) (hxN.trans hxA) (by omega)
    have hlog4 : Real.log ((4*t:ℕ):ℝ) = Real.log 4 + Real.log t := by
      push_cast
      rw [Real.log_mul (by norm_num) htpos.ne']
    rw [hlog4] at hbound
    have hlength : 1+ (Real.log 4+Real.log t) - Real.log a ≤
        1 + Real.log 4 + (β-α)*Real.log x := by linarith
    have hconst := (div_le_iff₀ hη).mp (hL x hxL)
    change _ ≤ Real.log (x:ℝ) * η at hconst
    have hsmall : (2*η)*(β-α) ≤ 2*η :=
      (mul_le_mul_of_nonneg_left hwidth.2 (by positivity : 0 ≤ 2*η)).trans_eq (mul_one _)
    have hsum : (∑ p ∈ Ioc a (4*t), 2*(splitLog p/p)) ≤ (β-α+ε)*Real.log x := by
      have hlen := mul_le_mul_of_nonneg_left hlength (by positivity : 0 ≤ 1+2*η)
      have Hs := mul_le_mul_of_nonneg_right hsmall hlog
      have he : ε=8*η := by dsimp [η]; ring
      nlinarith only [hbound,hlen,hconst,Hs,he,mul_nonneg hη.le hlog,
        congrArg (fun v : ℝ => v*Real.log x) he]
    exact hcover.trans ((mul_le_mul_of_nonneg_left hsum hX).trans_eq (by ring))
  · change (∑ j ∈ J x, modelBlock x (scale x j)) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
    exact mul_nonneg (mul_nonneg (by linarith [hwidth.1]) hX) hlog

private def lowScales (x : ℕ) := (merikoskiScales x).filter (fun j => (scale x j)^224 < x^249)
private def highScales (x : ℕ) := (merikoskiScales x).filter (fun j => ¬ (scale x j)^224 < x^249)

def lowerModel (x : ℕ) := ∑ j ∈ lowScales x, modelBlock x (scale x j)
def upperModel (x : ℕ) := ∑ j ∈ highScales x, modelBlock x (scale x j)

private theorem power_to_log {x P a b : ℕ} (_hx : 0 < x) (hP : 0 < P) (h : P^b ≤ x^a) :
    (b:ℝ)*Real.log P ≤ (a:ℝ)*Real.log x := by
  have H := Real.log_le_log (show 0 < (P:ℝ)^b by positivity)
    (by exact_mod_cast h : (P:ℝ)^b ≤ (x:ℝ)^a)
  simpa only [Real.log_pow] using H

/-- The full prime contribution of the comparison sequence on each range.
The constants are the lengths of the two exponent intervals. -/
theorem model_prime_ranges :
    asymptoticRange lowerModel (25/224) ∧
    asymptoticRange upperModel (182/157-249/224) := by
  constructor
  · have h := model_range lowScales 1 (249/224) (by norm_num)
      (fun x => (filter_subset ..).trans (filter_subset ..)) (by
        intro x hx j hj
        have H : x ≤ scale x j := Nat.le_mul_of_pos_left _ (by positivity)
        have hx0 : 0 < x := by omega
        have hp := power_to_log hx0 (hx0.trans_le H) (mem_filter.mp hj).2.le
        norm_num at hp
        exact ⟨by simpa using Real.log_le_log (by exact_mod_cast hx0) (by exact_mod_cast H),
          by linarith⟩)
    norm_num only [show (249/224:ℝ)-1 = 25/224 by norm_num] at h
    exact h
  · apply model_range highScales (249/224) (182/157) (by norm_num)
      (fun x => (filter_subset ..).trans (filter_subset ..))
    intro x hx j hj
    have H : x ≤ scale x j := Nat.le_mul_of_pos_left _ (by positivity)
    have hx0 : 0 < x := by omega
    obtain ⟨hj,hlo⟩ := mem_filter.mp hj
    have h1 := power_to_log (hx0.trans_le H) hx0 (le_of_not_gt hlo)
    have h2 := power_to_log hx0 (hx0.trans_le H) (mem_filter.mp hj).2
    norm_num at h1 h2
    constructor <;> linarith


open scoped SchwartzMap FourierTransform ContDiff Real

/-- Fixed compact profile dilated by y; the lattice in Poisson summation has step one. -/
private def scaledProfile (y : ℝ) (hy : 0 < y) : 𝓢(ℝ,ℂ) :=
  HasCompactSupport.toSchwartzMap (f:=fun t : ℝ => (profile (t/y) : ℂ)) (by
    refine HasCompactSupport.intro (isCompact_Icc (a:=y) (b:=2*y)) fun t ht => ?_
    have H : t/y ≤ 201/200 ∨ 399/200 ≤ t/y := by
      by_cases h : t < y
      · exact Or.inl ((div_le_one hy).mpr h.le |>.trans (by norm_num))
      · have hh : 2*y < t := lt_of_not_ge (fun h' => ht ⟨le_of_not_gt h,h'⟩)
        exact Or.inr (le_trans (by norm_num : (399/200:ℝ) ≤ 2) ((le_div_iff₀ hy).mpr hh.le))
    simp [profile_zero H]) (Complex.ofRealCLM.contDiff.comp (by
      change ContDiff ℝ ∞ (fun t : ℝ => profile (t/y))
      unfold profile
      fun_prop))

def profileHat (v : ℝ) : ℂ := 𝓕 (scaledProfile 1 (by norm_num)) v

private theorem scaled_fourier {y : ℝ} (hy : 0 < y) (v : ℝ) :
    𝓕 (scaledProfile y hy) v = (y:ℂ)*profileHat (y*v) := by
  let G := fun t : ℝ => Real.fourierChar (-(t*(y*v))) • (profile t : ℂ)
  have h := Measure.integral_comp_div G y
  rw [abs_of_pos hy,Complex.real_smul] at h
  unfold profileHat
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  change (∫ t : ℝ, Real.fourierChar (-(t*v)) • (profile (t/y):ℂ)) =
    (y:ℂ) * ∫ t : ℝ, Real.fourierChar (-(t*(y*v))) • (profile (t/1):ℂ)
  simp only [div_one]
  convert h using 1
  apply integral_congr_ae
  filter_upwards with t
  dsimp [G]
  rw [show t/y*(y*v)=t*v by field_simp]

private theorem profileHat_zero : profileHat 0 = ((∫ t : ℝ, profile t : ℝ):ℂ) := by
  unfold profileHat
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  change (∫ t : ℝ, Real.fourierChar (-(t*0)) • (profile (t/1):ℂ)) = _
  simpa using (integral_ofReal (𝕜 := ℂ) (f := profile) (μ := volume))

/-- The Fourier mode of a single root class, with its phase. -/
def rootMode (y s : ℝ) (h : ℤ) : ℂ :=
  (y:ℂ) * profileHat (y*h) * fourier h (s : UnitAddCircle)

private theorem norm_phase (s : ℝ) (h : ℤ) : ‖fourier h (s : UnitAddCircle)‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private def decayConstant (k : ℕ) :=
  SchwartzMap.seminorm ℝ (k+2) 0 (𝓕 (scaledProfile 1 (by norm_num)))

private theorem mode_decay {y : ℝ} (hy : 0 < y) (s : ℝ) {h : ℤ} (hh : h ≠ 0)
    (k : ℕ) {R : ℝ} (hR : 0 < R) (hRh : R ≤ |(h:ℝ)|) :
    ‖rootMode y s h‖ ≤ (decayConstant k/(y*(y*R)^k)) * (1/(h:ℝ)^2) := by
  have hcast : (h:ℝ) ≠ 0 := by exact_mod_cast hh
  have hB := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 (scaledProfile 1 (by norm_num)))
    (k+2) (y*(h:ℝ))
  change ‖y*(h:ℝ)‖^(k+2)*‖profileHat (y*h)‖ ≤ decayConstant k at hB
  have hnorm : ‖rootMode y s h‖ = y * ‖profileHat (y*h)‖ := by
    simp only [rootMode,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  have H : ‖rootMode y s h‖ * (y*(y*R)^k*(h:ℝ)^2) ≤ decayConstant k := calc
    _ ≤ ‖rootMode y s h‖ * (y*(y*|(h:ℝ)|)^k*(h:ℝ)^2) := by gcongr
    _ = ‖y*(h:ℝ)‖^(k+2)*‖profileHat (y*h)‖ := by
      rw [hnorm,Real.norm_eq_abs,abs_mul,abs_of_pos hy,pow_add,mul_pow y |(h:ℝ)| 2,sq_abs]
      ring
    _ ≤ _ := hB
  have hden : 0 < y*(y*R)^k*(h:ℝ)^2 := by positivity
  exact ((le_div_iff₀ hden).mpr H).trans_eq (by ring)

private theorem mode_summable {y : ℝ} (hy : 0 < y) (s : ℝ) :
    Summable (rootMode y s) := by
  have hmajor := ((Real.summable_one_div_int_pow (p:=2)).mpr (by decide)).mul_left (decayConstant 0/y)
  apply Summable.of_norm_bounded_eventually hmajor
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with h hh
  have habs : (1:ℝ) ≤ |(h:ℝ)| := by
    rcases lt_or_gt_of_ne hh with hh|hh
    · rw [abs_of_neg (by exact_mod_cast hh)]
      exact_mod_cast (show (1:ℤ) ≤ -h by omega)
    · rw [abs_of_pos (by exact_mod_cast hh)]
      exact_mod_cast (show (1:ℤ) ≤ h by omega)
  simpa only [pow_zero,mul_one] using mode_decay hy s hh 0 zero_lt_one habs

theorem progression_poisson {y : ℝ} (hy : 0 < y) (s : ℝ) :
    (∑' k : ℤ, (profile ((s+k)/y):ℂ)) =
      (y:ℂ)*((∫ t : ℝ, profile t : ℝ):ℂ) + ∑' h : ℤ, if h=0 then 0 else rootMode y s h := by
  have H := (scaledProfile y hy).tsum_eq_tsum_fourier s
  change (∑' k : ℤ, (profile ((s+k)/y):ℂ)) = _ at H
  simp_rw [scaled_fourier hy] at H
  change _ = ∑' h : ℤ, rootMode y s h at H
  rw [H,(mode_summable hy s).tsum_eq_add_tsum_ite 0]
  simp [rootMode, profileHat_zero]

def classMass (y s : ℝ) := ∑' k : ℤ, profile ((s+k)/y)

/-- Regroup the sampled integers into the actual quadratic root classes. -/
theorem divisorMass_eq_classes {x d : ℕ} (hx : 0 < x) (hd : 0 < d) :
    divisorMass x d = ∑ r ∈ rootResidues d, classMass ((x:ℝ)/d) ((r:ℝ)/d) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  classical
  have : NeZero d := ⟨hd.ne'⟩
  have hxR : 0 < (x:ℝ) := by exact_mod_cast hx
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  let g := fun n : ℤ => (if (d:ℤ) ∣ n^2+1 then (profile ((n:ℝ)/x):ℂ) else 0)
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s:=Finset.Icc (x:ℤ) (2*(x:ℤ)))
    intro n hn
    have hz : profile ((n:ℝ)/x) = 0 := by
      apply profile_zero
      by_cases h : n < (x:ℤ)
      · have h' : (n:ℝ)/x ≤ 1 := (div_le_one hxR).mpr (by exact_mod_cast h.le)
        exact Or.inl (h'.trans (by norm_num))
      · have h' : 2*(x:ℤ) < n := lt_of_not_ge (fun h' => hn (mem_Icc.mpr ⟨le_of_not_gt h,h'⟩))
        exact Or.inr ((by norm_num : (399/200:ℝ) ≤ 2).trans ((le_div_iff₀ hxR).mpr (by exact_mod_cast h'.le)))
    simp [g,hz]
  let e : Fin d × ℤ ≃ ℤ := (Equiv.prodComm (Fin d) ℤ).trans (Int.divModEquiv d).symm
  have hs : Summable (fun q : Fin d × ℤ => g (e q)) := e.summable_iff.mpr hg
  have hb : (divisorMass x d : ℂ) = ∑' n : ℤ, g n := by
    rw [divisorMass_eq_integer_sum hx, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    dsimp only [g]
    split <;> simp
  rw [hb, ← e.tsum_eq g, hs.tsum_prod, tsum_fintype]
  have one (r : Fin d) : (∑' k : ℤ, g (e (r,k))) =
      if d ∣ r.val^2+1 then (∑' k : ℤ, (profile ((((r:ℝ)/d)+k)/((x:ℝ)/d)):ℂ)) else 0 := by
    have term (k : ℤ) : g (e (r,k)) =
        if d ∣ r.val^2+1 then (profile ((((r:ℝ)/d)+k)/((x:ℝ)/d)):ℂ) else 0 := by
      change (if (d:ℤ) ∣ (k*d+(r.val:ℤ))^2+1 then
        (profile ((((k*d+(r.val:ℤ)):ℤ):ℝ)/x):ℂ) else 0) = _
      have heq : (k*(d:ℤ)+(r.val:ℤ))^2+1 =
          (r.val:ℤ)^2+1 + (k^2*d+2*k*r.val)*d := by ring
      have hcast : ((r.val^2+1:ℕ):ℤ) = (r.val:ℤ)^2+1 := by push_cast; rfl
      have hf : (d:ℤ) ∣ (k*d+(r.val:ℤ))^2+1 ↔ d ∣ r.val^2+1 := by
        rw [heq, Int.dvd_add_mul_self, ← hcast, Int.natCast_dvd_natCast]
      have ht : (((k*d+(r.val:ℤ)):ℤ):ℝ)/x = ((r:ℝ)/d+k)/((x:ℝ)/d) := by
        push_cast
        field_simp
        ring
      simp only [hf,ht]
    simp_rw [term]
    split <;> simp_all only [ite_true,ite_false,tsum_zero]
  rw [sum_congr rfl (fun r _ => one r)]
  let V := fun r : ℕ => ∑' k : ℤ, (profile ((((r:ℝ)/d)+k)/((x:ℝ)/d)):ℂ)
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => if d ∣ r^2+1 then V r else 0) d, ← sum_filter]
  change (∑ r ∈ rootResidues d, ∑' k : ℤ, (profile ((((r:ℝ)/d)+k)/((x:ℝ)/d)):ℂ)) = _
  simp only [classMass,Complex.ofReal_tsum]

/-- Regroup the actual integer count by its roots modulo d, retaining the phase of each root. -/
theorem divisorMass_poisson {x d : ℕ} (hx : 0 < x) (hd : 0 < d) :
    (divisorMass x d : ℂ) =
      ((mainMass x * (rootResidues d).card / d : ℝ):ℂ) +
      ∑ r ∈ rootResidues d, ∑' h : ℤ,
        if h=0 then 0 else rootMode ((x:ℝ)/d) ((r:ℝ)/d) h := by
  rw [divisorMass_eq_classes hx hd,Complex.ofReal_sum]
  simp_rw [classMass,Complex.ofReal_tsum,
    progression_poisson (div_pos (by exact_mod_cast hx : (0:ℝ) < x) (by exact_mod_cast hd : (0:ℝ) < d))]
  rw [sum_add_distrib, sum_const,nsmul_eq_mul]
  congr 1
  unfold mainMass
  push_cast
  ring

/-- Symmetric truncation of the nonzero-root Fourier series. -/
def frequencyWindow (H : ℕ) : Finset ℤ := Icc (-(H:ℤ)) H

def finiteModes (x d H : ℕ) : ℂ :=
  ∑ r ∈ rootResidues d, ∑ h ∈ frequencyWindow H,
    if h=0 then 0 else rootMode ((x:ℝ)/d) ((r:ℝ)/d) h

def tailConstant (k : ℕ) := decayConstant k * ∑' h : ℤ, 1/(h:ℝ)^2

private theorem tailConstant_nonneg (k : ℕ) : 0 ≤ tailConstant k :=
  mul_nonneg (apply_nonneg _ _) (tsum_nonneg fun _ => by positivity)

private theorem root_tail {y : ℝ} (hy : 0 < y) (s : ℝ) {H : ℕ} (hH : 0 < H) (k : ℕ) :
    ‖(∑' h : ℤ, if h=0 then 0 else rootMode y s h) -
      ∑ h ∈ frequencyWindow H, (if h=0 then 0 else rootMode y s h)‖ ≤
        tailConstant k / (y*(y*H)^k) := by
  classical
  let f := fun h : ℤ => if h=0 then 0 else rootMode y s h
  have hs : Summable f := by
    apply (mode_summable hy s).congr_cofinite
    filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with h hh
    simp [f,hh]
  have hsplit := hs.sum_add_tsum_subtype_compl (frequencyWindow H)
  change ‖(∑' h : ℤ, f h) - ∑ h ∈ frequencyWindow H, f h‖ ≤ _
  rw [← hsplit, add_sub_cancel_left]
  let S := {h : ℤ | h ∉ frequencyWindow H}
  let C := decayConstant k / (y*(y*H)^k)
  have hC : 0 ≤ C := div_nonneg (apply_nonneg _ _) (by positivity)
  let v := fun h : ℤ => 1/(h:ℝ)^2
  have hv : Summable v := Real.summable_one_div_int_pow.mpr (by decide)
  have major := hv.mul_left C
  have hfsub : Summable (fun h : S => f h) := hs.subtype _
  have point (h : S) : ‖f h‖ ≤ C * v h := by
    have hn := h.property
    change (h:ℤ) ∉ Icc (-(H:ℤ)) H at hn
    have ha : (H:ℝ) ≤ |((h:ℤ):ℝ)| := by
      by_cases hle : (h:ℤ) ≤ H
      · have hl : (h:ℤ) < -(H:ℤ) := lt_of_not_ge (fun hp => hn (mem_Icc.mpr ⟨hp,hle⟩))
        have hh : ((h:ℤ):ℝ) < -(H:ℝ) := by exact_mod_cast hl
        rw [abs_of_neg (by linarith [show (0:ℝ) ≤ H by positivity])]
        linarith
      · exact (by exact_mod_cast (le_of_lt (lt_of_not_ge hle)) : (H:ℝ) ≤ ((h:ℤ):ℝ)).trans (le_abs_self _)
    have h0 : (h:ℤ) ≠ 0 := by
      intro hzero
      apply hn
      simp [hzero]
    simpa only [f,ite_eq_right h0] using mode_decay hy s h0 k (by exact_mod_cast hH) ha
  calc _ ≤ ∑' h : S, ‖f h‖ := norm_tsum_le_tsum_norm hfsub.norm
       _ ≤ ∑' h : S, C*v h := hfsub.norm.tsum_le_tsum point (major.subtype _)
       _ ≤ ∑' h : ℤ, C*v h := major.tsum_subtype_le _ _ (fun h => mul_nonneg hC (by dsimp [v]; positivity))
       _ = _ := by rw [tsum_mul_left]; unfold C v tailConstant; ring

/-- Merikoski's Poisson truncation on the actual quadratic congruence.
The constant depends only on the fixed profile and the order of decay. -/
theorem divisorMass_truncated {x d H : ℕ} (hx : 0 < x) (hd : 0 < d)
    (hH : 0 < H) (k : ℕ) :
    ‖(divisorMass x d : ℂ) - ((mainMass x * (rootResidues d).card / d : ℝ):ℂ) -
        finiteModes x d H‖ ≤
      (rootResidues d).card * (tailConstant k /
        (((x:ℝ)/d)*(((x:ℝ)/d)*H)^k)) := by
  have hy : 0 < (x:ℝ)/d := div_pos (by exact_mod_cast hx) (by exact_mod_cast hd)
  rw [divisorMass_poisson hx hd, add_sub_cancel_left]
  unfold finiteModes
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _r ∈ rootResidues d, tailConstant k / (((x:ℝ)/d)*(((x:ℝ)/d)*H)^k) :=
        sum_le_sum fun r _ => root_tail hy ((r:ℝ)/d) hH k
       _ = _ := by simp [nsmul_eq_mul]


/-- A cutoff of size (d/x) x^(1/m), with m any fixed positive integer. -/
def modeCutoff (x d m : ℕ) :=
  max 1 ⌈((d:ℝ)/x)*(x:ℝ)^(1/(m:ℝ))⌉₊

def lowModeBlock (x P m : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE (4*P), sieveWeight P p * (finiteModes x p (modeCutoff x p m)).re

private theorem modulus_saving {x d m : ℕ} (hx : 1 ≤ x) (hd : 0 < d) (hm : 0 < m)
    (hdx : d ≤ x^3) :
    |divisorMass x d - mainMass x * (rootResidues d).card / d -
      (finiteModes x d (modeCutoff x d m)).re| ≤ tailConstant (14*m)/(x:ℝ)^8 := by
  let y := (x:ℝ)/d
  let H := modeCutoff x d m
  let C := tailConstant (14*m)
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hy : 0 < y := div_pos hx0 hd0
  have hH : 0 < H := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hC : 0 ≤ C := tailConstant_nonneg _
  have hcut : (d:ℝ)/x*(x:ℝ)^(1/(m:ℝ)) ≤ (H:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 ⌈((d:ℝ)/x)*(x:ℝ)^(1/(m:ℝ))⌉₊))
  have hscale : (x:ℝ)^(1/(m:ℝ)) ≤ y*H := by
    have hh := mul_le_mul_of_nonneg_left hcut hy.le
    exact le_trans (le_of_eq (by dsimp [y]; field_simp)) hh
  have hp : (x:ℝ)^14 ≤ (y*H)^(14*m) := by
    have ht := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hscale (14*m)
    rw [← Real.rpow_mul_natCast hx0.le] at ht
    have he : (1/(m:ℝ))*((14*m:ℕ):ℝ) = (14:ℝ) := by push_cast; field_simp
    simpa only [he, Real.rpow_ofNat] using ht
  have hcard : ((rootResidues d).card:ℝ) ≤ (x:ℝ)^3 := by
    have Hc : (rootResidues d).card ≤ d := (card_le_card (filter_subset ..)).trans_eq (card_range d)
    exact_mod_cast Hc.trans hdx
  have hinv : 1/y ≤ (x:ℝ)^3 := calc
    _ = (d:ℝ)/x := by simp [y,div_div_eq_mul_div]
    _ ≤ d := div_le_self hd0.le hx1
    _ ≤ _ := by exact_mod_cast hdx
  have hreal := Complex.abs_re_le_norm ((divisorMass x d:ℂ) -
      ((mainMass x * (rootResidues d).card / d : ℝ):ℂ) - finiteModes x d H)
  simp only [Complex.sub_re,Complex.ofReal_re] at hreal
  apply hreal.trans ((divisorMass_truncated (by omega) hd hH (14*m)).trans ?_)
  change ((rootResidues d).card:ℝ) * (C/(y*(y*H)^(14*m))) ≤ _
  calc _ = ((rootResidues d).card:ℝ) * (1/y) * (C/(y*H)^(14*m)) := by ring
       _ ≤ (x:ℝ)^3 * (x:ℝ)^3 * (C/(x:ℝ)^14) := by gcongr
       _ = _ := by dsimp [C]; field_simp

private theorem block_saving {x j m : ℕ} (hx : 4 ≤ x) (hj : j ∈ range (scaleCount x))
    (hm : 0 < m) :
    |primeBlock x (scale x j) - modelBlock x (scale x j) - lowModeBlock x (scale x j) m| ≤
      tailConstant (14*m)/(x:ℝ)^2 := by
  let P := scale x j
  let C := tailConstant (14*m)
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hC : 0 ≤ C := tailConstant_nonneg _
  have hp6 := (scale_in_range (by omega : 0 < x)).mp (mem_range.mp hj)
  have hp2 : P ≤ x^2 := by
    by_contra! h
    have hl := Nat.pow_lt_pow_left h (by decide : 6 ≠ 0)
    have hx12 : x^7 ≤ x^(2*6) := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_mul] at hx12
    exact (hx12.trans_lt hl).not_ge hp6
  have htop : 4*P ≤ x^3 := calc
    _ ≤ x*x^2 := Nat.mul_le_mul hx hp2
    _ = _ := by ring
  let S := Nat.primesLE (4*P)
  have hcard : (S.card:ℝ) ≤ (x:ℝ)^3 := by
    have hN : S.card ≤ 4*P := by
      dsimp [S]
      rw [Nat.primesLE_eq_filter_Ioc_zero]
      exact (card_filter_le ..).trans_eq (by simp)
    exact_mod_cast hN.trans htop
  let e := fun p : ℕ => divisorMass x p - mainMass x * (rootResidues p).card / p -
      (finiteModes x p (modeCutoff x p m)).re
  have point (p : ℕ) (hp : p ∈ S) : |sieveWeight P p * e p| ≤ C/(x:ℝ)^5 := by
    obtain ⟨hpP,hpr⟩ := Nat.mem_primesLE.mp hp
    have hd : p ≤ x^3 := hpP.trans htop
    have hlog := Real.log_natCast_nonneg p
    have hw0 : 0 ≤ sieveWeight P p := mul_nonneg (sieveWindow_nonneg _) hlog
    have hw : sieveWeight P p ≤ (x:ℝ)^3 := calc
      _ ≤ 1*Real.log p := by
        apply mul_le_mul_of_nonneg_right _ hlog
        exact sieveWindow_le_one _
      _ ≤ p := by have := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ) by exact_mod_cast hpr.pos); linarith
      _ ≤ _ := by exact_mod_cast hd
    rw [abs_mul,abs_of_nonneg hw0]
    calc _ ≤ (x:ℝ)^3 * (C/(x:ℝ)^8) :=
           mul_le_mul hw (modulus_saving (by omega) hpr.pos hm hd) (abs_nonneg _) (by positivity)
         _ = _ := by field_simp
  have he : primeBlock x P - modelBlock x P - lowModeBlock x P m =
      ∑ p ∈ S, sieveWeight P p * e p := by
    unfold primeBlock modelBlock lowModeBlock
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    dsimp [sieveWeight,modelAtom,e]
    ring
  change |primeBlock x P - modelBlock x P - lowModeBlock x P m| ≤ _
  rw [he]
  calc _ ≤ ∑ p ∈ S, |sieveWeight P p * e p| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _p ∈ S, C/(x:ℝ)^5 := sum_le_sum point
       _ = (S.card:ℝ)*(C/(x:ℝ)^5) := by simp [nsmul_eq_mul]
       _ ≤ (x:ℝ)^3*(C/(x:ℝ)^5) := mul_le_mul_of_nonneg_right hcard (by positivity)
       _ = _ := by dsimp [C]; field_simp

/-- All frequencies beyond the Poisson cutoff, summed over any part of the
two dyadic ranges, have total absolute block error at most C_m/x. -/
theorem range_truncation {x m : ℕ} (hx : 4 ≤ x) (hm : 0 < m)
    {J : Finset ℕ} (hJ : J ⊆ range (scaleCount x)) :
    (∑ j ∈ J, |primeBlock x (scale x j) - modelBlock x (scale x j) -
        lowModeBlock x (scale x j) m|) ≤ tailConstant (14*m)/x := by
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hC := tailConstant_nonneg (14*m)
  have hc : (J.card:ℝ) ≤ x := by
    have H := (card_le_card hJ).trans_eq (card_range _)
    have hlog := Nat.log_lt_self 64 (by omega : x ≠ 0)
    exact_mod_cast H.trans (show scaleCount x ≤ x by unfold scaleCount; omega)
  calc _ ≤ ∑ _j ∈ J, tailConstant (14*m)/(x:ℝ)^2 :=
           sum_le_sum fun j hj => block_saving hx (hJ hj) hm
       _ = (J.card:ℝ)*(tailConstant (14*m)/(x:ℝ)^2) := by simp [nsmul_eq_mul]
       _ ≤ (x:ℝ)*(tailConstant (14*m)/(x:ℝ)^2) :=
           mul_le_mul_of_nonneg_right hc (by positivity)
       _ = _ := by field_simp


def lowerModes (x m : ℕ) := ∑ j ∈ lowScales x, lowModeBlock x (scale x j) m
def upperModes (x m : ℕ) := ∑ j ∈ highScales x, lowModeBlock x (scale x j) m

private theorem profile_integral_pos : 0 < ∫ t : ℝ, profile t := by
  have hc : HasCompactSupport profile := by
    refine HasCompactSupport.intro (isCompact_Icc (a:=(1:ℝ)) (b:=2)) fun t ht => ?_
    apply profile_zero
    by_contra! h
    exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
  apply (profile_smooth 1).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x:=3/2) hc (fun t => (profile_bounds t).1)
  norm_num [profile, Real.smoothTransition.one_of_one_le]

private theorem centered_range {m : ℕ} (hm : 0 < m) (J : ℕ → Finset ℕ)
    (hJ : ∀ x, J x ⊆ range (scaleCount x)) {c : ℝ}
    (hc : asymptoticRange (fun x => ∑ j ∈ J x, modelBlock x (scale x j)) c) :
    asymptoticRange (fun x => (∑ j ∈ J x, primeBlock x (scale x j)) -
      ∑ j ∈ J x, lowModeBlock x (scale x j) m) c := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/2) (by linarith)
  let I := ∫ t : ℝ, profile t
  let C := tailConstant (14*m)
  have hI : 0 < I := profile_integral_pos
  have hhalf : 0 < ε/2*I := mul_pos (by linarith) hI
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
    (hl.eventually (Filter.eventually_ge_atTop (C/(ε/2*I))))
  refine ⟨max 4 (max N L),?_⟩
  intro x hx
  have hx4 : 4 ≤ x := (le_max_left ..).trans hx
  have hxN : N ≤ x := (le_max_left ..).trans ((le_max_right ..).trans hx)
  have hxL : L ≤ x := (le_max_right ..).trans ((le_max_right ..).trans hx)
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have ht : C ≤ ε/2*I*Real.log x := by
    have hh := (div_le_iff₀ hhalf).mp (hL x hxL)
    simpa only [Function.comp_apply,mul_comm (Real.log (x:ℝ))] using hh
  have herr : C/x ≤ ε/2*mainMass x*Real.log x := calc
    _ ≤ C := div_le_self (tailConstant_nonneg _) hx1
    _ ≤ ε/2*I*Real.log x := ht
    _ ≤ ε/2*mainMass x*Real.log x := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg x)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      change I ≤ (x:ℝ)*I
      exact le_mul_of_one_le_left hI.le hx1
  have hs := range_truncation hx4 hm (hJ x)
  have hsigned := (sum_le_sum (s:=J x) fun j _ => le_abs_self
    (primeBlock x (scale x j) - modelBlock x (scale x j) - lowModeBlock x (scale x j) m)).trans hs
  rw [sum_sub_distrib, sum_sub_distrib] at hsigned
  dsimp only
  have H := hN x hxN
  dsimp only at H
  change _ ≤ C/x at hsigned
  linarith only [hsigned, herr, H]

/-- The actual prime blocks on both ranges, after subtracting the signed finite
nonzero modes, satisfy the exponent-length bounds without any sieve hypotheses. -/
theorem centered_prime_ranges {m : ℕ} (hm : 0 < m) :
    asymptoticRange (fun x => lowerBlocks x - lowerModes x m) (25/224) ∧
    asymptoticRange (fun x => upperBlocks x - upperModes x m) (182/157 - 249/224) :=
  ⟨centered_range hm lowScales (fun _ => (filter_subset ..).trans (filter_subset ..))
      model_prime_ranges.1,
   centered_range hm highScales (fun _ => (filter_subset ..).trans (filter_subset ..))
      model_prime_ranges.2⟩


private theorem add_centered {A F : ℕ → ℝ} {c d : ℝ}
    (hA : asymptoticRange (fun x => A x-F x) c) (hF : asymptoticRange F d) :
    asymptoticRange A (c+d) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hA (ε/2) (by linarith)
  obtain ⟨M,hM⟩ := hF (ε/2) (by linarith)
  refine ⟨max N M,fun x hx => ?_⟩
  have h1 := hN x ((le_max_left ..).trans hx)
  have h2 := hM x ((le_max_right ..).trans hx)
  dsimp only at h1
  linarith only [h1,h2]

/-- Precisely the signed low-frequency bounds that suffice for the two
published prime-range estimates used by of_merikoski_ranges. -/
theorem prime_ranges_of_signed_modes {m : ℕ} (hm : 0 < m)
    (hL : asymptoticRange (fun x => lowerModes x m) (1745/100000 + 11478/100000))
    (hU : asymptoticRange (fun x => upperModes x m) (93754/1000000 + 57/10000)) :
    asymptoticRange lowerBlocks (25/224 + 1745/100000 + 11478/100000) ∧
    asymptoticRange upperBlocks (182/157 - 249/224 + 93754/1000000 + 57/10000) := by
  simpa only [add_assoc] using And.intro
    (add_centered (centered_prime_ranges hm).1 hL) (add_centered (centered_prime_ranges hm).2 hU)

private theorem divisorMass_le_two {x p : ℕ} (hp : p.Prime) (hxp : x < p) :
    divisorMass x p ≤ 2 := by
  classical
  let T := (block x).filter fun n => p ∣ n^2+1
  have hcard : T.card ≤ (rootResidues p).card := by
    apply card_le_card_of_injOn (fun n => n % p)
    · intro n hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
        ((((Nat.mod_modEq n p).pow 2).add_right 1).dvd_iff (dvd_refl p)).mpr (mem_filter.mp hn).2⟩
    · intro a ha b hb hab
      apply QpMiddleCoarse.cast_inj hxp (mem_filter.mp ha).1 (mem_filter.mp hb).1
      simpa only [ZMod.natCast_mod] using congrArg (fun n : ℕ => (n:ZMod p)) hab
  unfold divisorMass
  rw [← sum_filter]
  calc _ ≤ ∑ _n ∈ T, (1:ℝ) := sum_le_sum fun n _ => (profile_bounds _).2
       _ = (T.card:ℝ) := by simp
       _ ≤ _ := by exact_mod_cast hcard.trans (root_card_le_two hp)

private theorem primeBlock_endpoint {x P : ℕ} (hx : 0 < x) (hxP : x ≤ P) :
    primeBlock x P ≤ 8*Real.log 4*P := by
  have hP : 0 < (P:ℝ) := by exact_mod_cast hx.trans_le hxP
  unfold primeBlock
  calc _ ≤ ∑ p ∈ Nat.primesLE (4*P), 2*Real.log (p:ℕ) := by
         refine sum_le_sum fun p hp => ?_
         by_cases h : x < p
         · have hw0 := sieveWindow_nonneg ((p:ℝ)/P)
           have hw := sieveWindow_le_one ((p:ℝ)/P)
           have hlog := Real.log_natCast_nonneg p
           calc _ ≤ sieveWeight P p * 2 := mul_le_mul_of_nonneg_left
                  (divisorMass_le_two (Nat.mem_primesLE.mp hp).2 h) (mul_nonneg hw0 hlog)
                _ ≤ _ := by
                  have H := mul_le_mul_of_nonneg_right hw hlog
                  unfold sieveWeight
                  linarith only [H]
         · have hz := sieveWindow_zero (Or.inl ((div_le_one hP).mpr
             (by exact_mod_cast (le_of_not_gt h).trans hxP)) : (p:ℝ)/P ≤ 1 ∨ 4 ≤ (p:ℝ)/P)
           simpa only [sieveWeight,hz,zero_mul] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
             (Real.log_natCast_nonneg p))
       _ = 2*Chebyshev.theta (4*P:ℕ) := by rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum]
       _ ≤ _ := by
         have H := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ ((4*P:ℕ):ℝ) by positivity)
         push_cast at H ⊢
         linarith

private theorem sum_scales (x k : ℕ) :
    (∑ j ∈ range k, (scale x j:ℝ)) = (scale x k:ℝ)-x := by
  induction k with
  | zero => simp [scale]
  | succ k ih => rw [sum_range_succ, ih]; push_cast [scale, pow_succ]; ring

/-- The actual prime mass of any family of dyadic scales bounded by L is O(L).
This uses the injectivity of each root class on the integer sampling interval. -/
theorem endpoint_blocks_le {x : ℕ} (hx : 0 < x) (J : Finset ℕ) {L : ℝ}
    (hL : 0 ≤ L) (hJ : ∀ j ∈ J, (scale x j:ℝ) ≤ L) :
    (∑ j ∈ J, primeBlock x (scale x j)) ≤ 16*Real.log 4*L := by
  by_cases h : J.Nonempty
  · let t := J.max' h
    have ht : t ∈ J := J.max'_mem h
    have hs : J ⊆ range (t+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (J.le_max' j hj))
    have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc _ ≤ ∑ j ∈ J, (8*Real.log 4*(scale x j:ℝ)) :=
           sum_le_sum fun j _ => primeBlock_endpoint hx (Nat.le_mul_of_pos_left _ (by positivity))
         _ ≤ ∑ j ∈ range (t+1), (8*Real.log 4*(scale x j:ℝ)) :=
           sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)
         _ = 8*Real.log 4*((scale x (t+1):ℝ)-x) := by rw [← mul_sum,sum_scales]
         _ ≤ _ := by
           have he : (scale x (t+1):ℝ) = 2*(scale x t:ℝ) := by push_cast [scale,pow_succ]; ring
           rw [he]
           nlinarith only [mul_le_mul_of_nonneg_left (hJ t ht) hlog,
             mul_nonneg hlog (Nat.cast_nonneg x)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, sum_empty]
    positivity

/-- An expanding part of the lower range on which the uncentered prime
contribution already has coefficient zero at the X log x scale. -/
def endpointBlocks (x : ℕ) := ∑ j ∈ (lowScales x).filter
    (fun j => (scale x j:ℝ) ≤ x*Real.sqrt (Real.log x)), primeBlock x (scale x j)

theorem endpoint_range : asymptoticRange endpointBlocks 0 := by
  intro ε hε
  let I := ∫ t : ℝ, profile t
  have hI : 0 < I := profile_integral_pos
  have hd : 0 < ε*I := mul_pos hε hI
  let K := 16*Real.log 4/(ε*I)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hl.eventually (Filter.eventually_ge_atTop (K^2)))
  refine ⟨max 1 N,?_⟩
  intro x hx
  have hx1 := (le_max_left ..).trans hx
  have h0 : 0 < x := by omega
  have hs : K ≤ Real.sqrt (Real.log x) :=
    (Real.le_sqrt_of_sq_le (by simpa only [Function.comp_apply] using hN x ((le_max_right ..).trans hx)))
  have hcoef : 16*Real.log 4 ≤ ε*I*Real.sqrt (Real.log x) := by
    simpa only [mul_comm (Real.sqrt _)] using (div_le_iff₀ hd).mp hs
  have H := endpoint_blocks_le h0 ((lowScales x).filter
    (fun j => (scale x j:ℝ) ≤ x*Real.sqrt (Real.log x))) (by positivity : 0 ≤ (x:ℝ)*Real.sqrt (Real.log x))
    (fun j hj => (mem_filter.mp hj).2)
  apply H.trans
  have ht := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg x) (Real.sqrt_nonneg (Real.log (x:ℝ))))
  have hsq := Real.sq_sqrt (Real.log_natCast_nonneg x)
  change _ ≤ (0+ε)*((x:ℝ)*I)*Real.log x
  nlinarith only [ht, congrArg (fun z : ℝ => ε*I*x*z) hsq]

/- The Gaussian inverse phase also occurs in this repository's GaussInverseReciprocity
and GaussModeError proofs. Here the approximation is constructed for each root
and the smooth progression mass is compared directly using the mean value theorem. -/

/-- A rational phase with denominator comparable to the square root of the prime. -/
def GaussianPhase (p r : ℕ) (b : ℕ) (v : ℤ) : Prop :=
  0 < b ∧ b^2 ≤ p ∧ p ≤ 2*b^2 ∧ |(r:ℝ)/p-(v:ℝ)/b| ≤ 1/p ∧
    ∃ a : ℤ, a^2+(b:ℤ)^2=p ∧ (r:ℤ)*b-a=p*v ∧ (b:ℤ) ∣ a*v+1

/-- Writing p as a sum of two squares gives a short rational approximation
to every actual root. The error is at most 1/p, including both choices of root. -/
theorem exists_gaussian_phase {p r : ℕ} (hp : p.Prime) (hr : r ∈ rootResidues p) :
    ∃ b : ℕ, ∃ v : ℤ, GaussianPhase p r b v := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (r:ZMod p)^2+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hr).2
  obtain ⟨u,w,hw⟩ := Nat.Prime.sq_add_sq (p:=p)
    (ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=p) (show (r:ZMod p)^2 = -1 by linear_combination hmod))
  let a := min u w
  let b := max u w
  have hab : a ≤ b := min_le_max
  have habp : a^2+b^2=p := by
    rcases le_total u w with h|h
    · simpa only [a,b,min_eq_left h,max_eq_right h] using hw
    · simpa only [a,b,min_eq_right h,max_eq_left h,add_comm] using hw
  have hb : 0 < b := by
    by_contra! hz
    have ha : a=0 := by omega
    have hb' : b=0 := by omega
    simp [ha,hb',hp.ne_zero.symm] at habp
  have hba : b^2 ≤ p := by omega
  have hpbb : p ≤ 2*b^2 := by have := Nat.pow_le_pow_left hab 2; omega
  have hc : (a:ZMod p)^2+(b:ZMod p)^2=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,ZMod.natCast_self] using congrArg (fun n : ℕ => (n:ZMod p)) habp
  have hpair : ((r:ZMod p)*b-a)*((r:ZMod p)*b+a)=0 := by
    linear_combination (b:ZMod p)^2*hmod - hc
  obtain ⟨z,hz,hm⟩ : ∃ z : ℤ, |z| = (a:ℤ) ∧ ((r:ℤ)*(b:ℤ)-z : ℤ) ≡ 0 [ZMOD (p:ℤ)] := by
    rcases mul_eq_zero.mp hpair with h|h
    · refine ⟨a,by simp,?_⟩
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      push_cast
      exact h
    · refine ⟨-(a:ℤ),by simp,?_⟩
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      push_cast
      simpa only [sub_neg_eq_add] using h
  obtain ⟨v,hv⟩ := (Int.modEq_zero_iff_dvd.mp hm)
  have hz2 : z^2+(b:ℤ)^2=p := by
    have hzz := congrArg (fun t : ℤ => t^2) hz
    change |z|^2=(a:ℤ)^2 at hzz
    rw [sq_abs] at hzz
    rw [hzz]
    exact_mod_cast habp
  have hbp : b < p := by
    by_cases h : b=1
    · simpa only [h] using hp.one_lt
    · have hb2 : 2 ≤ b := by omega
      nlinarith only [Nat.mul_le_mul_right b hb2,hba,hb]
  have hcop : IsCoprime (b:ℤ) (p:ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hb hbp)).symm)
  have hinv : (b:ℤ) ∣ z*v+1 := by
    apply hcop.dvd_of_dvd_mul_left
    refine ⟨z*r+b,?_⟩
    linear_combination -z*hv - hz2
  refine ⟨b,v,hb,hba,hpbb,?_,⟨z,hz2,hv,hinv⟩⟩
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hb0 : (0:ℝ)<b := by exact_mod_cast hb
  have he : (r:ℝ)*b-z = p*(v:ℝ) := by exact_mod_cast hv
  have he' : (r:ℝ)/p-(v:ℝ)/b = z/((p:ℝ)*b) := by
    field_simp
    linarith only [he]
  rw [he',abs_div,abs_of_pos (mul_pos hp0 hb0)]
  have hrz : |(z:ℝ)| ≤ b := by exact_mod_cast (hz.trans_le (by exact_mod_cast hab : (a:ℤ) ≤ b))
  calc _ ≤ (b:ℝ)/((p:ℝ)*b) := div_le_div_of_nonneg_right hrz (by positivity)
       _ = _ := by field_simp



private theorem classMass_finite {y s : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (hs : -1 ≤ s ∧ s ≤ 2) :
    classMass y s = ∑ k ∈ (Icc (-2:ℤ) 3), profile ((s+k)/y) := by
  apply tsum_eq_sum
  intro k hk
  apply profile_zero
  by_cases h : k < -2
  · have h' : (k:ℝ) ≤ -3 := by exact_mod_cast (show k ≤ -3 by omega)
    left
    apply (div_le_iff₀ hy).mpr
    linarith [hs.2]
  · have hh : 4 ≤ k := by
      by_contra! h'
      exact hk (mem_Icc.mpr ⟨by omega,by omega⟩)
    have h' : (4:ℝ) ≤ k := by exact_mod_cast hh
    right
    apply (le_div_iff₀ hy).mpr
    linarith [hs.1]

private theorem profile_lipschitz : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s t : ℝ, |profile s-profile t| ≤ C*|s-t| := by
  obtain ⟨C,hC⟩ := (scaled_windows 1).1
  have hd (s : ℝ) : ‖deriv profile s‖ ≤ C := by
    simpa only [div_one,pow_one,iteratedDeriv_one,Real.norm_eq_abs] using hC 1 zero_lt_one s
  refine ⟨C,(norm_nonneg _).trans (hd 0),fun s t => ?_⟩
  exact (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => ((profile_smooth 1).differentiable (by decide)).differentiableAt)
    (fun u _ => hd u) (Set.mem_univ t) (Set.mem_univ s)

/-- Replacing all the true root phases by their Gaussian rational approximations
costs at most C/x per root in the smoothed integer count, uniformly for p ≥ x. -/
theorem gaussian_class_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ x p r b : ℕ, ∀ v : ℤ,
    0 < x → x ≤ p → r < p → GaussianPhase p r b v →
    |classMass ((x:ℝ)/p) ((r:ℝ)/p) - classMass ((x:ℝ)/p) ((v:ℝ)/b)| ≤ C/x := by
  obtain ⟨D,hD,hB⟩ := profile_lipschitz
  refine ⟨6*D,by positivity,?_⟩
  intro x p r b v hx hxp hr hg
  let s := (r:ℝ)/p
  let t := (v:ℝ)/b
  let y := (x:ℝ)/p
  have hp : 0 < (p:ℝ) := by exact_mod_cast hx.trans_le hxp
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hy : 0 < y := div_pos hx' hp
  have hy1 : y ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hxp)
  have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hp.le
  have hs1 : s ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hr.le)
  have hone : 1/(p:ℝ) ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast (show 1 ≤ p by omega))
  have hab : |s-t| ≤ 1/(p:ℝ) := hg.2.2.2.1
  have ht := abs_le.mp (hab.trans hone)
  rw [classMass_finite hy hy1 ⟨by linarith only [hs0],by linarith only [hs1]⟩,
    classMass_finite hy hy1 ⟨by linarith only [hs0,ht.2],by linarith only [hs1,ht.1]⟩, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _k ∈ Icc (-2:ℤ) 3, D/(x:ℝ) := by
         refine sum_le_sum fun k _ => (hB _ _).trans ?_
         rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hy]
         calc _ ≤ D*((1/(p:ℝ))/y) := mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hab hy.le) hD
              _ = _ := by dsimp [y]; field_simp
       _ = _ := by simp [nsmul_eq_mul]; ring

def phasePair (p r : ℕ) : ℕ × ℤ := by
  classical
  exact if h : ∃ q : ℕ × ℤ, GaussianPhase p r q.1 q.2 then h.choose else (1,0)

theorem phasePair_spec {p r : ℕ} (hp : p.Prime) (hr : r ∈ rootResidues p) :
    GaussianPhase p r (phasePair p r).1 (phasePair p r).2 := by
  obtain ⟨b,v,h⟩ := exists_gaussian_phase hp hr
  have H : ∃ q : ℕ × ℤ, GaussianPhase p r q.1 q.2 := ⟨(b,v),h⟩
  simpa only [phasePair,dite_eq_left H] using H.choose_spec

def gaussianBlock (x P : ℕ) : ℝ := ∑ p ∈ Nat.primesLE (4*P), sieveWeight P p *
  ∑ r ∈ rootResidues p, classMass ((x:ℝ)/p) (((phasePair p r).2:ℝ)/(phasePair p r).1)

private theorem gaussian_block_error : ∃ K : ℝ, 0 ≤ K ∧ ∀ x P : ℕ, 0 < x → x ≤ P →
    |primeBlock x P - gaussianBlock x P| ≤ K*(P:ℝ)/x := by
  obtain ⟨C,hC,he⟩ := gaussian_class_error
  refine ⟨8*Real.log 4*C,by positivity,?_⟩
  intro x P hx hxP
  have hP : 0 < (P:ℝ) := by exact_mod_cast hx.trans_le hxP
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast hx
  let g := fun p r : ℕ => classMass ((x:ℝ)/p) (((phasePair p r).2:ℝ)/(phasePair p r).1)
  have per (p : ℕ) (hp : p.Prime) (hxp : x < p) :
      |divisorMass x p - ∑ r ∈ rootResidues p, g p r| ≤ 2*(C/x) := by
    rw [divisorMass_eq_classes hx hp.pos,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _r ∈ rootResidues p, C/x := sum_le_sum fun r hr =>
             he x p r _ _ hx hxp.le (mem_range.mp (mem_filter.mp hr).1) (phasePair_spec hp hr)
         _ = ((rootResidues p).card:ℝ)*(C/x) := by simp [nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_le_two hp) (by positivity)
  unfold primeBlock gaussianBlock
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ p ∈ Nat.primesLE (4*P), (2*(C/x))*Real.log (p:ℕ) := by
         refine sum_le_sum fun p hp => ?_
         rw [← mul_sub,abs_mul, abs_of_nonneg (show 0 ≤ sieveWeight P p from mul_nonneg (sieveWindow_nonneg _) (Real.log_natCast_nonneg p))]
         by_cases h : x < p
         · have hw := sieveWindow_le_one ((p:ℝ)/P)
           have hw' := mul_le_mul_of_nonneg_right hw (Real.log_natCast_nonneg p)
           rw [one_mul] at hw'
           exact (mul_le_mul hw' (per p (Nat.mem_primesLE.mp hp).2 h) (abs_nonneg _)
             (Real.log_natCast_nonneg p)).trans_eq (mul_comm ..)
         · have hz := sieveWindow_zero (Or.inl ((div_le_one hP).mpr
             (by exact_mod_cast (le_of_not_gt h).trans hxP)) : (p:ℝ)/P ≤ 1 ∨ 4 ≤ (p:ℝ)/P)
           simp only [sieveWeight,hz,zero_mul]
           positivity
       _ = (2*(C/x))*Chebyshev.theta (4*P:ℕ) := by rw [Chebyshev.theta_eq_sum_primesLE_log,mul_sum]
       _ ≤ _ := by
         have H := mul_le_mul_of_nonneg_left
           (Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ ((4*P:ℕ):ℝ) by positivity))
           (show 0 ≤ 2*(C/(x:ℝ)) by positivity)
         push_cast at H ⊢
         apply H.trans_eq
         ring

/-- In both full exponent ranges the actual prime blocks can be computed with
Gaussian rational phases of denominator about sqrt p. The total absolute error
is O(x^(1/6)), independently of the selected dyadic blocks. -/
theorem gaussian_range_error : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℕ, 0 < x → ∀ J : Finset ℕ,
    J ⊆ range (scaleCount x) →
    (∑ j ∈ J, |primeBlock x (scale x j)-gaussianBlock x (scale x j)|) ≤
      K*(x:ℝ)^(1/6:ℝ) := by
  obtain ⟨B,hB,h⟩ := gaussian_block_error
  refine ⟨2*B,by positivity,?_⟩
  intro x hx J hJ
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast hx
  by_cases hn : J.Nonempty
  · let t := J.max' hn
    have ht : t ∈ J := J.max'_mem hn
    have hs : J ⊆ range (t+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (J.le_max' j hj))
    have h6 := (scale_in_range hx).mp (mem_range.mp (hJ ht))
    have hpow : (2^t)^6 ≤ x := by
      rw [scale, mul_pow, show x^7=x*x^6 by ring,
        mul_le_mul_iff_left₀ (by positivity : 0 < x^6)] at h6
      exact h6
    have hsix : (2:ℝ)^t ≤ (x:ℝ)^(1/6:ℝ) := by
      have hh := Real.rpow_le_rpow (by positivity : 0 ≤ ((2:ℝ)^t)^6)
        (by exact_mod_cast hpow : ((2:ℝ)^t)^6 ≤ x) (by norm_num : (0:ℝ) ≤ (6:ℝ)⁻¹)
      rw [one_div]
      exact (Real.pow_rpow_inv_natCast (by positivity : 0 ≤ (2:ℝ)^t) (by decide : (6:ℕ) ≠ 0)).symm.le.trans hh
    calc _ ≤ ∑ j ∈ J, (B/(x:ℝ))*(scale x j:ℝ) := by
           refine sum_le_sum fun j _ => (h x (scale x j) hx (Nat.le_mul_of_pos_left _ (by positivity))).trans_eq ?_
           ring
         _ ≤ ∑ j ∈ range (t+1), (B/(x:ℝ))*(scale x j:ℝ) :=
           sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)
         _ = (B/(x:ℝ))*((scale x (t+1):ℝ)-x) := by rw [← mul_sum,sum_scales]
         _ ≤ _ := by
           have he : (B/(x:ℝ))*((scale x (t+1):ℝ)-x) = 2*B*(2:ℝ)^t-B := by
             push_cast [scale,pow_succ]
             field_simp
           rw [he]
           linarith only [hB,mul_le_mul_of_nonneg_left hsix (show 0 ≤ 2*B by positivity)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

end
end QuadraticMidSmallUniform
