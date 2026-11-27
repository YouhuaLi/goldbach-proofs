import Mathlib
import Conjectures.QuadraticPrimes.FirstFactorEdgeBands

/- The finite sieve and its two-root bound come from FirstFactorEdgeBands and
the switched cofactor proof it incorporates. The reciprocal estimates use
Abel summation and the prime number theorem in progressions from Mathlib. -/
namespace Conjectures.QuadraticPrimes.MiddleFirstFactorSwitchedBudgetAux

open Finset QuadraticFirstFactorEdges
noncomputable section
open scoped Classical

def block (x : ℕ) := Ioc (x / 2) x
def cut (x : ℕ) := Nat.nthRoot 5 (x^2)
def terminal (x z : ℕ) := 4*x^2+1 ≤ z^3 ∧ (z-1)^3 < 4*x^2+1
def rough (x u : ℕ) := ((block x).filter fun k => u < (value k).minFac).card
def count (x l u : ℕ) := ((block x).filter fun k => l < (value k).minFac ∧ (value k).minFac ≤ u).card
def hits (x : ℕ) (P : Finset ℕ) := (block x).filter fun k => (value k).minFac ∈ P
def primeBand (l u : ℕ) := (Ioc l u).filter Nat.Prime

theorem fac_prime {x k : ℕ} (hk : k ∈ block x) : (value k).minFac.Prime := by
  have hw := mem_Ioc.mp hk
  have hp : 0 < k^2 := pow_pos (by omega) _
  exact Nat.minFac_prime (by unfold value; omega)

theorem hits_primeBand (x l u : ℕ) : (hits x (primeBand l u)).card = count x l u := by
  unfold hits count
  congr 1
  ext k
  simp only [mem_filter,primeBand,mem_Ioc]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fac_prime h.1⟩⟩

theorem rough_partition (x l u : ℕ) (h : l ≤ u) :
    rough x l = count x l u + rough x u := by
  let R := (block x).filter fun k => l < (value k).minFac
  have H := R.card_filter_add_card_filter_not (fun k => (value k).minFac ≤ u)
  have A : R.filter (fun k => (value k).minFac ≤ u) =
      (block x).filter (fun k => l < (value k).minFac ∧ (value k).minFac ≤ u) := by
    ext k
    simp [R,and_assoc]
  have B : R.filter (fun k => ¬(value k).minFac ≤ u) =
      (block x).filter (fun k => u < (value k).minFac) := by
    ext k
    simp only [R, mem_filter, not_le]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,h.trans_lt t.2⟩,t.2⟩⟩
  rw [A,B] at H
  exact H.symm

theorem first_factor_split (x l t u : ℕ) (hlt : l ≤ t) (htu : t ≤ u) :
    count x l u = count x l t + count x t u := by
  have A := rough_partition x l t hlt
  have B := rough_partition x t u htu
  have C := rough_partition x l u (hlt.trans htu)
  omega

theorem sizes {x z : ℕ} (hx : 32 ≤ x) (hz : terminal x z) :
    2*cut x ≤ z ∧ z ≤ x ∧ 0 < Real.log (cut x : ℝ) ∧
      Real.log (x:ℝ) ≤ 5*Real.log (cut x:ℝ) := by
  have ⟨_,_,hu,hl⟩ := edge_band_bounds (z := cut x) hx (Or.inl rfl)
  have h5 : (cut x)^5 ≤ x^2 := Nat.pow_nthRoot_le (.inl (by decide))
  have h2 := Nat.pow_le_pow_left (show 2 ≤ cut x by omega) 2
  have h8 : (2*cut x)^3 ≤ 4*x^2 := calc
    _ = 8*(cut x)^3 := by ring
    _ ≤ 4*((cut x)^2*(cut x)^3) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 4*(cut x)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 h5
  have hzx : 4*x^2+1 ≤ x^3 := by
    have h := Nat.mul_le_mul_right (x^2) hx
    have h' := Nat.pow_le_pow_left hx 2
    nlinarith only [h,h']
  have hlow := hz.1
  have hhigh := hz.2
  refine ⟨?_,?_,Real.log_pos (by exact_mod_cast hu),hl⟩
  · by_contra! hn
    have := Nat.pow_lt_pow_left hn (by decide : 3 ≠ 0)
    omega
  · by_contra! hn
    have := Nat.pow_le_pow_left (show x ≤ z-1 by omega) 3
    omega

/-- Every pair of thresholds splits the original count without loss. -/
theorem mass_identity {x z : ℕ} (hx : 32 ≤ x) (hz : terminal x z) :
    rough x (cut x) = count x (cut x) (2*cut x) + count x (2*cut x) z + rough x z := by
  have A := rough_partition x (cut x) (2*cut x) (by omega)
  have B := rough_partition x (2*cut x) z (sizes hx hz).1
  omega

def point (k : ℕ) : Σ _p : ℕ, Σ _r : ℕ, ℕ :=
  let p := (value k).minFac
  ⟨p,k % p,k / p⟩

def back (w : Σ _p : ℕ, Σ _r : ℕ, ℕ) := w.1*w.2.2+w.2.1

theorem back_point (k : ℕ) : back (point k) = k := by
  simpa only [back,point,Nat.add_comm] using Nat.mod_add_div k (value k).minFac

/-- Exact switch into the two root progressions of the least prime factor. -/
theorem exact_switch (x : ℕ) (P : Finset ℕ) :
    (hits x P).card = ∑ p ∈ P, ∑ r ∈ roots p, (switchedHits x p r).card := by
  let S := P.sigma fun p => (roots p).sigma fun r => switchedHits x p r
  have mem (k : ℕ) (hk : k ∈ hits x P) : point k ∈ S := by
    obtain ⟨hw,hm⟩ := mem_filter.mp hk
    have hp := fac_prime hw
    have hi := mem_Ioc.mp hw
    let p := (value k).minFac
    have hd : p ∣ value k := Nat.minFac_dvd _
    have hr : k % p ∈ roots p := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩
      have H := Nat.mod_modEq k p
      have hv : value (k % p) ≡ value k [MOD p] :=
        ((Nat.ModEq.refl 4).mul (H.pow 2)).add (Nat.ModEq.refl 1)
      simpa [Nat.ModEq] using hv.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    have ht : k/p ∈ switchedHits x p (k % p) := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self ..).trans hi.2)),?_⟩
      change x < 2*(p*(k/p)+k % p) ∧ p*(k/p)+k % p ≤ x ∧ (value (p*(k/p)+k % p)).minFac = p
      rw [show p*(k/p)+k % p=k from back_point k]
      exact ⟨by omega,hi.2,rfl⟩
    exact mem_sigma.mpr ⟨hm,mem_sigma.mpr ⟨hr,ht⟩⟩
  have rev (w : Σ _p : ℕ, Σ _r : ℕ, ℕ) (hw : w ∈ S) : back w ∈ hits x P ∧ point (back w) = w := by
    obtain ⟨p,r,t⟩ := w
    obtain ⟨hp,hr⟩ := mem_sigma.mp hw
    obtain ⟨hr,ht⟩ := mem_sigma.mp hr
    have hrl := mem_range.mp (mem_filter.mp hr).1
    obtain ⟨_,hl,hu,hfac⟩ := mem_filter.mp ht
    change r < p at hrl
    change x < 2*(p*t+r) at hl
    change p*t+r ≤ x at hu
    change (value (p*t+r)).minFac = p at hfac
    have hp0 : 0 < p := by omega
    change (p*t+r ∈ hits x P) ∧ point (p*t+r) = ⟨p,r,t⟩
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,by rw [hfac]; exact hp⟩,?_⟩
    simp only [point,hfac]
    have hm : (p*t+r) % p = r := by simp [Nat.mod_eq_of_lt hrl]
    have hd : (p*t+r)/p = t := by rw [Nat.add_comm,Nat.add_mul_div_left _ _ hp0,Nat.div_eq_of_lt hrl,zero_add]
    rw [hm,hd]
  have eq : (hits x P).card = S.card := by
    apply le_antisymm
    · exact card_le_card_of_injOn point mem (show Function.LeftInverse back point from back_point).injective.injOn
    · apply card_le_card_of_injOn back (fun w hw => (rev w hw).1)
      intro a ha b hb h
      calc a = point (back a) := (rev a ha).2.symm
           _ = point (back b) := congrArg point h
           _ = b := (rev b hb).2
  simpa only [S,card_sigma] using eq

/-- The same sieve constant works for any subset of admissible first factors,
so the two sides of the square root can be estimated separately. -/
theorem switched_majorant :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → terminal x z →
    ∀ P : Finset ℕ, P ⊆ primeBand (2*cut x) z →
      ((hits x P).card : ℝ) ≤ (2*C*x/Real.log x) * ∑ p ∈ P, 1/(p:ℝ) := by
  obtain ⟨C,hC,N,hS⟩ := Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieve
  refine ⟨C,hC,max N 32,?_⟩
  intro x z hx hz P hP
  obtain ⟨_,hzhi,_,_⟩ := edge_band_bounds ((le_max_right ..).trans hx) (Or.inr hz)
  have hx32 : 32 ≤ x := (le_max_right ..).trans hx
  have hl := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ)<x)
  have hmain (p : ℕ) (hp : p ∈ P) :
      (∑ r ∈ roots p, ((switchedHits x p r).card:ℝ)) ≤ (2*C*x/Real.log x)*(1/(p:ℝ)) := by
    obtain ⟨hb,hpr⟩ := mem_filter.mp (hP hp)
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hb
    have hprR : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    calc
      _ ≤ ∑ _r ∈ roots p, C*x/(p*Real.log x) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
        exact hS x p r ((le_max_left ..).trans hx) hpr
          (show cut x < p by omega) (show p ≤ 5*Nat.nthRoot 3 (x^2) by omega)
          (mem_range.mp hr1) hr2
      _ = ((roots p).card:ℝ)*(C*x/(p*Real.log x)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 2*(C*x/(p*Real.log x)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast roots_card_le_two hpr) (by positivity)
      _ = _ := by field_simp
  rw [exact_switch]
  push_cast
  exact (sum_le_sum hmain).trans_eq (mul_sum ..).symm

theorem reciprocal_cap {x z : ℕ} (hx : 32 ≤ x) (hz : terminal x z)
    {P : Finset ℕ} (hP : P ⊆ primeBand (2*cut x) z) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤ 10 := by
  obtain ⟨_,hzx,hu,hl⟩ := sizes hx hz
  have logx : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have sub : P ⊆ x.primesLE := by
    intro p hp
    obtain ⟨hb,hpr⟩ := mem_filter.mp (hP hp)
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hb).2.trans hzx,hpr⟩
  have H : (∑ p ∈ P, 1/(p:ℝ))*Real.log (cut x:ℝ) ≤ 2*Real.log x := calc
    _ = ∑ p ∈ P, (1/(p:ℝ))*Real.log (cut x:ℝ) := sum_mul ..
    _ ≤ ∑ p ∈ P, Real.log (p:ℝ)/(p:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h,hpr⟩ := mem_filter.mp (hP hp)
      have hh := (mem_Ioc.mp h).1
      have huN := (edge_band_bounds (z := cut x) hx (Or.inl rfl)).2.2.1
      have pos : 0 < (cut x:ℝ) := by exact_mod_cast (show 0 < cut x by omega)
      have hlog : Real.log (cut x:ℝ) ≤ Real.log (p:ℝ) := Real.log_le_log pos (by exact_mod_cast (show cut x ≤ p by omega))
      rw [one_div, mul_comm,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)
    _ ≤ ∑ p ∈ x.primesLE, Real.log (p:ℝ)/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ _ := Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.CentralSelberg.weighted_harmonic _ (by omega)
  exact (le_of_mul_le_mul_right (H.trans (by linarith only [hl] : 2*Real.log (x:ℝ) ≤ 10*Real.log (cut x:ℝ))) hu)

theorem full_range_upper :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → terminal x z →
      (count x (2*cut x) z : ℝ) ≤ B*x/Real.log x := by
  obtain ⟨C,hC,N,hS⟩ := switched_majorant
  refine ⟨20*C,by positivity,max N 32,?_⟩
  intro x z hx hz
  have hx32 : 32 ≤ x := (le_max_right ..).trans hx
  have hl := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ)<x)
  let P := primeBand (2*cut x) z
  have H := hS x z ((le_max_left ..).trans hx) hz P (by intro p hp; exact hp)
  rw [← hits_primeBand]
  calc
    _ ≤ _ := H
    _ ≤ (2*C*x/Real.log x)*10 := mul_le_mul_of_nonneg_left (reciprocal_cap hx32 hz (P:=P) (by intro p hp; exact hp)) (by positivity)
    _ = _ := by ring

def Budget := ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → terminal x z →
  (count x (2*cut x) z : ℝ) ≤ a*rough x (cut x)

def TerminalShare := ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → terminal x z →
  d*rough x (cut x) ≤ (rough x z : ℝ)

/-- A lower bound for the part surviving the terminal sieve suffices with
no absolute lower bound on the original rough count. -/
theorem budget_of_terminal (h : TerminalShare) : Budget := by
  obtain ⟨d,hd,N,hD⟩ := h
  let e := min d 1
  have he : 0 < e := lt_min hd zero_lt_one
  refine ⟨1-e,sub_nonneg.mpr (min_le_right ..),by linarith,max N 32,?_⟩
  intro x z hx hz
  have H := hD x z ((le_max_left ..).trans hx) hz
  have id : (rough x (cut x):ℝ) = (count x (cut x) (2*cut x):ℝ) + count x (2*cut x) z + rough x z := by
    exact_mod_cast mass_identity ((le_max_right ..).trans hx) hz
  have mono := mul_le_mul_of_nonneg_right (show e ≤ d from min_le_left ..) (Nat.cast_nonneg (rough x (cut x)) (α:=ℝ))
  nlinarith only [id,mono,H,Nat.cast_nonneg (count x (cut x) (2*cut x)) (α:=ℝ)]

/-- The lower edge contributes an arbitrarily small fraction once the initial
sieve has a positive lower bound on the prescribed scale. -/
theorem lower_edge_negligible
    (hinit : ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x ≥ X,
      c*x/Real.log x ≤ (rough x (cut x):ℝ)) {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ x ≥ N, (count x (cut x) (2*cut x):ℝ) ≤ e*rough x (cut x) := by
  obtain ⟨c,hc,X,hR⟩ := hinit
  obtain ⟨C,hC,M,hE⟩ := Conjectures.QuadraticPrimes.FirstFactorEdgeBands
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/(e*c))
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp hL
  refine ⟨max (max X M) (max L 2),?_⟩
  intro x hx
  have hX := (le_max_left X M).trans ((le_max_left ..).trans hx)
  have hM := (le_max_right X M).trans ((le_max_left ..).trans hx)
  have hLb := hL x ((le_max_left L 2).trans ((le_max_right ..).trans hx))
  have hx2 : 2 ≤ x := (le_max_right L 2).trans ((le_max_right ..).trans hx)
  have lx := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ)<x)
  have hl : C ≤ Real.log (x:ℝ)*(e*c) := (div_le_iff₀ (mul_pos he hc)).mp hLb
  have HE := hE x (cut x) hM (Or.inl rfl)
  have HM : C*x/(Real.log x)^2 ≤ e*(c*x/Real.log x) := by
    apply (div_le_iff₀ (sq_pos_of_pos lx)).2
    calc C*x ≤ (Real.log (x:ℝ)*(e*c))*x := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
         _ = _ := by field_simp
  exact HE.trans (HM.trans (mul_le_mul_of_nonneg_left (hR x hX) he.le))

theorem budget_iff_terminal
    (hinit : ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x ≥ X,
      c*x/Real.log x ≤ (rough x (cut x):ℝ)) : Budget ↔ TerminalShare := by
  refine ⟨?_,budget_of_terminal⟩
  rintro ⟨a,ha,ha1,N,hM⟩
  let d := (1-a)/2
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨X,hE⟩ := lower_edge_negligible hinit hd
  refine ⟨d,hd,max (max N X) 32,?_⟩
  intro x z hx hz
  have HM := hM x z ((le_max_left N X).trans ((le_max_left ..).trans hx)) hz
  have HE := hE x ((le_max_right N X).trans ((le_max_left ..).trans hx))
  have H : (rough x (cut x):ℝ) = (count x (cut x) (2*cut x):ℝ) + count x (2*cut x) z + rough x z := by
    exact_mod_cast mass_identity ((le_max_right ..).trans hx) hz
  dsimp [d] at HE ⊢
  linarith only [H,HM,HE]

def splitBand (l u : ℕ) := (primeBand l u).filter fun p => p ≡ 1 [MOD 4]

theorem least_split {x k : ℕ} (hk : k ∈ block x) : (value k).minFac ≡ 1 [MOD 4] := by
  let p := (value k).minFac
  have hp : p.Prime := fac_prime hk
  have hd : p ∣ (2*k)^2+1 := by
    convert Nat.minFac_dvd (value k) using 1
    unfold value
    ring
  have hp2 : p ≠ 2 := by
    intro HH
    rw [HH] at hd
    have h : (2*k)^2+1 = 2*(2*k^2)+1 := by ring
    rw [h] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hh : (((2*k : ℕ):ZMod p))^2 = -1 := by
    have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hc ⊢
    linear_combination hc
  have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_one hh
  obtain ⟨s,hs⟩ := hp.odd_of_ne_two hp2
  change p % 4 = 1
  omega

theorem count_split (x l u : ℕ) : count x l u = (hits x (splitBand l u)).card := by
  rw [← hits_primeBand]
  congr 1
  ext k
  simp only [hits,splitBand,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2,least_split h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem square_root_between {x z : ℕ} (hx : 1024 ≤ x) (hz : terminal x z) :
    2*cut x ≤ x.sqrt ∧ x.sqrt ≤ z := by
  have hu : (cut x)^5 ≤ x^2 := Nat.pow_nthRoot_le (.inl (by decide))
  have h5 : ((2*cut x)^2)^5 ≤ x^5 := calc
    _ = 1024*((cut x)^5)^2 := by ring
    _ ≤ 1024*((x^2)^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ ≤ x*((x^2)^2) := Nat.mul_le_mul_right _ hx
    _ = _ := by ring
  have hs : (2*cut x)^2 ≤ x := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)).not_ge h5
  have hsq : x.sqrt^2 ≤ x := by
    simpa only [pow_two] using (Nat.le_sqrt.mp (le_refl x.sqrt))
  have hx1 := Nat.sqrt_le_self x
  have h3 : x.sqrt^3 ≤ x^2 := calc
    _ = x.sqrt^2*x.sqrt := by ring
    _ ≤ x*x := Nat.mul_le_mul hsq hx1
    _ = _ := by ring
  have hcut := hz.1
  refine ⟨Nat.le_sqrt.mpr (by simpa only [pow_two] using hs),?_⟩
  by_contra! h
  have := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  omega

/-- Both sides of the square root use the same constant and separate sums
over first factors congruent to one modulo four. -/
theorem two_piece_majorant :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℕ, ∀ x z : ℕ, X ≤ x → terminal x z →
    count x (2*cut x) z = count x (2*cut x) x.sqrt + count x x.sqrt z ∧
    ∀ l u : ℕ, 2*cut x ≤ l → u ≤ z →
      (count x l u : ℝ) ≤ (2*C*x/Real.log x)*(∑ p ∈ splitBand l u, 1/(p:ℝ)) := by
  obtain ⟨C,hC,N,hS⟩ := switched_majorant
  refine ⟨C,hC,max N 1024,?_⟩
  intro x z hx hz
  obtain ⟨h1,h2⟩ := square_root_between ((le_max_right ..).trans hx) hz
  refine ⟨first_factor_split x _ _ _ h1 h2,?_⟩
  intro l u hl hu
  rw [count_split]
  apply hS x z ((le_max_left ..).trans hx) hz
  intro p hp
  obtain ⟨hp,_⟩ := mem_filter.mp hp
  obtain ⟨hp,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl.trans_lt ha,hb.trans hu⟩,hr⟩

open MeasureTheory Filter

def primeIndicator (p : ℕ) : ℝ := if p.Prime ∧ p ≡ 1 [MOD 4] then 1 else 0

def primeCount (t : ℝ) : ℝ := ∑ p ∈ Icc 0 ⌊t⌋₊, primeIndicator p

theorem primeCount_eq (t : ℝ) : primeCount t =
    (((Ioc 0 ⌊t⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD 4]).card:ℝ) := by
  unfold primeCount primeIndicator
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp [Nat.not_prime_zero]

theorem primeCount_eventual {K : ℝ} (hK : 1/2 < K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ t ≥ T, primeCount t ≤ K*t/Real.log t := by
  have hp := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q:=4) (a:=1) (by decide)
  have hl : Filter.Tendsto (fun t : ℝ => primeCount t * Real.log t / t) atTop (nhds (1/2)) := by
    simpa only [primeCount_eq,show Nat.totient 4 = 2 by decide,Nat.cast_ofNat,one_div] using hp
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hl.eventually_lt_const hK)
  refine ⟨max 2 T,le_max_left ..,?_⟩
  intro t ht
  have ht2 := (le_max_left 2 T).trans ht
  have H := hT t ((le_max_right ..).trans ht)
  exact (le_div_iff₀ (Real.log_pos (by linarith))).mpr ((div_lt_iff₀ (by linarith : 0 < t)).mp H).le

/-- Abel summation on an arbitrary interval of split primes, with the
coefficient from the prime number theorem in the progression one modulo four. -/
theorem reciprocal_loglog {K : ℝ} (hK : 1/2 < K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ l u : ℕ, T ≤ l → l ≤ u →
      (∑ p ∈ splitBand l u, 1/(p:ℝ)) ≤
      K*(1/Real.log u + Real.log (Real.log u) - Real.log (Real.log l)) := by
  obtain ⟨T,hT,hP⟩ := primeCount_eventual hK
  refine ⟨T,hT,?_⟩
  intro l u hl hlu
  have hab : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have h1 : 1 < (l:ℝ) := by linarith
  have lpos := zero_lt_one.trans h1
  have upos := lpos.trans_le hab
  have hp : ∀ t ∈ Set.Icc (l:ℝ) u, 0 < t := fun t ht => lpos.trans_le ht.1
  have hlog : ∀ t ∈ Set.Icc (l:ℝ) u, 0 < Real.log t := fun t ht => Real.log_pos (h1.trans_le ht.1)
  have hc : ContinuousOn (fun t:ℝ => (t^2)⁻¹) (Set.Icc (l:ℝ) u) :=
    (continuous_pow 2).continuousOn.inv₀ fun t ht => pow_ne_zero _ (hp t ht).ne'
  have hd : IntegrableOn (deriv (fun t:ℝ => t⁻¹)) (Set.Icc (l:ℝ) u) := by
    rw [deriv_inv']
    exact hc.neg.integrableOn_Icc
  have ab := sum_mul_eq_sub_sub_integral_mul' primeIndicator (f:=fun t:ℝ => t⁻¹)
    hlu (fun t ht => differentiableAt_inv (hp t ht).ne') hd
  have hsum : (∑ p ∈ Ioc l u, (p:ℝ)⁻¹*primeIndicator p) = ∑ p ∈ splitBand l u, 1/(p:ℝ) := by
    simp [splitBand,primeBand,primeIndicator, sum_filter, mul_ite,one_div,ite_and]
  have pc (w : ℕ) : ∑ p ∈ Icc 0 w, primeIndicator p = primeCount w := by simp [primeCount]
  rw [hsum,pc u,pc l] at ab
  simp only [deriv_inv,neg_mul,integral_neg,sub_neg_eq_add] at ab
  change (∑ p ∈ splitBand l u, 1/(p:ℝ)) = _ - _ +
    ∫ t in Set.Ioc (l:ℝ) u, (t^2)⁻¹*primeCount t at ab
  have hit : IntervalIntegrable (fun t:ℝ => (t^2)⁻¹*primeCount t) volume l u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact integrableOn_mul_sum_Icc primeIndicator lpos.le hc.integrableOn_Icc
  have cont : ContinuousOn (fun t:ℝ => (t*Real.log t)⁻¹) (Set.Icc (l:ℝ) u) :=
    (continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht => (hp t ht).ne'))).inv₀
      (fun t ht => mul_ne_zero (hp t ht).ne' (hlog t ht).ne')
  have hji : IntervalIntegrable (fun t:ℝ => (t*Real.log t)⁻¹) volume l u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr cont.integrableOn_Icc
  have integral : (∫ t in (l:ℝ)..u, (t^2)⁻¹*primeCount t) ≤
      K*(Real.log (Real.log u)-Real.log (Real.log l)) := by
    calc _ ≤ ∫ t in (l:ℝ)..u, K*(t*Real.log t)⁻¹ := by
          apply intervalIntegral.integral_mono_on hab hit (hji.const_mul _)
          intro t ht
          have ht0 := hp t ht
          have htlog := hlog t ht
          calc _ ≤ (t^2)⁻¹*(K*t/Real.log t) := mul_le_mul_of_nonneg_left (hP t (hl.trans ht.1)) (by positivity)
               _ = _ := by field_simp
         _ = _ := by
           rw [intervalIntegral.integral_const_mul]
           congr 1
           apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t:ℝ => Real.log (Real.log t)) _ hji
           intro t ht
           rw [Set.uIcc_of_le hab] at ht
           have dh : HasDerivAt (fun y:ℝ => Real.log (Real.log y)) ((Real.log t)⁻¹*t⁻¹) t :=
             (Real.hasDerivAt_log (hlog t ht).ne').comp t (Real.hasDerivAt_log (hp t ht).ne')
           simpa only [mul_inv_rev,mul_comm] using dh
  have last : (u:ℝ)⁻¹*primeCount u ≤ K/Real.log u := calc
    _ ≤ (u:ℝ)⁻¹*(K*u/Real.log u) := mul_le_mul_of_nonneg_left (hP u (hl.trans hab)) (by positivity)
    _ = _ := by field_simp
  have first : 0 ≤ (l:ℝ)⁻¹*primeCount l := by rw [primeCount_eq]; positivity
  rw [← intervalIntegral.integral_of_le hab] at ab
  rw [ab]
  calc _ ≤ K/Real.log u + K*(Real.log (Real.log u)-Real.log (Real.log l)) :=
          by exact add_le_add ((sub_le_self _ first).trans last) integral
       _ = _ := by ring

/-- Finite upper bound at every subinterval of the full middle range.
The endpoints can be chosen on either side of the square root. -/
theorem logarithmic_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1/2 < K → ∃ X : ℕ, ∀ x z : ℕ, X ≤ x → terminal x z →
    ∀ l u : ℕ, 2*cut x ≤ l → l ≤ u → u ≤ z →
    (count x l u:ℝ) ≤ (2*C*x/Real.log x)*K*
      (1/Real.log u + Real.log (Real.log u)-Real.log (Real.log l)) := by
  obtain ⟨C,hC,N,hM⟩ := two_piece_majorant
  refine ⟨C,hC,?_⟩
  intro K hK
  obtain ⟨T,_,hT⟩ := reciprocal_loglog hK
  obtain ⟨t,ht⟩ := exists_nat_ge T
  refine ⟨max (max N 32) (t^5),?_⟩
  intro x z hx hz l u hl hlu hu
  have hN := (le_max_left N 32).trans ((le_max_left ..).trans hx)
  have hx32 := (le_max_right N 32).trans ((le_max_left ..).trans hx)
  have hxpos : 1 ≤ x := by omega
  have hsq : x ≤ x^2 := by simpa using pow_le_pow_right₀ hxpos (show 1 ≤ 2 by decide)
  have htcut : t ≤ cut x := (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr
    (((le_max_right ..).trans hx).trans hsq)
  have hlT : T ≤ l := ht.trans (by exact_mod_cast (show t ≤ l by omega))
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ) < x)
  have H := ((hM x z hN hz).2 l u hl hu).trans
    (mul_le_mul_of_nonneg_left (hT l u hlT hlu) (by positivity))
  simpa only [mul_assoc] using H

theorem endpoint_logs {x z : ℕ} (hx : 32 ≤ x) (hz : terminal x z) :
    1/Real.log z + Real.log (Real.log z) - Real.log (Real.log ((2*cut x:ℕ):ℝ)) ≤
    Real.log (5/3:ℝ) + (3+Real.log 32)/(2*Real.log x) := by
  let l := 2*cut x
  have hu := (edge_band_bounds (z:=cut x) hx (Or.inl rfl)).2.2.1
  have hl1 : 1 < l := by dsimp [l]; omega
  have hz1 : 1 < z := hl1.trans_le (sizes hx hz).1
  have hlP := Real.log_pos (by exact_mod_cast hl1 : (1:ℝ)<l)
  have hzP := Real.log_pos (by exact_mod_cast hz1 : (1:ℝ)<z)
  have hxP := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ)<x)
  have xx := Nat.lt_pow_nthRoot_add_one (by decide : 5 ≠ 0) (x^2)
  change x^2 < (cut x+1)^5 at xx
  have lo : x^2 ≤ l^5 := xx.le.trans (Nat.pow_le_pow_left (show cut x+1 ≤ l by dsimp [l]; omega) 5)
  have A : 2*Real.log x ≤ 5*Real.log l := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : 0 < (x:ℝ)^2)
      (by exact_mod_cast lo : (x:ℝ)^2 ≤ (l:ℝ)^5)
  have zz := hz.2
  have B0 : z^3 ≤ 32*x^2 := calc
    _ ≤ (2*(z-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*(z-1)^3 := by ring
    _ ≤ 8*(4*x^2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have xnon : (x:ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have B : 3*Real.log z ≤ Real.log 32 + 2*Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num : (32:ℝ)≠0) (pow_ne_zero 2 xnon)]
      using Real.log_le_log (by positivity : 0 < (z:ℝ)^3) (by exact_mod_cast B0 : (z:ℝ)^3 ≤ 32*(x:ℝ)^2)
  have zgt := hz.1
  have C : 2*Real.log x ≤ 3*Real.log z := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity : 0 < (x:ℝ)^2)
      (by exact_mod_cast (show x^2 ≤ z^3 by omega) : (x:ℝ)^2 ≤ (z:ℝ)^3)
  let t := Real.log 32/(2*Real.log x)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have q : Real.log (z:ℝ)/Real.log l ≤ (5/3)*(1+t) := by
    apply (div_le_iff₀ hlP).mpr
    calc _ ≤ (Real.log 32 + 2*Real.log x)/3 := by linarith
         _ = (5/3)*(1+t)*(2*Real.log x/5) := by dsimp [t]; field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [A]) (by positivity)
  have d := Real.log_le_log (div_pos hzP hlP) q
  rw [Real.log_div hzP.ne' hlP.ne',Real.log_mul (by norm_num) (by positivity : (1:ℝ)+t ≠ 0)] at d
  have small := Real.log_le_sub_one_of_pos (show 0 < 1+t by positivity)
  have recip : 1/Real.log (z:ℝ) ≤ 3/(2*Real.log x) :=
    (div_le_div_iff₀ hzP (by positivity)).mpr (by linarith only [C])
  change 1/Real.log (z:ℝ) + Real.log (Real.log z) - Real.log (Real.log l) ≤ _
  have total : 3/(2*Real.log x)+t = (3+Real.log 32)/(2*Real.log x) := by dsimp [t]; ring
  rw [← total]
  linarith only [d,small,recip]

theorem whole_band_coefficient :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1/2 < K → ∃ X : ℕ, ∀ x z : ℕ,
      X ≤ x → terminal x z → (count x (2*cut x) z:ℝ) ≤
        (2*C*x/Real.log x)*K*(Real.log (5/3:ℝ)+(3+Real.log 32)/(2*Real.log x)) := by
  obtain ⟨C,hC,hB⟩ := logarithmic_majorant
  refine ⟨C,hC,?_⟩
  intro K hK
  obtain ⟨X,hX⟩ := hB K hK
  refine ⟨max X 32,?_⟩
  intro x z hx hz
  have hx32 := (le_max_right X 32).trans hx
  have hl := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ)<x)
  have hK0 : 0 < K := by linarith
  exact (hX x z ((le_max_left ..).trans hx) hz _ _ le_rfl (sizes hx32 hz).1 le_rfl).trans
    (mul_le_mul_of_nonneg_left (endpoint_logs hx32 hz) (by positivity))

end
end Conjectures.QuadraticPrimes.MiddleFirstFactorSwitchedBudgetAux
