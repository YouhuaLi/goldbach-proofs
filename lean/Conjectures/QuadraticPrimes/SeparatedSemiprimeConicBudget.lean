import Mathlib
import Conjectures.QuadraticPrimes.FirstFactorEdgeBands
import Conjectures.QuadraticPrimes.NearEqualSemiprimeCount
import Conjectures.QuadraticPrimes.SemiprimeGapConicBijection

namespace Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux

open Finset
noncomputable section
open scoped Classical

def value (k : ℕ) := 4*k^2+1
def lowerCut (x : ℕ) := Nat.nthRoot 5 (x^2)
def gapCut (x : ℕ) := x / (Nat.log 2 (2+x))^2
def window (x : ℕ) := Ioc (x/2) x
def rough (x : ℕ) := (window x).filter fun k => lowerCut x < (value k).minFac
def separated (x z : ℕ) := (window x).filter fun k =>
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*z<p ∧ p<q ∧ gapCut x<q-p ∧ value k=p*q
def middle (x z : ℕ) := (window x).filter fun k =>
  2*lowerCut x < (value k).minFac ∧ (value k).minFac ≤ z
def isCut (x z : ℕ) := 4*x^2+1 ≤ z^3 ∧ (z-1)^3 < 4*x^2+1

theorem cutoff_order {x z : ℕ} (hz : isCut x z) : lowerCut x ≤ z := by
  let u := lowerCut x
  have hu : u^5 ≤ x^2 := Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
  have hu3 : u^3 ≤ u^5 := by
    by_cases h : u=0
    · simp [h]
    · exact pow_le_pow_right₀ (by omega) (by decide)
  by_contra! h
  have H := Nat.pow_le_pow_left h.le 3
  change z^3 ≤ u^3 at H
  have := hz.1
  omega

theorem small_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q) :
    (p*q).minFac = p := by
  have hne : p*q≠1 := by
    have h1 := hp.two_le
    have h2 := hq.two_le
    nlinarith
  have hf := Nat.minFac_prime hne
  have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hf.dvd_or_dvd (Nat.minFac_dvd (p*q)) with h|h
  · exact ((Nat.Prime.dvd_iff_eq hp hf.ne_one).mp h).symm
  · have := (Nat.Prime.dvd_iff_eq hq hf.ne_one).mp h
    omega

theorem middle_add_separated (x z : ℕ) (hz : isCut x z) :
    (middle x z).card + (separated x z).card ≤ (rough x).card := by
  have hs (k : ℕ) (hk : k ∈ separated x z) :
      k ∈ window x ∧ 2*z < (value k).minFac := by
    obtain ⟨hw,p,q,hp,hq,hz,hpq,_,hv⟩ := mem_filter.mp hk
    exact ⟨hw,by rwa [hv,small_factor hp hq hpq]⟩
  have hdis : Disjoint (middle x z) (separated x z) := by
    apply disjoint_left.mpr
    intro k hm hu
    have h := (mem_filter.mp hm).2.2
    have h' := (hs k hu).2
    omega
  rw [← card_union_of_disjoint hdis]
  apply card_le_card
  intro k hk
  rcases mem_union.mp hk with hm|hu
  · obtain ⟨hw,h,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hw,by omega⟩
  · obtain ⟨hw,h⟩ := hs k hu
    have h' := cutoff_order hz
    exact mem_filter.mpr ⟨hw,by omega⟩

/-- Either the middle loss is uniformly small, or the separated loss is small
on unbounded scales. Both cases use the same split of the available mass. -/
theorem budget_dichotomy (a : ℝ) :
    (∃ N : ℕ, ∀ x z : ℕ, N ≤ x → isCut x z →
      ((middle x z).card : ℝ) ≤ a*(rough x).card) ∨
    (∀ N : ℕ, ∃ x z : ℕ, N < x ∧ isCut x z ∧
      ((separated x z).card : ℝ) ≤ (1-a)*(rough x).card) := by
  classical
  by_cases H : ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → isCut x z →
      ((middle x z).card : ℝ) ≤ a*(rough x).card
  · exact Or.inl H
  right
  push Not at H
  intro N
  obtain ⟨x,z,hx,hz,h⟩ := H (N+1)
  refine ⟨x,z,hx,hz,?_⟩
  have hsum : ((middle x z).card : ℝ)+(separated x z).card ≤ (rough x).card := by
    exact_mod_cast middle_add_separated x z hz
  linarith


/-- At least one of the two desk bounds holds with coefficient one half.
Which bound holds depends on the middle range on large scales. -/
theorem one_of_two_budgets :
    (∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∃ N : ℕ, ∀ x z : ℕ, N ≤ x →
      4*x^2+1 ≤ z^3 → (z-1)^3 < 4*x^2+1 →
      let F := fun k : ℕ => 4*k^2+1
      let z₀ := Nat.nthRoot 5 (x^2)
      let K := Finset.Ioc (x/2) x
      let R := (K.filter fun k => z₀ < (F k).minFac).card
      ((K.filter fun k => 2*z₀ < (F k).minFac ∧ (F k).minFac ≤ z).card : ℝ) ≤ a*R) ∨
    (letI := Classical.propDecidable
     ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ N : ℕ, ∃ x z : ℕ, N < x ∧
       4*x^2+1 ≤ z^3 ∧ (z-1)^3 < 4*x^2+1 ∧
       (let F := fun k : ℕ => 4*k^2+1
        let z₀ := Nat.nthRoot 5 (x^2)
        let H := x / (Nat.log 2 (2+x))^2
        let K := Finset.Ioc (x/2) x
        let R := (K.filter fun k => z₀ < (F k).minFac).card
        ((K.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*z < p ∧ p < q ∧
          H < q-p ∧ F k = p*q).card : ℝ) ≤ b*R)) := by
  rcases budget_dichotomy (1/2) with H | H
  · obtain ⟨N,hN⟩ := H
    refine Or.inl ⟨1/2,by norm_num,by norm_num,N,?_⟩
    intro x z hx hz hz'
    exact hN x z hx ⟨hz,hz'⟩
  · refine Or.inr ⟨1/2,by norm_num,by norm_num,?_⟩
    intro N
    obtain ⟨x,z,hx,hz,hu⟩ := H N
    refine ⟨x,z,hx,hz.1,hz.2,?_⟩
    norm_num at hu
    simp only [separated,rough,window,value,lowerCut,gapCut] at hu ⊢
    convert hu using 1 <;> congr

def smallV (x z V : ℕ) := (separated x z).filter fun k =>
  ∃ v h : ℕ, v ≤ V ∧ Odd v ∧ Even h ∧ v*(4*k+v)=h^2+1 ∧
    let p := 2*k+v-h
    let q := 2*k+v+h
    p.Prime ∧ q.Prime ∧ p<q ∧ value k=p*q ∧ q-p=2*h

/-- A strip at the low end of the conic parameter, including points above the
separation threshold, is controlled by the near-equal factor estimate. -/
theorem smallV_card (x z V D : ℕ) (hD : 1 ≤ D) (hDx : D ≤ x)
    (hstrip : 4*(V*(4*x+V)) ≤ D^2) : (smallV x z V).card ≤ D := by
  classical
  let S := (smallV x z V).image (2*·)
  have hmem (n : ℕ) (hn : n ∈ S) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ n^2+1=p*q ∧ q-p≤D := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨hu,v,h,hV,_,_,hc,hp,hq,hpq,he,hgap⟩ := mem_filter.mp hk
    have hxk := (mem_Ioc.mp (mem_filter.mp hu).1).2
    have hsq : (2*h)^2 ≤ D^2 := calc
      _ = 4*h^2 := by ring
      _ ≤ 4*(v*(4*k+v)) := Nat.mul_le_mul_left 4 (by omega)
      _ ≤ 4*(V*(4*x+V)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hV (by omega))
      _ ≤ _ := hstrip
    have hh : 2*h ≤ D := by
      by_contra! hlt
      exact (Nat.pow_lt_pow_left hlt (by decide : 2≠0)).not_ge hsq
    exact ⟨_,_,hp,hq,hpq,by convert he using 1; unfold value; ring,by omega⟩
  have hn (n : ℕ) (h : n ∈ S) : x<n := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
    omega
  have H := Conjectures.QuadraticPrimes.NearEqualSemiprimeCount_aux.card_le x D hD hDx S hmem hn
  rwa [show S.card = (smallV x z V).card from card_image_of_injective _ (fun a b hab => by omega)] at H


def smallPrime (k : ℕ) := (value k).minFac
def largePrime (k : ℕ) := value k / smallPrime k
def height (k : ℕ) := (smallPrime k + largePrime k)/2 - 2*k
def halfGap (k : ℕ) := (largePrime k-smallPrime k)/2

theorem canonical_factors {x z k : ℕ} (hk : k ∈ separated x z) :
    (smallPrime k).Prime ∧ (largePrime k).Prime ∧ 2*z < smallPrime k ∧
    smallPrime k < largePrime k ∧ gapCut x < largePrime k-smallPrime k ∧
    value k = smallPrime k * largePrime k := by
  obtain ⟨_,p,q,hp,hq,hz,hpq,hgap,hv⟩ := mem_filter.mp hk
  have h1 : smallPrime k=p := by rw [smallPrime,hv,small_factor hp hq hpq]
  have h2 : largePrime k=q := by rw [largePrime,h1,hv,Nat.mul_div_cancel_left _ hp.pos]
  simpa only [h1,h2] using And.intro hp (And.intro hq (And.intro hz (And.intro hpq (And.intro hgap hv))))

theorem canonical_coordinates {x z k : ℕ} (hk : k ∈ separated x z) :
    Even (halfGap k) ∧ Odd (height k) ∧
    height k*(4*k+height k)=(halfGap k)^2+1 ∧
    smallPrime k + halfGap k = 2*k+height k ∧
    largePrime k = 2*k+height k+halfGap k := by
  obtain ⟨hp,hq,_,hpq,_,he⟩ := canonical_factors hk
  have h : (2*k)^2+1=smallPrime k*largePrime k := by convert he using 1; unfold value; ring
  obtain ⟨h,v,heven,hodd,hrel,hp',hq',_⟩ :=
    Conjectures.QuadraticPrimes.SemiprimeGapConicBijection _ _ _ (even_two_mul _) hp hq hpq h
  have hh : halfGap k=h := by unfold halfGap; omega
  have hv : height k=v := by unfold height; omega
  rw [hh,hv]
  exact ⟨heven,hodd,by nlinarith only [hrel],hp',hq'⟩

def recover (v h : ℕ) := ((h^2+1)/v-v)/4

theorem recover_eq {v h k : ℕ} (hv : 0<v) (hc : v*(4*k+v)=h^2+1) :
    recover v h=k := by
  simp [recover,← hc,Nat.mul_div_cancel_left _ hv]

def fiber (x z v : ℕ) := (Icc 1 (value x)).filter fun h =>
  Odd v ∧ Even h ∧ v ∣ h^2+1 ∧ gapCut x < 2*h ∧
  v*(4*(x/2)+v) < h^2+1 ∧ h^2+1 ≤ v*(4*x+v) ∧
  h^2+1=v*(4*recover v h+v) ∧
  2*z < ((h-v)^2+1)/(2*v) ∧ (((h-v)^2+1)/(2*v)).Prime ∧ (((h+v)^2+1)/(2*v)).Prime

theorem smallPrime_le {k x z : ℕ} (hk : k ∈ separated x z) : smallPrime k ≤ 2*k := by
    obtain ⟨hp,_,_,hpq,_,hf⟩ := canonical_factors hk
    have hs : (smallPrime k)^2 < (2*k)^2+1 := by
      calc _ < smallPrime k*largePrime k := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hpq hp.pos
           _ = _ := by rw [← hf]; unfold value; ring
    by_contra! H
    have := Nat.pow_lt_pow_left H (by decide : 2≠0)
    omega


/-- When v is at least x, each residue class of h has at most three possible
lifts. Bounds using long progressions in h alone do not apply in this range. -/
theorem short_lifts {x z v h : ℕ} (hh : h ∈ fiber x z v) (hv : x ≤ v) :
    h < 3*v := by
  obtain ⟨_,ho,_,_,_,_,hu,_⟩ := mem_filter.mp hh
  have hv0 : 0 < v := by obtain ⟨s,hs⟩ := ho; omega
  have H : h^2+1 ≤ 5*v^2 := hu.trans (calc
    v*(4*x+v) ≤ v*(5*v) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring)
  by_contra! hn
  have h2 := Nat.pow_le_pow_left hn 2
  nlinarith only [H,h2,Nat.zero_le (v^2)]


section
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def squareRoots : Finset K := univ.filter fun y : K => y^2+1=0
def shiftRoots (v : K) := (squareRoots (K := K)).image fun y => y+v

theorem mem_shiftRoots {v h : K} : h ∈ shiftRoots v ↔ (h-v)^2+1=0 := by
  constructor
  · intro hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    simpa only [add_sub_cancel_right] using (mem_filter.mp hy).2
  · intro hh
    exact mem_image.mpr ⟨h-v,mem_filter.mpr ⟨mem_univ _,hh⟩,sub_add_cancel ..⟩

/-- Local multiplicity for the two quadratic numerators. A common forbidden
residue occurs only at zero and only at a divisor of the indicated integer. -/
theorem local_root_count (v : K) (h4 : (4:K) ≠ 0) (hv : v ≠ 0) :
    (shiftRoots v ∪ shiftRoots (-v)).card + (if v^2+1=0 then 1 else 0) =
      2*(squareRoots (K := K)).card := by
  have both (h : K) : h ∈ shiftRoots v ∩ shiftRoots (-v) ↔ h=0 ∧ v^2+1=0 := by
    simp only [mem_inter,mem_shiftRoots,sub_neg_eq_add]
    constructor
    · rintro ⟨hm,hp⟩
      have hz : ((4:K)*h)*v=0 := by linear_combination hp-hm
      have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hv)).resolve_left h4
      exact ⟨h0,by simpa [h0] using hp⟩
    · rintro ⟨rfl,hh⟩
      simpa using hh
  have inter : shiftRoots v ∩ shiftRoots (-v) = (if v^2+1=0 then {0} else ∅) := by
    ext h
    rw [both]
    by_cases hf : v^2+1=0 <;> simp [hf]
  have shift (a : K) : (shiftRoots a).card = (squareRoots (K := K)).card :=
    card_image_of_injective _ (fun y w he => add_right_cancel he)
  have total := card_union_add_card_inter (shiftRoots v) (shiftRoots (-v))
  rw [inter,shift,shift] at total
  split_ifs at * <;> simpa [two_mul] using total
end

theorem mem_fiber {k x z : ℕ} (hk : k ∈ separated x z) :
    halfGap k ∈ fiber x z (height k) := by
  obtain ⟨eh,ov,hc,hp',hq'⟩ := canonical_coordinates hk
  obtain ⟨hp,hq,hz,hpq,hgap,hf⟩ := canonical_factors hk
  have hw := mem_Ioc.mp (mem_filter.mp hk).1
  have hv0 : 0<height k := by obtain ⟨s,hh⟩ := ov; omega
  have hsmall := smallPrime_le hk
  have hvh : height k ≤ halfGap k := by omega
  have h1 : (halfGap k-height k)^2+1 = smallPrime k*(2*height k) := by
    zify [hvh] at hc hp' ⊢
    nlinarith only [hc, congrArg (fun t : ℤ => t*(2*(height k:ℤ))) hp']
  have h2 : (halfGap k+height k)^2+1 = largePrime k*(2*height k) := by
    zify at hc hq' ⊢
    nlinarith only [hc, congrArg (fun t : ℤ => t*(2*(height k:ℤ))) hq']
  have hqle : largePrime k ≤ value k := Nat.le_of_dvd (by unfold value; positivity) ⟨smallPrime k,by rw [mul_comm,hf]⟩
  have hval : value k ≤ value x := Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hw.2 2)) 1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ov,eh,⟨_,hc.symm⟩,by omega,?_,?_,?_,?_⟩
  · rw [← hc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hv0
  · rw [← hc]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [recover_eq hv0 hc]; exact hc.symm
  · simpa only [h1,h2,Nat.mul_div_cancel _ (by omega : 0<2*height k)] using And.intro hz (And.intro hp hq)

/-- A finite sum of true two-prime fibers controls the residual contribution.
The summation variable v is cut off using p>2z and the original product. -/
theorem residual_card (x z V : ℕ) :
    ((separated x z).filter fun k => V < height k).card ≤
    ∑ v ∈ Ioc V (value x / (4*z+1)), (fiber x z v).card := by
  let S := (Ioc V (value x/(4*z+1))).sigma (fiber x z)
  have H : ((separated x z).filter fun k => V<height k).card ≤ S.card := by
    apply card_le_card_of_injOn (fun k : ℕ => (⟨height k,halfGap k⟩ : Σ _v : ℕ, ℕ))
    · intro k hk
      obtain ⟨hu,hV⟩ := mem_filter.mp hk
      obtain ⟨hp,hq,hz,hpq,_,hf⟩ := canonical_factors hu
      obtain ⟨_,ov,hc,hp',hq'⟩ := canonical_coordinates hu
      have hw := (mem_Ioc.mp (mem_filter.mp hu).1).2
      have hsmall := smallPrime_le hu
      have hq2 : 2*height k ≤ largePrime k := by omega
      have hbd : height k*(4*z+1) ≤ value x := calc
        _ ≤ (2*height k)*smallPrime k := by
          calc _ ≤ height k*(2*smallPrime k) := Nat.mul_le_mul_left _ (by omega)
               _ = _ := by ring
        _ ≤ largePrime k*smallPrime k := Nat.mul_le_mul_right _ hq2
        _ = value k := by rw [mul_comm,hf]
        _ ≤ value x := Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hw 2)) 1
      exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hV,(Nat.le_div_iff_mul_le (by omega)).2 hbd⟩,mem_fiber hu⟩
    · intro a ha b hb he
      have hv := congrArg Sigma.fst he
      have hh := congrArg (fun u : Σ _v : ℕ, ℕ => u.2) he
      change height a=height b at hv
      change halfGap a=halfGap b at hh
      obtain ⟨_,oa,ca,_,_⟩ := canonical_coordinates (mem_filter.mp ha).1
      obtain ⟨_,ob,cb,_,_⟩ := canonical_coordinates (mem_filter.mp hb).1
      have h1 : 0<height a := by obtain ⟨s,hs⟩:=oa; omega
      have h2 : 0<height b := by omega
      calc a = recover (height a) (halfGap a) := (recover_eq h1 ca).symm
           _ = recover (height b) (halfGap b) := by rw [hv,hh]
           _ = b := recover_eq h2 cb
  simpa only [S,card_sigma] using H

theorem low_height_subset (x z V : ℕ) : ((separated x z).filter fun k => height k≤V) ⊆ smallV x z V := by
    intro k hk
    obtain ⟨hu,hv⟩ := mem_filter.mp hk
    obtain ⟨he,ho,hc,hp',hq'⟩ := canonical_coordinates hu
    obtain ⟨hp,hq,_,hpq,_,hf⟩ := canonical_factors hu
    refine mem_filter.mpr ⟨hu,height k,halfGap k,hv,ho,he,hc,?_⟩
    have h1 : 2*k+height k-halfGap k=smallPrime k := by omega
    simp only [h1,←hq']
    exact ⟨hp,hq,hpq,hf,by omega⟩

theorem conic_split_upper (x z V D : ℕ) (hD : 1 ≤ D) (hDx : D≤x)
    (hstrip : 4*(V*(4*x+V)) ≤ D^2) :
    (separated x z).card ≤ D + ∑ v ∈ Ioc V (value x/(4*z+1)), (fiber x z v).card := by
  have splitCount := (separated x z).card_filter_add_card_filter_not (fun k => height k≤V)
  simp only [not_le] at splitCount
  rw [← splitCount]
  exact Nat.add_le_add ((card_le_card (low_height_subset x z V)).trans (smallV_card x z V D hD hDx hstrip)) (residual_card x z V)

theorem small_height_conditions (x s : ℕ) (hs : 3 ≤ s) (hx : 10 ≤ x) :
    let V := x/s^6
    let D := 5*(x/s^3+1)
    1 ≤ D ∧ D ≤ x ∧ 4*(V*(4*x+V)) ≤ D^2 := by
  let V := x/s^6
  let D := 5*(x/s^3+1)
  have h3 := Nat.pow_le_pow_left hs 3
  have h6 := Nat.pow_le_pow_left hs 6
  have hD : D≤x := by
    have H := Nat.div_mul_le_self x (s^3)
    have H' := Nat.mul_le_mul_left (x/s^3) h3
    change 5*(x/s^3+1) ≤ x
    omega
  have hDpos : 1 ≤ D := by
    exact Nat.mul_pos (by decide : 0 < 5) (Nat.succ_pos (x/s^3))
  refine ⟨hDpos,hD,?_⟩
  have hV : V*s^6 ≤ x := Nat.div_mul_le_self _ _
  have hVx : V≤x := Nat.div_le_self _ _
  have hCeil : x≤(x/s^3+1)*s^3 := ((Nat.div_lt_iff_lt_mul (by omega : 0<s^3)).1 (Nat.lt_succ_self _)).le
  have hslope : 5*x≤D*s^3 := by
    dsimp [D]; rw [mul_assoc]; exact Nat.mul_le_mul_left _ hCeil
  have hsquare := Nat.pow_le_pow_left hslope 2
  have H : (4*(V*(4*x+V)))*s^6 ≤ D^2*s^6 := calc
    _ = 4*(V*s^6)*(4*x+V) := by ring
    _ ≤ 4*x*(4*x+V) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV)
    _ ≤ 4*x*(5*x) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (5*x)^2 := by nlinarith only [Nat.zero_le (x^2)]
    _ ≤ (D*s^3)^2 := hsquare
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right H (by omega)

/-- For s comparable to the square root of log x, the first term has size
x divided by the three-halves power of log x. -/
theorem small_height_estimate (x z s : ℕ) (hs : 3 ≤ s) (hx : 10 ≤ x) :
    (separated x z).card ≤ 5*(x/s^3+1) +
      ∑ v ∈ Ioc (x/s^6) (value x/(4*z+1)), (fiber x z v).card := by
  obtain ⟨hD,hDx,hstrip⟩ := small_height_conditions x s hs hx
  exact conic_split_upper x z _ _ hD hDx hstrip

end
end Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux

namespace Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux.Bands
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open OAI.Problem337 Finset Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux
open Filter
noncomputable section

/-- Sieve in the actual length of the switched progression. The prime may
extend past the cube-root scale as long as this length still grows. The
logarithmic moment and its constants are from the proof of the small sieve. -/
theorem interval_bound : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ n p r : ℕ,
    N≤n → p.Prime → n≤p^5 →
    (((range n).filter fun t => (Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux.value p r t).minFac=p).card : ℝ)*Real.log n ≤ C*n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 CentralSelberg.scales
  have logEventually := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨L,hL⟩ := eventually_atTop.1 logEventually
  refine ⟨96*eulerConstant+18,by positivity [eulerConstant_pos],max M L,?_⟩
  intro n p r hn hp hn5
  have hlog : 1 ≤ Real.log (n:ℝ) := hL n ((le_max_right M L).trans hn)
  obtain ⟨y,hy,hny,herr⟩ := hM n ((le_max_left M L).trans hn)
  let z := y^8
  let E := (z:ℝ)^2*(1+Real.log (z:ℝ))^4
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega : 0<y)
  have hzlog : 0 ≤ Real.log (z:ℝ) := Real.log_nonneg (by exact_mod_cast hz)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he2 : E * (Real.log n)^2 ≤ 18*n := by
    exact (mul_le_mul_of_nonneg_right (show E ≤ E+2*y from le_add_of_nonneg_right (by positivity)) (sq_nonneg _)).trans herr
  have he : E*Real.log n ≤ 18*n := (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact le_mul_of_one_le_right (by linarith only [hlog]) hlog : Real.log (n:ℝ) ≤ (Real.log n)^2) hE).trans he2
  have hE18 : E ≤ 18*n := (le_mul_of_one_le_right hE hlog).trans he
  have h16 : y^16 ≤ 18*n := by
    have hh : (y:ℝ)^16 ≤ E := by
      calc _ = (z:ℝ)^2 := by dsimp [z]; push_cast; ring
           _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith : 1≤1+Real.log (z:ℝ)))
    exact_mod_cast hh.trans hE18
  have hyp : y < p := by
    by_contra! h
    have H := Nat.pow_le_pow_left h 16
    have h11 := Nat.pow_le_pow_left hp.two_le 11
    have hbig : 18*p^5 < p^16 := calc
      _ < p^11*p^5 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos 5)
      _ = _ := by ring
    omega
  let D := GoldbachSelberg.denominator 2 (wheel y) z
  have hD : 0<D := GoldbachSelberg.denominator_pos 2 _ (dvd_refl _) (wheel_sq y) hz
  have hret := split_retained 2 y (dvd_refl _) hy

  have hDA := (euler_lower y).trans (mul_le_mul_of_nonneg_left hret eulerConstant_pos.le)
  have hlogD : Real.log (n:ℝ) ≤ (96*eulerConstant)*D := by
    change (2/3:ℝ)*Real.log ((y:ℝ)+1) ≤ eulerConstant*(2*D) at hDA
    linarith only [hDA,hny]
  have hMain := mul_le_mul_of_nonneg_left hlogD (show 0≤(n:ℝ)/D by positivity)
  have hcancel : ((n:ℝ)/D)*((96*eulerConstant)*D) = 96*eulerConstant*n := by field_simp
  rw [hcancel] at hMain
  have H := finite_upper n p r y z hp hyp hz
  have sub : ((range n).filter fun t => (Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux.value p r t).minFac=p) ⊆
      (range n).filter (fun t => (wheel y).Coprime (Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux.value p r t)) := by
    intro t ht
    obtain ⟨hw,hfac⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hw,?_⟩
    unfold wheel
    rw [Nat.coprime_prod_left_iff]
    intro q hq
    apply (mem_split hq).1.coprime_iff_not_dvd.mpr
    intro hd
    have hh := Nat.minFac_le_of_dvd (mem_split hq).1.two_le hd
    rw [hfac] at hh
    have := (mem_split hq).2.1
    omega
  have hcount : (((range n).filter fun t => (Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux.value p r t).minFac=p).card:ℝ) ≤ n/D+E :=
    (Nat.cast_le.mpr (card_le_card sub)).trans H
  nlinarith only [mul_le_mul_of_nonneg_right hcount (by linarith only [hlog] : 0≤Real.log (n:ℝ)),hMain,he]

open QuadraticFirstFactorEdges

/-- Uniform dyadic estimate when the quotient x/(2P) has logarithm
comparable to log x. It applies to arbitrarily many individual bands,
with the constant independent of the position of the band. -/
theorem dyadic_bound (m : ℕ) (hm : 0 < m) : ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ x P : ℕ,
    N≤x → 1 < P → 2*P≤x → x≤P^3 → x≤(x/(2*P)+1)^m →
    ((bandHits x P).card : ℝ) ≤ B*x/(Real.log x)^2 := by
  obtain ⟨C,hC,N,hS⟩ := interval_bound
  have h4 := Real.log_pos (by norm_num : (1:ℝ)<4)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨24*C*m*Real.log 4,by positivity,N^m+2,?_⟩
  intro x P hx hP hPx hxP hxQ
  have hx2 : 1<x := by omega
  have lx := Real.log_pos (by exact_mod_cast hx2 : (1:ℝ)<x)
  have lP := Real.log_pos (by exact_mod_cast hP : (1:ℝ)<P)
  have hxlog : Real.log (x:ℝ) ≤ 3*Real.log (P:ℝ) := by
    simpa using Real.log_le_log (by positivity : (0:ℝ)<x) (by exact_mod_cast hxP : (x:ℝ)≤(P:ℝ)^3)
  have hf (p r : ℕ) (hb : p ∈ primesBand P) :
      ((switchedHits x p r).card : ℝ) ≤ (2*C*m*x/Real.log x)*(1/(p:ℝ)) := by
    obtain ⟨hb,hp⟩ := mem_filter.mp hb
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hb
    let n := x/p+1
    have hq : x/(2*P)+1 ≤ n := Nat.succ_le_succ (Nat.div_le_div_left hhi hp.pos)
    have hxn := hxQ.trans (Nat.pow_le_pow_left hq m)
    have hN : N≤n := by
      by_contra! H
      have := Nat.pow_le_pow_left H.le m
      omega
    have hn5 : n≤p^5 := by
      have h := Nat.pow_lt_pow_left hlo (by decide : 3≠0)
      have h' := pow_le_pow_right₀ hp.one_le (by decide : 3≤5)
      have hn' : n≤x+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
      omega
    have H := hS n p r hN hp hn5
    have sub : switchedHits x p r ⊆ (range n).filter (fun t =>
        (Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux.value p r t).minFac=p) := by
      intro t ht
      obtain ⟨_,_,hk,hfac⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp.pos).2 ?_)),hfac⟩
      rw [mul_comm]; omega
    have hlogn : 0≤Real.log (n:ℝ) := Real.log_natCast_nonneg _
    have H' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub) : ((switchedHits x p r).card:ℝ) ≤ _) hlogn).trans H
    have hlogs : Real.log (x:ℝ) ≤ m*Real.log (n:ℝ) := by
      simpa only [Real.log_pow] using Real.log_le_log (by positivity : (0:ℝ)<x)
        (by exact_mod_cast hxn : (x:ℝ)≤(n:ℝ)^m)
    have hnp : n*p ≤ 2*x := by
      dsimp [n]; rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self x p
      omega
    have hpr : (0:ℝ)<p := by exact_mod_cast hp.pos
    have prod : ((switchedHits x p r).card : ℝ)*Real.log x ≤ m*(C*n) := by
      nlinarith only [mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg (switchedHits x p r).card),
        mul_le_mul_of_nonneg_left H' hmR.le]
    have Hnp : (n:ℝ)*p ≤ 2*x := by exact_mod_cast hnp
    have Hfinal : (((switchedHits x p r).card : ℝ)*Real.log x)*p ≤ 2*C*m*x := by
      nlinarith only [mul_le_mul_of_nonneg_right prod hpr.le, mul_le_mul_of_nonneg_left Hnp (mul_nonneg hC.le hmR.le)]
    rw [one_div, ← div_eq_mul_inv,le_div_iff₀ hpr,le_div_iff₀ lx]
    linarith only [Hfinal]
  have hb : ((bandHits x P).card : ℝ) ≤ ∑ p ∈ primesBand P, ∑ r ∈ roots p, ((switchedHits x p r).card:ℝ) := by
    exact_mod_cast band_hits_card_le x P
  let W := 2*C*m*x/Real.log x
  have hW : 0≤W := by dsimp [W]; positivity
  have hsum (p : ℕ) (hp : p∈primesBand P) :
      (∑ r ∈ roots p, ((switchedHits x p r).card:ℝ)) ≤ (2*W)*(1/(p:ℝ)) := by
    calc _ ≤ ∑ _r ∈ roots p, W*(1/(p:ℝ)) := sum_le_sum fun r _ => hf p r hp
         _ = ((roots p).card:ℝ)*(W*(1/(p:ℝ))) := by rw [sum_const,nsmul_eq_mul]
         _ ≤ 2*(W*(1/(p:ℝ))) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast roots_card_le_two (mem_filter.mp hp).2) (by positivity)
         _ = _ := by ring
  have h := hb.trans (sum_le_sum hsum)
  rw [← mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (band_reciprocals hP) (by positivity))
  have fac : 2*Real.log 4/Real.log (P:ℝ) ≤ 6*Real.log 4/Real.log (x:ℝ) := by
    apply (div_le_div_iff₀ lP lx).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hxlog h4.le]
  apply h'.trans
  calc _ ≤ (2*W)*(6*Real.log 4/Real.log x) := mul_le_mul_of_nonneg_left fac (by positivity)
       _ = _ := by dsimp [W]; field_simp; ring

open scoped Classical

/-- The upper end of the conic sum lands in one dyadic interval for the
least prime factor. This argument keeps the original separation condition. -/
theorem top_height_subset (x z : ℕ) :
    ((separated x z).filter fun k => SeparatedSemiprimeConicBudgetAux.value x ≤ 8*z*height k) ⊆
      bandHits x (2*z) := by
  intro k hk
  obtain ⟨hu,htop⟩ := mem_filter.mp hk
  obtain ⟨hp,hq,hz,hpq,hgap,hf⟩ := canonical_factors hu
  obtain ⟨he,ho,hc,hp',hq'⟩ := canonical_coordinates hu
  have hpos : 0 < height k := by obtain ⟨s,hs⟩ := ho; omega
  have hs := smallPrime_le hu
  have hq2 : 2*height k ≤ largePrime k := by omega
  have hw := (mem_filter.mp hu).1
  have hv : SeparatedSemiprimeConicBudgetAux.value k ≤ SeparatedSemiprimeConicBudgetAux.value x :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (mem_Ioc.mp hw).2 2)) 1
  have hb : (2*height k)*smallPrime k ≤ (2*height k)*(2*(2*z)) := calc
    _ ≤ largePrime k*smallPrime k := Nat.mul_le_mul_right _ hq2
    _ = SeparatedSemiprimeConicBudgetAux.value k := by rw [mul_comm,hf]
    _ ≤ _ := hv.trans (htop.trans_eq (by ring))
  exact mem_filter.mpr ⟨hw,hz,Nat.le_of_mul_le_mul_left hb (by omega)⟩

theorem terminal_band_sizes (x z : ℕ) (hx : 2048^2 ≤ x) (hz : isCut x z) :
    1 < 2*z ∧ 2*(2*z) ≤ x ∧ x ≤ (2*z)^3 ∧ x ≤ (x/(2*(2*z))+1)^6 := by
  obtain ⟨hlo,hhi⟩ := hz
  have x1 : 1 ≤ x := by omega
  have z2 : 2 ≤ z := by
    by_contra! h
    have := Nat.pow_le_pow_left (show z ≤ 1 by omega) 3
    have xx := Nat.pow_le_pow_left x1 2
    omega
  have hzm : z ≤ 2*(z-1) := by omega
  have zbd : z^3 ≤ 32*x^2 := calc
    _ ≤ (2*(z-1))^3 := Nat.pow_le_pow_left hzm _
    _ = 8*(z-1)^3 := by ring
    _ ≤ 8*(4*x^2) := Nat.mul_le_mul_left 8 (by omega)
    _ = _ := by ring
  let P := 2*(2*z)
  have Pc : P^3 ≤ 2048*x^2 := calc
    _ = 64*z^3 := by dsimp [P]; ring
    _ ≤ 64*(32*x^2) := Nat.mul_le_mul_left 64 zbd
    _ = _ := by ring
  have hPx : P ≤ x := by
    by_contra! h
    have H := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    have h' := Nat.mul_le_mul_right (x^2) (show 2048 ≤ x by omega)
    nlinarith only [H,Pc,h']
  have hx2 : x ≤ (2*z)^3 := by
    have xx : x ≤ x^2 := by simpa using pow_le_pow_right₀ x1 (show 1 ≤ 2 by decide)
    have zz := Nat.pow_le_pow_left (show z ≤ 2*z by omega) 3
    omega
  let n := x/P+1
  have hP : 0 < P := by dsimp [P]; omega
  have hn : x ≤ n*P := ((Nat.div_lt_iff_lt_mul hP).1 (Nat.lt_succ_self _)).le
  have h3 : x*x^2 ≤ (2048*n^3)*x^2 := calc
    _ = x^3 := by ring
    _ ≤ (n*P)^3 := Nat.pow_le_pow_left hn 3
    _ = n^3*P^3 := by ring
    _ ≤ n^3*(2048*x^2) := Nat.mul_le_mul_left _ Pc
    _ = _ := by ring
  have hmass : x ≤ 2048*n^3 := Nat.le_of_mul_le_mul_right h3 (pow_pos (by omega) 2)
  have hn3 : 2048 ≤ n^3 := by omega
  refine ⟨by omega,hPx,hx2,hmass.trans ?_⟩
  calc 2048*n^3 ≤ n^3*n^3 := Nat.mul_le_mul_right _ hn3
       _ = n^6 := by ring

theorem top_height_bound : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x z : ℕ,
    N ≤ x → isCut x z →
    (((separated x z).filter fun k => SeparatedSemiprimeConicBudgetAux.value x ≤ 8*z*height k).card : ℝ)
      ≤ C*x/(Real.log x)^2 := by
  obtain ⟨C,hC,N,hB⟩ := dyadic_bound 6 (by decide)
  refine ⟨C,hC,max N (2048^2),?_⟩
  intro x z hx hz
  obtain ⟨h1,h2,h3,h4⟩ := terminal_band_sizes x z ((le_max_right ..).trans hx) hz
  exact (Nat.cast_le.mpr (card_le_card (top_height_subset x z))).trans
    (hB x (2*z) ((le_max_left ..).trans hx) h1 h2 h3 h4)

/-- After the two ends are counted, only the indicated interior is needed. -/
theorem interior_reduction : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x z s : ℕ,
    N ≤ x → isCut x z → 3 ≤ s →
    ((separated x z).card : ℝ) ≤ (5*(x/s^3+1) : ℕ) + C*x/(Real.log x)^2 +
      (((separated x z).filter fun k => x/s^6 < height k ∧
        8*z*height k < SeparatedSemiprimeConicBudgetAux.value x).card : ℝ) := by
  obtain ⟨C,hC,N,hB⟩ := top_height_bound
  refine ⟨C,hC,max N 10,?_⟩
  intro x z s hx hz hs
  let V := x/s^6
  let T := (separated x z).filter fun k => SeparatedSemiprimeConicBudgetAux.value x ≤ 8*z*height k
  let I := (separated x z).filter fun k => V < height k ∧ 8*z*height k < SeparatedSemiprimeConicBudgetAux.value x
  have sub : separated x z ⊆ (smallV x z V ∪ T) ∪ I := by
    intro k hk
    by_cases h : height k ≤ V
    · exact mem_union_left _ (mem_union_left _ (low_height_subset x z V (mem_filter.mpr ⟨hk,h⟩)))
    by_cases h' : SeparatedSemiprimeConicBudgetAux.value x ≤ 8*z*height k
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,h'⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,by omega,by omega⟩)
  have total := (card_le_card sub).trans (card_union_le ..)
  have tot : ((separated x z).card : ℝ) ≤ (smallV x z V).card + T.card + I.card := by
    exact_mod_cast total.trans (Nat.add_le_add_right (card_union_le ..) _)
  obtain ⟨hD,hDx,hstrip⟩ := small_height_conditions x s hs ((le_max_right ..).trans hx)
  have low : ((smallV x z V).card:ℝ) ≤ (5*(x/s^3+1) : ℕ) :=
    Nat.cast_le.mpr (smallV_card x z _ _ hD hDx hstrip)
  have top : (T.card:ℝ) ≤ C*x/(Real.log x)^2 := hB x z ((le_max_left ..).trans hx) hz
  exact tot.trans (add_le_add (add_le_add low top) (le_refl (I.card:ℝ)))

end
end Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux.Bands
