module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Factorial
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Moment
import Mathlib.Tactic

/-! Identify the prescribed-divergence coefficients with the angular graph
at unit radius. Only nonnegativity of the strengths is required. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open Finset PhaseDiagram
open Five.Angular (Flow atom Z tip character count rate prod_tip)
open Arrow (avg law)

variable {V E : Type} {u v : E → V} {J : E → ℝ}

def ends (u v : E → V) (a : E × Bool) : V × V := (tip u v a, tip v u a)

theorem ends_ne (hoff : ∀ e, u e ≠ v e) (a : E × Bool) :
    (ends u v a).1 ≠ (ends u v a).2 := by
  rcases a with ⟨a, _ | _⟩
  · exact Ne.symm (hoff a)
  · exact hoff a

theorem rate_nonneg (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (a : E × Bool) :
    0 ≤ rate J t a :=
  mul_nonneg (div_nonneg (hJ a.1) zero_le_two) (Real.exp_pos _).le

variable [Fintype E] [DecidableEq V]

theorem flux_ends (u v : E → V) (m : Flow E) (i : V) :
    flux (ends u v) m i = (count u v m i : ℤ) - count v u m i := by
  rw [flux, Finset.sum_apply]
  simp only [Pi.smul_apply, jump, ends, Pi.sub_apply, Pi.single_apply, count, sum_filter,
    Nat.cast_sum]
  simp [mul_sub, sum_sub_distrib, eq_comm]

variable [Fintype V]

theorem flux_iff (u v : E → V) (m : Flow E) :
    flux (ends u v) m = 0 ↔ XY.Current.monomial (character u v) m = 1 := by
  constructor
  · intro hz
    have hc (i : V) : count u v m i = count v u m i := by
      have h := congrFun hz i
      rw [flux_ends, Pi.zero_apply, sub_eq_zero] at h
      exact Int.ofNat_injective h
    apply DFunLike.ext
    intro x
    rw [XY.Current.monomial_apply]
    change (∏ a, (x (tip u v a) / x (tip v u a)) ^ m a) = (1 : Circle)
    simp only [div_pow, prod_div_distrib, prod_tip, hc, div_self']
  · intro h
    exact funext fun i => by rw [flux_ends, Five.Angular.balance h, sub_self, Pi.zero_apply]

theorem value_eq (u v : E → V) (J t : E → ℝ) (m : Flow E) :
    value (ends u v) (rate J t) 0 m = atom u v J t m := by
  by_cases h : flux (ends u v) m = 0
  · have he := (flux_iff u v m).mp h
    simp [value, atom, XY.Current.sector, h, he]
  · have he := mt (flux_iff u v m).mpr h
    simp [value, atom, XY.Current.sector, h, he]

theorem coeff_eq (u v : E → V) (J t : E → ℝ) :
    coeff (ends u v) (rate J t) 0 = Z u v J t 1 := by
  simp only [coeff, value_eq]
  exact (Arrow.hasSum_atom _ _ _ _).tsum_eq

theorem hasSum_desc (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (a : E × Bool) (k : ℕ) :
    HasSum (fun m => law u v J t m * (m a).descFactorial k)
      (factorialMoment (ends u v) (rate J t) a k) := by
  classical
  refine (hasSum_factorialMoment (ends u v) (rate_nonneg hJ t) a k).congr_fun fun m => ?_
  rw [value_eq, coeff_eq, Arrow.law_eq]

theorem factorialMoment_one (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (a : E × Bool) :
    factorialMoment (ends u v) (rate J t) a 1 = avg u v J t (fun m => m a) := by
  simpa only [Nat.descFactorial_one, avg] using (hasSum_desc u v hJ t a 1).tsum_eq.symm

theorem avg_desc_le (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (a : E × Bool) (k : ℕ) :
    avg u v J t (fun m => (m a).descFactorial k) ≤ avg u v J t (fun m => m a) ^ k := by
  classical
  rw [← factorialMoment_one u v hJ t, avg, (hasSum_desc u v hJ t a k).tsum_eq]
  exact factorialMoment_le (rate_nonneg hJ t) (ends_ne hoff a) k

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
