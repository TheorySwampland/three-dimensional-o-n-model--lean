module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! Transverse Taylor expansion at an arbitrary residue map. The equations
for successive coefficients involve only finitely many formal derivatives.
In particular no infinite sum at a nonzero formal center is evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation

open PowerSeries
open MvPowerSeries (pderiv)

variable {ι : Type} [Fintype ι] {A : Type} [CommRing A]

/-- The parameter variables are the successive coefficients of the
velocity. Thus the variable of order j is j+1 times the displacement
coefficient of order j+1. -/
def term (ρ : MvPowerSeries ι ℂ →+* A) (v : ι → ℕ → A) :
    ℕ → MvPowerSeries ι ℂ → A
  | 0, p => ρ p
  | n+1, p => ρ (MvPowerSeries.C ((n:ℂ)+1)⁻¹) *
      ∑ i, ∑ j : Fin (n+1), term ρ v j.val (pderiv i p) * v i (n-j.val)
termination_by n => n
decreasing_by exact j.isLt

variable {K : Type} [Field K] [CharZero K]
    (ρ : MvPowerSeries ι ℂ →+* K) (v : ι → PowerSeries K)

def expand (p : MvPowerSeries ι ℂ) : PowerSeries K :=
  PowerSeries.mk fun n => term ρ (fun i j => coeff j (v i)) n p

omit [CharZero K] in
theorem coeff_expand (p : MvPowerSeries ι ℂ) (n : ℕ) :
    coeff n (expand ρ v p) = term ρ (fun i j => coeff j (v i)) n p := by
  rw [expand,coeff_mk]

omit [CharZero K] in
theorem constant_expand (p : MvPowerSeries ι ℂ) :
    constantCoeff (expand ρ v p) = ρ p := by
  rw [expand,constantCoeff_mk,term]

theorem derivative_expand (p : MvPowerSeries ι ℂ) :
    derivative (expand ρ v p) = ∑ i, expand ρ v (pderiv i p) * v i := by
  ext n
  have hn : (n:K)+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hi : ρ (MvPowerSeries.C ((n:ℂ)+1)⁻¹) = ((n:K)+1)⁻¹ := by
    change (ρ.comp MvPowerSeries.C) _ = _
    rw [map_inv₀,map_add,map_natCast,map_one]
  rw [coeff_derivative,coeff_expand,term,hi,mul_comm _ ((n:K)+1),← mul_assoc,
    mul_inv_cancel₀ hn,one_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand]
  exact Fin.sum_univ_eq_sum_range (fun j =>
    term ρ (fun i k => coeff k (v i)) j (pderiv i p) * coeff (n-j) (v i)) (n+1)

private theorem zero_of_derivative_ideal {α : Type} (g : α → PowerSeries K)
    (hc : ∀ a, constantCoeff (g a) = 0)
    (hd : ∀ a, derivative (g a) ∈ Ideal.span (Set.range g)) (a : α) :
    g a = 0 := by
  have hm (n : ℕ) : ∀ a, X^n ∣ g a := by
    induction n with
    | zero => exact fun _ => by rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hs : Ideal.span (Set.range g) ≤ Ideal.span {(X:PowerSeries K)^n} := by
        apply Ideal.span_le.mpr
        rintro _ ⟨b,rfl⟩
        exact Ideal.mem_span_singleton.mpr (ih b)
      intro b
      have he := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (hs (hd b)))
      apply X_pow_dvd_iff.mpr
      rintro (_|k) hk
      · rw [coeff_zero_eq_constantCoeff_apply,hc]
      have h := he k (Nat.lt_of_succ_lt_succ hk)
      rw [coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (hm (n+1) a) n (Nat.lt_succ_self n)

theorem expand_add (p q : MvPowerSeries ι ℂ) :
    expand ρ v (p+q) = expand ρ v p + expand ρ v q := by
  let g (a : MvPowerSeries ι ℂ × MvPowerSeries ι ℂ) :=
    expand ρ v (a.1+a.2) - (expand ρ v a.1 + expand ρ v a.2)
  apply sub_eq_zero.mp
  refine zero_of_derivative_ideal g ?_ ?_ (p,q)
  · intro a
    simp only [g,map_sub,map_add,constant_expand,sub_self]
  intro a
  have he : derivative (g a) =
      ∑ i, g (pderiv i a.1,pderiv i a.2) * v i := by
    simp only [g,map_sub,map_add,derivative_expand,add_mul,sub_mul,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _
    (Ideal.subset_span (Set.mem_range_self _))

theorem expand_zero : expand ρ v 0 = 0 := by
  simpa only [add_zero,left_eq_add] using expand_add ρ v 0 0

theorem expand_mul (p q : MvPowerSeries ι ℂ) :
    expand ρ v (p*q) = expand ρ v p * expand ρ v q := by
  let g (a : MvPowerSeries ι ℂ × MvPowerSeries ι ℂ) :=
    expand ρ v (a.1*a.2) - expand ρ v a.1 * expand ρ v a.2
  apply sub_eq_zero.mp
  refine zero_of_derivative_ideal g ?_ ?_ (p,q)
  · intro a
    simp only [g,map_sub,map_mul,constant_expand,sub_self]
  intro a
  have he : derivative (g a) =
      ∑ i, (g (a.1,pderiv i a.2) + g (a.2,pderiv i a.1)) * v i := by
    simp only [g,map_sub,Derivation.leibniz,smul_eq_mul,derivative_expand,
      expand_add,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (add_mem
    (Ideal.subset_span (Set.mem_range_self _)) (Ideal.subset_span (Set.mem_range_self _)))

/-- The formal Taylor coefficients define a ring map with arbitrary center
and velocity. -/
def expansion : MvPowerSeries ι ℂ →+* PowerSeries K where
  toFun := expand ρ v
  map_zero' := expand_zero ρ v
  map_add' := expand_add ρ v
  map_mul' := expand_mul ρ v
  map_one' := by
    apply derivative.ext
    · simp only [derivative_expand,MvPowerSeries.pderiv_one,expand_zero,zero_mul,
        Finset.sum_const_zero,derivative_one]
    rw [constant_expand,map_one,constantCoeff_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Valuation
end
