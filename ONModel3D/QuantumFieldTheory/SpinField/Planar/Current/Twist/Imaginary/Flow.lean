module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Derivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The derivative of the log partition function when a collection
of sources moves at the current maximum of the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open StatisticalMechanics PhaseDiagram XY Susceptibility.Average

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
  {ψ : ℝ → V → ℝ} {d : V → ℝ} {t : ℝ}

theorem leg_one (φ : V → ℝ) (x : V) :
    leg R φ x 1 = total R.graph.charge R.rate (shift φ) (R.graph.charge (.inr x)) := by
  simp only [leg,ContinuousMap.coe_mk,displaced,Rotor.extend_one,Pi.one_apply,
    Real.sqrt_one,one_mul,NonGaussian.Bridge.Graph.weaken_one]
  rfl

theorem leg_one_neg (φ : V → ℝ) (x : V) :
    leg R (-φ) x 1 = total R.graph.charge R.rate (shift φ) ((R.graph.charge (.inr x))⁻¹) := by
  rw [leg_one,shift_neg,total_inv]

theorem Z_one (φ : V → ℝ) :
    Z R φ 1 = total R.graph.charge R.rate (shift φ) 1 := by
  simp only [Z,ContinuousMap.coe_mk,Rotor.extend_one,NonGaussian.Bridge.Graph.weaken_one]
  rfl

theorem deriv_Z (hψ : ∀ x, HasDerivAt (fun s => ψ s x) (d x) t) :
    HasDerivAt (fun s => Z R (ψ s) 1)
      (∑ x, d x * (R.f x / 2 * signal R (ψ t) (ψ t x) x 1)) t := by
  have hb : ∀ e : E ⊕ V, HasDerivAt (fun s => shift (ψ s) e) (shift d e) t := by
    rintro (e | x)
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hψ x
  simp_rw [Z_one]
  refine (deriv_total R.graph.charge R.rate hb).congr_deriv ?_
  rw [Fintype.sum_sum_type]
  simp only [signal,Pi.sub_apply,Pi.smul_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,leg_one,shift_neg,total_inv]
  simp only [shift,Rotor.rate,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,zero_add]

def cost (φ : V → ℝ) : ℝ :=
  (∑ x, ∑ y, R.f x * R.f y * K R x y * (Real.cosh (φ x - φ y) - 1)) / 2

def slope (φ d : V → ℝ) : ℝ :=
  ∑ x, d x * (R.f x * ∑ y, R.f y * K R x y * Real.sinh (φ x - φ y))

theorem deriv_cost (hψ : ∀ x, HasDerivAt (fun s => ψ s x) (d x) t) :
    HasDerivAt (fun s => cost R (ψ s)) (slope R (ψ t) d) t := by
  let F := fun x y => R.f x * R.f y * K R x y * Real.sinh (ψ t x - ψ t y)
  have h (x y : V) : HasDerivAt (fun s => R.f x * R.f y * K R x y *
      (Real.cosh (ψ s x - ψ s y) - 1)) (F x y * d x - F x y * d y) t := by
    refine (((((hψ x).sub (hψ y)).cosh).sub_const 1).const_mul _).congr_deriv ?_
    simp only [F,Pi.sub_apply]
    ring
  refine ((HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => h x y).div_const 2).congr_deriv ?_
  have h₁ : (∑ x, ∑ y, F x y * d x) = slope R (ψ t) d := by
    simp only [slope,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold F; ring
  have h₂ : (∑ x, ∑ y, F x y * d y) = -(∑ x, ∑ y, F x y * d x) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [F,K]
    rw [Stiffness.Slab.kernel_comm y x,← neg_sub (ψ t x),Real.sinh_neg]
    ring
  simp only [Finset.sum_sub_distrib,h₂,h₁]
  ring

theorem log_slope [DecidableEq V] (φ d : V → ℝ) (hd : ∀ x, 0 ≤ d x)
    (ha : ∀ x, 0 < d x → ∀ y, φ y ≤ φ x) :
    (∑ x, d x * (R.f x / 2 * signal R φ (φ x) x 1)) / Z R φ 1 ≤ slope R φ d := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_div_assoc,mul_div_assoc]
  rcases (hd x).eq_or_lt with hh | hh
  · rw [← hh,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  refine (mul_le_mul_of_nonneg_left (signal_le R φ (φ x) (ha x hh) x)
    (div_nonneg (R.field x) zero_le_two)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
end
