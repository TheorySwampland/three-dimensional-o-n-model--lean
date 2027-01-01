module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common exponent works for the two sides of a collar and for the real and imaginary parts of the magnetic state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

open Thermal.Dose.Transport.Physical (disc)
variable {M : Set ℂ → VonNeumannAlgebra H}

structure Both (M : Set ℂ → VonNeumannAlgebra H) (Ω x : H) (K A : ℝ) : Prop where
  inner : Prepared (M (disc (1-Boost.Collar.gap K))) Ω x A
  outer : Prepared (M (disc (1+Boost.Collar.gap K))).commutant Ω x A

theorem double_error (hk : 1 ≤ k) :
    exp (-(2*k)) + exp (-(2*k)) ≤ exp (-k) := by
  rw [two_mul,neg_add,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left (Transfer.neg_bound hk) (Real.exp_pos (-k)).le]

theorem double_budget (hk : 1 ≤ k) (A C : ℝ) :
    exp (A*(2*k)) + exp (C*(2*k)) ≤ exp ((2*max A C+1)*k) := by
  let a := max A C * (2*k)
  have hp : 0 ≤ 2*k := by linarith only [hk]
  have h₁ : exp (A*(2*k)) ≤ exp a := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left ..) hp)
  have h₂ : exp (C*(2*k)) ≤ exp a := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right ..) hp)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul,show (2*max A C+1)*k = k+a by unfold a; ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hk,Real.add_one_le_exp k]) (Real.exp_pos _).le

theorem Prepared.combine (hx : Prepared B Ω x A) (hy : Prepared B Ω y C) :
    Prepared B Ω (x+Complex.I • y) (2*max A C+1) := by
  intro k hk
  have h : 1 ≤ 2*k := by linarith only [hk]
  exact ((hx _ h).plus ((hy _ h).phase Complex.norm_I)).bound (double_budget hk A C)
    (double_error hk)

theorem Both.combine (hx : Both M Ω x K A) (hy : Both M Ω y K C) :
    Both M Ω (x+Complex.I • y) K (2*max A C+1) :=
  ⟨hx.inner.combine hy.inner,hx.outer.combine hy.outer⟩

theorem Both.ready (h : Both M Ω x K A) (ha : 1 ≤ A) (hx : ‖x‖ = 1) :
    Fast.Ready (M (disc (1-Boost.Collar.gap K))).commutant Ω x (A+1) ∧
      Fast.Ready (M (disc (1+Boost.Collar.gap K))) Ω x (A+1) := by
  refine ⟨h.inner.ready ha hx,?_⟩
  simpa only [VonNeumannAlgebra.commutant_commutant] using h.outer.ready ha hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
