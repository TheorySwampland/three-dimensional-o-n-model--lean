module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Fee
import Mathlib.Tactic.Linarith

/-! The same scalar remainder covers both the central pairing and the uniform interval tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

def remainder (A D E : ℝ) (m : ℕ) (L ε : ℝ) :=
  2 * (budget A D E m L * exp (-(3/4)*L^2)) + |ε|

theorem remainder_tends {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (A D E : ℝ) (m : ℕ) :
    Tendsto (fun L => remainder A D E m L (ε L)) atTop (𝓝 0) := by
  simpa only [remainder,mul_zero,abs_zero,add_zero] using
    ((negligible A D E m).const_mul 2).add hε.abs

theorem remainder_le (A D E : ℝ) (m : ℕ) (L ε : ℝ) :
    budget A D E m L * exp (-(3/4)*L^2) + ε ≤ remainder A D E m L ε := by
  unfold remainder
  linarith only [le_abs_self ε,mul_nonneg (budget_nonneg A D E m L)
    (exp_pos (-(3/4)*L^2)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
