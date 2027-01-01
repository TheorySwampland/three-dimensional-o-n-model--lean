module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Power
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A full Gaussian average of a modular orbit. Pairing it in the
second slot gives the scalar strip test with the same parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

def orbit (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x : H) :=
  ∫ t : ℝ, weight n z t • unitary S t x

theorem integrable_orbit (S : StandardSubspace H) (n : ℕ) (z : ℂ) (x : H) :
    Integrable fun t => weight n z t • unitary S t x := by
  have hc : Continuous (fun t : ℝ => unitary S t x) := motion_continuous S x
  refine ((integrable_weight n z).norm.mul_const ‖x‖).mono'
    ((continuous_weight n z).smul hc).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_smul,LinearIsometryEquiv.norm_map]

theorem pairing (S : StandardSubspace H) (hn : 0 < n) (z : ℂ) (x v : H) :
    ⟪v,orbit S n z x⟫_ℂ = test (fun t => ⟪v,unitary S t x⟫_ℂ) n z := by
  rw [← test_value hn]
  change (innerSL ℂ v) (∫ t, weight n z t • unitary S t x) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_orbit S n z x)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  exact inner_smul_right _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
