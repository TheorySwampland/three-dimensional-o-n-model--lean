module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Erase

/-! The second Fourier coefficient of a pinned spin.
A mixed three-point estimate and the ordinary one-point bound
control it on division by a free two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge
open Thermal.Length Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Current.Twist.Row.Jump (four_formula)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S : Finset V)

def diagonal (x : V) :=
  four (identify g (oneRoot S)) none none (oneRoot S x) (oneRoot S x) 1

theorem diagonal_le_one (x : V) : diagonal g S x ≤ 1 := by
  simp only [diagonal,four_formula,Pi.one_apply,Real.sqrt_one,one_mul,
    NonGaussian.Bridge.Graph.weaken_one]
  exact XY.Current.fourier_le_one _ _ _

theorem diagonal_nonneg (x : V) : 0 ≤ diagonal g S x :=
  four_nonneg ..

theorem comparison (x v : V) :
    diagonal g S x * response g 1 x v ≤ 2 * (Exterior.hard g S x v * fixed g x S) := by
  let G := identify g (oneRoot S)
  have hm : response g 1 x v ≤ response G 1 (oneRoot S x) (oneRoot S v) := by
    rw [response_one,response_one]
    exact Exterior.project g (oneRoot S) _ _ fun _ => rfl
  rw [← response_eq_fixed]
  exact (mul_le_mul_of_nonneg_left hm (diagonal_nonneg g S x)).trans
    (Exterior.same G 1 none (oneRoot S v) (oneRoot S x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
