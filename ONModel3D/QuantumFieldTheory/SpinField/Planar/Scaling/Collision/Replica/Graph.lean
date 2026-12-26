module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Oriented
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Zero

/-! In the physical two-layer system the mean divided by its own
vacuum is a graph correlation. Zero vertical dose gives two independent
copies, so a two-point insertion vanishes across layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem response_zero (i j : Bool × I) :
    response (double g 0 le_rfl) 1 i j = if i.1 = j.1 then response g 1 i.2 j.2 else 0 := by
  rw [← physical_zero_pair, physical_pair g 0 le_rfl, mass_zero, one_mul]

theorem one_le_mass {v : I → ℝ} (hv : 0 ≤ v) : 1 ≤ mass g v := by
  simpa only [mass_zero] using mass_mono g le_rfl hv

theorem physical_le_mass {v : I → ℝ} (hv : 0 ≤ v) (p n : List (Bool × I)) :
    physical g v p n ≤ mass g v := by
  rw [physical_fourier g v hv]
  exact mul_le_of_le_one_right (mass_pos g v).le (XY.Current.fourier_le_one _ _ _)

theorem physical_ratio {v : I → ℝ} (hv : 0 ≤ v) (p n : List (Bool × I)) :
    physical g v p n / mass g v =
      XY.fourier (double g v hv).charge (double g v hv).coupling (labels p / labels n) := by
  rw [physical_fourier g v hv, mul_div_cancel_left₀ _ (mass_pos g v).ne']

theorem physical_ratio_mono {v w : I → ℝ} (hv : 0 ≤ v) (h : v ≤ w) (p n : List (Bool × I)) :
    physical g v p n / mass g v ≤ physical g w p n / mass g w := by
  rw [physical_ratio g hv, physical_ratio g (hv.trans h), XY.fourier_eq, XY.fourier_eq]
  exact XY.comparison _ (double g v hv).nonneg (double_mono g hv h) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
