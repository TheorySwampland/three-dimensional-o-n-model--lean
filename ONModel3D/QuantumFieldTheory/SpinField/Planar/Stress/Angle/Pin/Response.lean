module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pin
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Tilt
import Mathlib.Tactic.Ring

/-! Removing the growing source from the observable by the transverse Ward identity.
The two sources may overlap, as happens after the pinning limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin

open StatisticalMechanics StatisticalMechanics.LeeYang
open StatisticalMechanics.Stiffness.Slab
open StatisticalMechanics.Susceptibility.Ray (T axes)

variable {V E : Type} [Fintype V] [Fintype E]

/-- Second variation with respect to the direction of the second field. -/
def response (b : V → ℝ) (σ : V → Spin 2) : ℝ :=
  projection b 0 σ - (projection b 1 σ) ^ 2

theorem continuous_response (b : V → ℝ) : Continuous (response b) :=
  (continuous_projection b 0).sub ((continuous_projection b 1).pow 2)

/-- Expressing the cross term as the mean of a fixed observable allows the first
field to diverge while the second field stays fixed. -/
theorem cross_eq_mean (u v : E → V) (J : E → ℝ) (a b : V → ℝ) :
    cross u v J a b = mean (act 0 u v J (a + b)) (response b) := by
  have hH := continuous_act (N := 2) 0 u v J (a + b)
  have hx := ExternalField.Decay.mean_combine hH b (fun _ => 0) (fun x σ => (σ x).val 0)
    (fun x σ => (σ x).val 0) (fun x => ExternalField.Decay.continuous_coord x 0)
    (fun x => ExternalField.Decay.continuous_coord x 0)
  simp only [zero_mul, add_zero] at hx
  simp only [kernel_ward axes, Finset.mul_sum] at hx
  have hy : mean (act (N := 2) 0 u v J (a + b)) (fun σ => (projection b 1 σ) ^ 2) =
      ∑ x, ∑ y, b x * b y * T u v J (a + b) x y := by
    have h := mean_double hH (F := fun x y σ => (σ x).val 1 * (σ y).val 1)
      (fun x y => (ExternalField.Decay.continuous_coord x 1).mul
        (ExternalField.Decay.continuous_coord y 1)) (fun x y => b x * b y)
    refine Eq.trans (congrArg _ (funext fun σ => ?_)) h
    rw [sq, projection, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [show response b = fun σ => projection b 0 σ - (projection b 1 σ) ^ 2 from rfl,
    LayerBridge.Capacity.mean_sub (G := fun σ => (projection b 1 σ) ^ 2) _ (continuous_projection b 0)
      ((continuous_projection b 1).pow 2) hH, hy]
  unfold projection
  rw [hx, cross, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [T, kernel_comm y x, Pi.add_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin
end
