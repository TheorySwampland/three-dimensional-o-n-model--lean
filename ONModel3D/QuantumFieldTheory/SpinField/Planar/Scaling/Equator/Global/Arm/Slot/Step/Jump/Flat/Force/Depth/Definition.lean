module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

def base (M r : ℝ) := {z : ℂ | 0 ≤ z.re ∧ z.re < r ∧ -(M+1)*r < z.im ∧ z.im ≤ 0}

def square (M r : ℝ) := {z : ℂ | -r < z.re ∧ z.re < 0 ∧ -(M*r) < z.im ∧ z.im < 0}

theorem window_base (M r : ℝ) : Sweep.Window (base M r) := by
  refine ⟨(measurableSet_le measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      ((measurableSet_lt measurable_const Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im measurable_const))),
    isBounded_iff_forall_norm_le.mpr ⟨r+(M+1)*r,?_⟩⟩
  rintro z ⟨hx,hx',hy,hy'⟩
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_nonneg hx,abs_of_nonpos hy']
  rw [neg_mul] at hy
  exact add_le_add hx'.le (neg_le.mp hy.le)

theorem window_square (M r : ℝ) : Sweep.Window (square M r) := by
  refine ⟨(measurableSet_lt measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      ((measurableSet_lt measurable_const Complex.measurable_im).inter
        (measurableSet_lt Complex.measurable_im measurable_const))),
    (window_X (M*r) r).bounded.subset ?_⟩
  exact fun _ h => ⟨⟨h.1,h.2.1.le⟩,h.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Depth
end
