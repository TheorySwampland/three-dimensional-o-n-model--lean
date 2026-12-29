module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Truncate

/-!
# A finite-depth right-angle reading

The reference room lies to the right of the vertical probe. Both
vertical ranges are fixed when the horizontal cutoff is removed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

def D (T : ℝ) : Set ℂ := {z | 0 < z.re ∧ -T < z.im ∧ z.im < 0}

def X (T R : ℝ) : Set ℂ := {z | z.re ∈ Ioc (-R) 0 ∧ z.im ∈ Ioo (-T) 0}

def Z (H R : ℝ) : Set ℂ := {z | R < z.re ∧ 0 < z.im ∧ z.im < H}

def F (S : Finset Sweep.Site → ℝ) (T H R : ℝ) :=
  ∫ y in Ioo (-T) 0, inside S (D T) (Complex.mk 0 y) -
    inside S (D T ∪ Z H R) (Complex.mk 0 y)

theorem measurable_D (T : ℝ) : MeasurableSet (D T) :=
  (measurableSet_lt measurable_const Complex.measurable_re).inter
    (Complex.measurable_im measurableSet_Ioo)

theorem measurable_Z (H R : ℝ) : MeasurableSet (Z H R) :=
  (measurableSet_lt measurable_const Complex.measurable_re).inter
    (Complex.measurable_im measurableSet_Ioo)

theorem window_X (T R : ℝ) : Sweep.Window (X T R) := by
  refine ⟨(Complex.measurable_re measurableSet_Ioc).inter
    (Complex.measurable_im measurableSet_Ioo),isBounded_iff_forall_norm_le.mpr ⟨R+T,?_⟩⟩
  rintro z ⟨⟨hx,hx'⟩,hy,hy'⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos hx']
    exact neg_le.mp hx.le
  rw [abs_of_neg hy']
  exact neg_le.mp hy.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force
end
