module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Law
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Identify the differential with its Euclidean representative.
At every nonzero differential a single row of the derivative
coefficients has a projection of size at least one third. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open Wave MeasureTheory Set Metric
open Angle (Direction)
open scoped InnerProductSpace

abbrev Form := Space →L[ℝ] ℝ

def vector (A : Form) : Space := (InnerProductSpace.toDual ℝ Space).symm A

theorem vector_apply (A : Form) (v : Space) : ⟪vector A,v⟫_ℝ = A v :=
  InnerProductSpace.toDual_symm_apply

theorem norm_vector (A : Form) : ‖vector A‖ = ‖A‖ :=
  (InnerProductSpace.toDual ℝ Space).symm.norm_map _

theorem continuous_vector : Continuous vector := (InnerProductSpace.toDual ℝ Space).symm.continuous

def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis,EuclideanSpace.single,PiLp.norm_single]

theorem coord_eq (A : Form) (i : Fin 3) : A (axis i) = vector A i := by
  rw [← vector_apply,axis,EuclideanSpace.inner_single_right]
  simp

def direction (A : Form) : Direction :=
  if h : 0 < ‖A‖ then
    ⟨‖A‖⁻¹ • vector A,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,norm_vector,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne'])⟩
  else ⟨axis 0,mem_sphere_zero_iff_norm.mpr (axis_norm _)⟩

theorem direction_eq {A : Form} (h : 0 < ‖A‖) :
    (direction A : Space) = ‖A‖⁻¹ • vector A := by rw [direction,dite_eq_left h]

theorem direction_inner {A : Form} (h : 0 < ‖A‖) (v : Space) :
    ⟪(direction A : Space),v⟫_ℝ = A v / ‖A‖ := by
  rw [direction_eq h,real_inner_smul_left,vector_apply,div_eq_inv_mul]

theorem measurable_direction {T : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] {A : T → Form} (hA : Continuous A) :
    Measurable fun t => direction (A t) := by
  have he (t : T) : (direction (A t) : Space) =
      if 0 < ‖A t‖ then ‖A t‖⁻¹ • vector (A t) else axis 0 := by
    unfold direction
    split <;> rfl
  have h : Measurable (fun t => (direction (A t) : Space)) := by
    simp_rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const hA.norm.measurable)
      (hA.norm.measurable.inv.smul (continuous_vector.comp hA).measurable) measurable_const
  exact h.subtype_mk (h := fun t => (direction (A t)).property)

theorem large_row {A : Form} (h : 0 < ‖A‖) :
    ∃ i : Fin 3, ‖A‖ / 3 ≤ |A (axis i)| := by
  by_contra! hn
  have ht := norm_le_of_coord (by positivity : 0 ≤ ‖A‖ / 3)
    (x := vector A) (fun i => by rw [← coord_eq]; exact (hn i).le)
  rw [norm_vector] at ht
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
