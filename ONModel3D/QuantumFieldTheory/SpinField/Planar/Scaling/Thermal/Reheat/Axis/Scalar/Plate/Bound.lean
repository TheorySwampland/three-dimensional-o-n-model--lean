module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Dilation.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Family

/-! The tensor vacuum bound at unit time gives a degree-three
bound at all positive times by using the same field units as the
probe Gram. The constant is uniform on the thermal orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

def reading (F : Entries) (i j : Fin 3) (t : ℝ) (p : Probe) : ℂ :=
  F p.n p.label p.position i j (axisPoint (-t))

def UnitBound {Q : FieldLaw 2} (B : Reflection Q) (F : Entries) (D : ℝ) : Prop :=
  ∀ i j, Bounded B.vector (reading F i j 1) D

def Estimate {Q : FieldLaw 2} (B : Reflection Q) (F : Entries) (D : ℝ) : Prop :=
  ∀ t > (0:ℝ), ∀ i j, Bounded B.vector (reading F i j t) (D * (t^3)⁻¹)

theorem estimate {S : LatticeFamily} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S)
    (h : ∀ r > (0:ℝ), ∃ (B' : Reflection (action (Real.log r) Q)) (F' : Entries),
      Rescaled Q r F F' ∧ UnitBound B' F' D) : Estimate B F D := by
  intro t ht i j
  obtain ⟨B',F',hr,hu⟩ := h t ht
  refine Reflection.bound_of_dilate hS hg hη hc hC hQ t ht B B'
    (show 0 < t^3 by positivity) (fun p => ?_) (hu i j)
  have hx : t • axisPoint (-1) = axisPoint (-t) := by
    rw [axisPoint,← Pi.single_smul,smul_eq_mul,mul_neg_one]
    rfl
  rw [reading,hr p i j _ (p.separated one_pos),hx,Complex.ofReal_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
