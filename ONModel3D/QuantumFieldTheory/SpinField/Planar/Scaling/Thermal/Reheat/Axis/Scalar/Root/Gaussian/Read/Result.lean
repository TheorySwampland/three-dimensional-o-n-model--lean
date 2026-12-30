module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Settled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Center

/-! The tensor rule on an invariant family of thermal laws follows from the
single open estimate for one change of net without displacement. Its tensor
is the limit of the levels, and all readings of the rule use it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {H q γ η c C : ℝ}

theorem construct_of_settled (hu : d.Settled S K H q γ) (hH : 0 ≤ H) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) :
    ∃ (D : ℝ) (f : Rule S K D), f.tensor = (fun Q _ => d.limitTensor S Q) ∧
      f.Common ∧ f.Visible := by
  obtain ⟨U,q₁,γ₁,hU,hq₁,hγ₁,h₁⟩ := d.changes_of_settled hu hH hγ
  obtain ⟨V,q₂,γ₂,hV,hq₂,hγ₂,h₂⟩ := d.scalarBounds_of_undisplaced hu.undisplaced hH hγ
  exact d.construct_of_scalar hS hg hη hc hC hK _
    (d.observations h₁ hU hq₁ hγ₁ hS hg hη hc hC hK hKi) hV hq₂ hγ₂ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
