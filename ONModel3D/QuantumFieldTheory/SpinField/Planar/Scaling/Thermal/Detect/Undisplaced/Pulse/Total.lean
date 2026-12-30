module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Local.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Pulse.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Pulse.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Pulse.Scale

/-! The residual comparison for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse

open Filter
open Block

variable {η c d : ℝ}

/-- The deletion radius and the mesh threshold are chosen before the row.
Only the largest block must fit inside its correlation length. -/
theorem residualFamily (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c)
    (hg : Reheat.Growth η c d) : Block.ResidualFamily := by
  obtain ⟨K,hK,hf⟩ := Far.estimate ht hη hc hg
  apply residualFamily_of_loss
  intro M δ hM hδ
  obtain ⟨γ,C,hγ,he⟩ := Cost.envelope ht hη hc hg hM
  obtain ⟨u,hu,hu',hr⟩ := Cost.row_bill (C := C) hγ hM hδ
  refine ⟨u,Error.price K u,hu,hu',Error.price_pos hK hu,?_⟩
  filter_upwards [hr] with L hL β ν hν hmass
  intro I _ N r ω b j A B D y v J x hp hJ ha hb hab hscale hq
  have h₁ := hL.2 β ν hν (he β ν hν _ (width_pos L) hmass)
    hp hJ ha hb hab (fun e => (hscale e).1) x hq
  have h₂ := Error.loss hν (hf β ν hν _ hmass) hK hM hu hu' hL.1 hp ha hb hab hscale hq J
  exact h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse
end
