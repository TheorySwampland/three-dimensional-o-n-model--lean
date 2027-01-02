module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coordinates

/-! The observed band coordinates are orthogonal for the real sum pairing used by the two borders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Network Network.Flow Critical
open Eliminate (low bandTurn)
open Experiment.Price (rotate rotate_apply)
open Letter.Packet.Field.Annulus.Symmetry (action)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open scoped RealInnerProductSpace Classical

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P : ℝ}
    (sp : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))

local notation "τ" => bandTurn sp.system sp.orthogonal

theorem orthogonal (g : Group3) : Orthogonal (rotate sp e g) := by
  have hc (x y : low Q Δ P) :
      (∑ i, chart e x i * chart e y i) = ⟪x,y⟫ := by
    simp only [Coordinate.component]
    refine Eq.trans ?_ (e.sum_inner_mul_inner x y)
    exact Finset.sum_congr rfl fun i _ => congrArg (· * ⟪e i,y⟫) (real_inner_comm _ _)
  rintro x y
  obtain ⟨x,rfl⟩ := (chart e).surjective x
  obtain ⟨y,rfl⟩ := (chart e).surjective y
  simp only [rotate_apply,ContinuousLinearEquiv.symm_apply_apply,hc]
  exact (action sp.system sp.orthogonal g).inner_map_map x.val y.val

theorem onto (g : Group3) : Function.Surjective (rotate sp e g) := by
  intro y
  refine ⟨rotate sp e g⁻¹ y,?_⟩
  rw [Experiment.Price.rotate_mul,mul_inv_cancel,rotate_apply]
  have he (x : low Q Δ P) : τ 1 x = x := by
    apply Subtype.ext
    rw [Eliminate.bandTurn_apply,map_one]
    rfl
  rw [he,ContinuousLinearEquiv.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
