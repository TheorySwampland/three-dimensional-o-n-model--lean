module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Contour

/-! Read a weighted analytic orbit at any signed time and retain the original right input map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter Network
open scoped Topology Classical

variable {D E V X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ γ η ρ C : ℝ} {P : ℕ → E →L[ℝ] V}
local notation "Row" => Table.Map (Unit × ℕ)
local notation "Op" => E →L[ℝ] V
local notation "Col" => D →L[ℝ] E
local notation "Out" => D →L[ℝ] V

set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

open Resolve
open Exterior (orbit weight weight_pos)
open Chart.Phase (along)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : G →L[ℝ] G}

theorem orbit_at (hγ : γ ∈ Set.Ioc (0:ℝ) 1)
    (hu : IsUnit M) (hf : IsUnit (Resolve.upper D γ M)) (hb : IsUnit (Resolve.lower D γ M))
    (Y : G →L[ℝ] E) (R : D →L[ℝ] G) (t : ℤ) :
    branch t (Exterior.orbit D γ M Y R) = Exterior.weight γ t • Y.comp ((along M t).comp R) := by
  rw [Exterior.orbit,ContinuousLinearMap.comp_apply,Exterior.roll_read hγ,add_zero,
    mul_inv_cancel₀ (Exterior.weight_pos hγ.1 t).ne',one_smul,Resolve.branch_analytic hu hf hb,
    ContinuousLinearMap.comp_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
