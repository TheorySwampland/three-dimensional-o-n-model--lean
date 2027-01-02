module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Period
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contract the two full sequences with the signed layer table by one bounded bilinear operator. The summability margin pays for undoing the analytic discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {X G E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}

variable {H V U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V} (L : V →L[ℝ] U)
local notation "Col" => Flow.Column X G
local notation "Lines" => Both (Flow.Column X G)
local notation "Out" => X →L[ℝ] U


def packet (θ : ℝ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V) (j : ℤ) :
    H →L[ℝ] (Lines) →L[ℝ] Out :=
  (θ^j.natAbs)⁻¹ •
    (((ContinuousLinearMap.compL ℝ (Lines) (Col) (Out)).flip (branch j)).comp
      ((ContinuousLinearMap.compL ℝ X G U).comp
        ((ContinuousLinearMap.compL ℝ G V U L).comp (Y j))))

theorem packet_apply (θ : ℝ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V) (j : ℤ)
    (z : H) (p : Lines) :
    packet L θ Y j z p = (θ^j.natAbs)⁻¹ • (L.comp (Y j z)).comp (branch j p) := rfl

theorem packet_norm (h : 0 < θ) (j : ℤ) (z : H) (p : Lines) :
    ‖packet L θ Y j z p‖ ≤ ‖Y j‖ * (θ^j.natAbs)⁻¹ * ‖L‖ * ‖z‖ * ‖p‖ := by
  rw [packet_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (θ^j.natAbs)⁻¹)]
  have h₁ : ‖L.comp (Y j z)‖ ≤ ‖L‖ * (‖Y j‖ * ‖z‖) :=
    (L.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ((Y j).le_opNorm z) (norm_nonneg _))
  have h₂ := ((L.comp (Y j z)).opNorm_comp_le (branch j p)).trans
    (mul_le_mul h₁ (branch_bound p j) (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (θ^j.natAbs)⁻¹)).trans_eq
    (by ring)

def contract (θ : ℝ) (Y : ℤ → H →L[ℝ] G →L[ℝ] V) :
    H →L[ℝ] (Lines) →L[ℝ] Out :=
  Fold.assemble_layers (packet L θ Y)

theorem contract_sum [CompleteSpace U] (hY : PaidLayers θ Y) (ht : 0 < θ)
    (z : H) (p : Lines) :
    HasSum (fun j : ℤ => (θ^j.natAbs)⁻¹ • (L.comp (Y j z)).comp (branch j p))
      (contract L θ Y z p) :=
  Fold.assemble_apply (packet L θ Y)
    (u := fun j => ‖Y j‖ * (θ^j.natAbs)⁻¹ * ‖L‖) (Summable.mul_right _ hY)
    (fun j => by positivity) (packet_norm L ht) z p

theorem contract_at [CompleteSpace U] (hY : PaidLayers θ Y) (ht : 0 < θ)
    (z : H) (p : Lines) (v : ℤ → Col)
    (he : ∀ j, branch j p = θ^j.natAbs • v j) :
    HasSum (fun j : ℤ => (L.comp (Y j z)).comp (v j)) (contract L θ Y z p) := by
  refine (contract_sum L hY ht z p).congr_fun fun j => ?_
  rw [he,ContinuousLinearMap.comp_smul,inv_smul_smul₀ (pow_pos ht _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
