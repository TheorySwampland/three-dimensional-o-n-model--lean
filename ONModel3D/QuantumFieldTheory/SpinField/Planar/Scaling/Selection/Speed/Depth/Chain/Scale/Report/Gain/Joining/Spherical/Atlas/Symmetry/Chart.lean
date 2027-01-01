module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Symmetry.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Tangent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The whole chart, its inverse coordinates, and its length
factor intertwine the signed permutation action on physical space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


open Planar.Recovery.Letter.Restart.Symmetry (Signed point point_linear)



theorem turn_swing (π : Rotation) (z p : Space) :
    swing (turn π z) (turn π p) = turn π (swing z p) := by
  have he : north - turn π z = turn π (north-z) := by rw [map_sub,turn_north]
  rw [swing_formula,swing_formula,he,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map]
  conv_rhs => rw [map_neg,map_sub,map_nsmul,map_smul]

theorem turn_flat (π : Rotation) (x : Point 2) : turn π (flat x) = flat (point π x) := by
  have he (y : Point 2) (i : Fin 3) : flat y i.castSucc = y i := by fin_cases i <;> rfl
  ext i
  cases i using Fin.lastCases with
  | last =>
    change turn π (flat x) 3 = _
    rw [turn_last]
    rfl
  | cast i =>
    rw [turn_cast,he,he]
    exact ((π⁻¹).vector_apply x i).symm

theorem point_unit (π : Rotation) (x : Point 2) : unit (point π x) = unit x := by
  have he (y : Point 2) : QFTInfra.Foundation.radius y ^ 2 = ‖flat y‖^2 := by
    rw [radius_sq,norm_sq]
    simp [flat]
  rw [unit,unit,he,he,← turn_flat,LinearIsometryEquiv.norm_map]

theorem turn_chart (π : Rotation) (z : Space) (x : Point 2) :
    chart (turn π z) (point π x) = turn π (chart z x) := by
  rw [chart,chart,← turn_swing]
  congr 1
  rw [stereo,stereo,map_add,map_smul,map_smul,turn_north,turn_flat,point_unit]

theorem turn_coord (π : Rotation) (z p : Space) :
    coord (turn π z) (turn π p) = point π (coord z p) := by
  funext i
  change _ = (π⁻¹).vector (coord z p) i
  rw [Signed.vector_apply,coord,turn_swing,turn_cast,turn_last,coord]
  ring

theorem turn_one (z : Space) : turn 1 z = z := by
  ext i
  cases i using Fin.lastCases with
  | last => exact turn_last _ _
  | cast i =>
    rw [turn_cast,inv_one]
    change (1:ℝ) * _ = _
    rw [one_mul]
    rfl

theorem turn_mul (π σ : Rotation) (z : Space) : turn (π*σ) z = turn π (turn σ z) := by
  have hc (ρ : Rotation) (p : Space) (i : Fin 3) :
      turn ρ p i.castSucc = point ρ (fun j => p j.castSucc) i :=
    (turn_cast _ _ _).trans ((ρ⁻¹).vector_apply (fun j => p j.castSucc) i).symm
  ext i
  cases i using Fin.lastCases with
  | last => exact (turn_last _ _).trans ((turn_last _ _).trans (turn_last _ _)).symm
  | cast i =>
    rw [hc,hc,map_mul]
    simp_rw [hc]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
