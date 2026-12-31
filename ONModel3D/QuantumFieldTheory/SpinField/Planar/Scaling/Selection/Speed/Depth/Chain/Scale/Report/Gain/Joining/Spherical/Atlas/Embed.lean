module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Grid
public import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The Euclidean reflection plane at time one half becomes the
equator in the chart used for all physical trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

open Letter.Packet.Field.Plane (above)
open Function (HasTemperateGrowth)

def origin : Point 2 := Pi.single 0 (1/2)
def embed (x : Point 2) := chart north (x-origin)

theorem embed_norm (x : Point 2) : ‖embed x‖ = 1 := chart_norm _ _

theorem embed_continuous : Continuous embed :=
  (chart_continuous north).comp (continuous_id.sub continuous_const)

theorem embed_first (x : Point 2) : embed x 0 = unit (x-origin) * (x 0 - 1/2) := by
  rw [embed,chart,swing_self]
  change stereo (x-origin) (0:Fin 3).castSucc = _
  rw [stereo_apply,Pi.sub_apply,origin,Pi.single_eq_same]

theorem embed_half (x : Point 2) : embed x ∈ half ↔ x ∈ above := by
  change 0 < embed x 0 ↔ 1/2 < x 0
  rw [embed_first,mul_pos_iff_of_pos_left (unit_pos _),sub_pos]

theorem embed_reflect (x : Point 2) :
    embed (Collision.Mirror.point (1/2) x) = flip (embed x) := by
  let y := Collision.Mirror.point (1/2) x
  have h (i : Fin 3) : (y-origin) i = if i = 0 then -(x-origin) i else (x-origin) i := by
    unfold y origin
    rw [Pi.sub_apply,Pi.sub_apply,Collision.Mirror.point_apply]
    by_cases hi : i = 0 <;> simp [hi]; ring
  have hu : unit (y-origin) = unit (x-origin) := by
    rw [unit,unit,radius_sq,radius_sq]
    simp [h]
    ring
  change chart north (y-origin) = flip (chart north (x-origin))
  rw [chart,chart,swing_self,swing_self]
  ext i
  fin_cases i <;> simp [flip,stereo,flat,north,hu,h]; ring

def plane : Point 2 →L[ℝ] Space := LinearMap.toContinuousLinearMap
  { toFun := flat
    map_add' x y := by ext i; fin_cases i <;> simp [flat]
    map_smul' c x := by ext i; fin_cases i <;> simp [flat] }

theorem plane_sq (x : Point 2) : ‖plane x‖^2 = QFTInfra.Foundation.radius x ^ 2 := by
  change ‖flat x‖^2 = _
  rw [norm_sq,radius_sq]
  simp [flat]

theorem unit_growth : HasTemperateGrowth unit := by
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (-1)).comp
    ((1/2:ℝ) • plane).hasTemperateGrowth
  have he : unit = (fun x : Space => (1 + ‖x‖^2) ^ (-1:ℝ)) ∘ ⇑((1/2:ℝ) • plane) := by
    funext x
    rw [Function.comp_apply,_root_.smul_apply,norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2),mul_pow,plane_sq,
      Real.rpow_neg_one,unit]
    field_simp
    ring
  exact he.symm ▸ h

theorem embed_growth : HasTemperateGrowth embed := by
  have hs : HasTemperateGrowth stereo :=
    (unit_growth.smul plane.hasTemperateGrowth).add
      ((((HasTemperateGrowth.const 2).mul unit_growth).sub (HasTemperateGrowth.const 1)).smul
        (HasTemperateGrowth.const north))
  have he : embed = stereo ∘ (fun x => x-origin) := by
    funext x
    rw [embed,chart,swing_self]
    rfl
  rw [he]
  exact hs.comp (HasTemperateGrowth.id'.sub (HasTemperateGrowth.const origin))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
