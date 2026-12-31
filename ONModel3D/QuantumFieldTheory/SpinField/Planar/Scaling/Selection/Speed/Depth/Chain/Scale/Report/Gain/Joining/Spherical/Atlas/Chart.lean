module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The chord between two points in a common chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

theorem norm_sq (z : Space) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]

theorem stereo_norm (x : Point 2) : ‖stereo x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_sq,stereo_last]
  change (stereo x (0 : Fin 3).castSucc)^2 + (stereo x (1 : Fin 3).castSucc)^2 +
    (stereo x (2 : Fin 3).castSucc)^2 + _ = _
  simp only [stereo_apply]
  have he := unit_eq x
  rw [radius_sq] at he
  linear_combination unit x * he

theorem chart_norm (z : Space) (x : Point 2) : ‖chart z x‖ = 1 := by
  rw [chart,LinearIsometryEquiv.norm_map,stereo_norm]

theorem distance_identity (x y : Point 2) :
    dist (stereo x) (stereo y) ^ 2 = unit x * unit y * radius (x-y)^2 := by
  rw [dist_eq_norm,norm_sq,radius_sq]
  simp only [PiLp.sub_apply,Pi.sub_apply,stereo_last]
  change (stereo x (0 : Fin 3).castSucc - stereo y (0 : Fin 3).castSucc)^2 +
    (stereo x (1 : Fin 3).castSucc - stereo y (1 : Fin 3).castSucc)^2 +
    (stereo x (2 : Fin 3).castSucc - stereo y (2 : Fin 3).castSucc)^2 + _ = _
  simp only [stereo_apply]
  have he := unit_eq x
  have hf := unit_eq y
  rw [radius_sq] at he hf
  linear_combination (unit x - unit y) * he + (unit y - unit x) * hf

theorem chart_dist (z : Space) (x y : Point 2) :
    dist (chart z x) (chart z y) = Real.sqrt (unit x * unit y) * radius (x-y) := by
  have hu := mul_pos (unit_pos x) (unit_pos y)
  have hr : 0 ≤ radius (x-y) := Real.sqrt_nonneg _
  rw [chart,chart,(swing z).isometry.dist_eq,← sq_eq_sq₀ dist_nonneg (by positivity),
    mul_pow,Real.sq_sqrt hu.le,distance_identity]

theorem coord_chart (z : Space) (x : Point 2) : coord z (chart z x) = x := by
  funext i
  rw [coord,chart,swing_involutive z,stereo_apply,stereo_last]
  have hu := unit_pos x
  rw [show 1 + (2*unit x - 1) = 2*unit x by ring]
  field_simp

theorem chart_inj (z : Space) : Function.Injective (chart z) :=
  Function.LeftInverse.injective (coord_chart z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
