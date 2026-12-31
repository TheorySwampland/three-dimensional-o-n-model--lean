module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Saturation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Action.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical horizontal derivatives are the outputs of the next label.
The exact real coefficient at half-time gives the sharp norm there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Thermal.Dose.Transport.Physical (unitRadial Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation Point)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Dilation (Continues along)
open Peak.Wall.Width (output)
open WallFilter WallFilter.Cone WallFilter.Ray
open WallFilter.Action (horizontal horizontal_read)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x : H} {n : ℕ} {s t : ℝ} {M : Translation H} {u v : Point} {A B : TubeAxis H}

local notation "T" => unitRadial J l p

def atWall (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H)
    (n : ℕ) (s : ℝ) (x : H) : H := output J l p s ((s^n)⁻¹ • x)

theorem atWall_norm (hs : 0 < s) (n : ℕ) (x : H) :
    ‖atWall J l p n s x‖ = ‖bend J l p 1 x‖/s^n := by
  rw [atWall,output_scale hs,LinearIsometryEquiv.norm_map,ContinuousLinearMap.map_smul_of_tower,
    norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem atWall_heat (hh : Heats J l p) (hx : x ∈ layer T n)
    (hs : 0 < s) (ht : 0 ≤ t) : p t (atWall J l p n s x) = atWall J l p n (s+t) x := by
  have hm := heat_layer hh hx hs ht
  rw [Real.rpow_neg hs.le,Real.rpow_natCast,Real.rpow_neg (by positivity),Real.rpow_natCast] at hm
  simpa only [atWall,← plane_apply,ContinuousLinearMap.map_smul_of_tower] using hm

variable [CompleteSpace H] (ha : Continues A (along M u)) (hb : Continues B (along M v))
    (h : Direction J l p (heat A) (heat B))

include ha hb h

theorem atWall_deriv (hx : x ∈ layer T n) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => M.op (t • (u-v)) (atWall J l p n s x))
      (atWall J l p (n+1) s ((horizontal h).up x)) 0 := by
  have hm := horizontal_read ha hb h ((layer T n).smul_of_tower_mem ((s^n)⁻¹) hx) hs
  refine hm.congr_deriv ?_
  rw [atWall,LinearMap.map_smul_of_tower,← plane_apply,← plane_apply,
    ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,smul_smul,
    pow_succ,mul_inv_rev]

theorem atWall_saturated (hx : x ∈ layer T 3) (hp : WallFilter.Cone.Branch p)
    (hz : fall J l p x = 0)
    (he : ∀ t : ℝ, (⟪atWall J l p 3 (1/2) x,
      M.op (t • (u-v)) (atWall J l p 3 (1/2) x)⟫_ℂ).re =
        ‖atWall J l p 3 (1/2) x‖^2/(1+t^2)^3) :
    fall J l p ((horizontal h).up x) = 0 := by
  have hs : 0 < (1:ℝ)/2 := by norm_num
  have hx' : x ∈ layer T (↑(3:ℕ)) := by norm_num; exact hx
  have hm := second he (atWall_deriv ha hb h hx' hs)
  change ‖atWall J l p 4 (1/2) (Complex.I • upward J p (heat A) (heat B) x)‖^2 = _ at hm
  rw [atWall_norm hs,atWall_norm hs,map_smul,norm_smul,Complex.norm_I,one_mul] at hm
  ring_nf at hm
  have hu := saturated h hp hx hz (by linarith only [hm])
  change fall J l p (Complex.I • upward J p (heat A) (heat B) x) = 0
  rw [map_smul,hu,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
