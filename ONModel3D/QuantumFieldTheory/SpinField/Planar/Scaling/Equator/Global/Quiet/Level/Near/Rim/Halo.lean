module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rim.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Circle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A smooth rotationally invariant majorant around the edge.
Every signed perturbation between the two envelopes is ordered
in the positive cone of the vacuum square space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

open Critical Critical.Interaction Real Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Collision.Mirror (point point_apply)
open Inversion (denominator denominator_pos)
open Ward (Positive)
open scoped ContDiff Topology Matrix

variable {s A B Δ v : ℝ} {x : Point 2} {F G : Point 2 → ℝ}
    {Q : FieldLaw 2} {X Y : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => v • w) Δ}

def radialSquare (x : Point 2) := side x^2 + time x^2

theorem radialSquare_eq (x : Point 2) :
    radialSquare x = (x 2 ^ 2 + x 0 ^ 2) / denominator x ^ 2 := by
  rw [radialSquare,side,time,div_pow,div_pow,add_div]

theorem radialSquare_turn (θ : ℝ) (x : Point 2) :
    radialSquare (tiltMatrix θ *ᵥ x) = radialSquare x := by
  have he : denominator (tiltMatrix θ *ᵥ x) = denominator x := by
    rw [denominator,denominator,Stress.Geometry.interaction_radius,Stress.Geometry.interaction_radius,Stress.Geometry.radius_mulVec (tiltMatrix_orthogonal θ) x]
  rw [radialSquare_eq,radialSquare_eq,he,tiltMatrix_zero,tiltMatrix_two]
  exact congrArg (· / denominator x^2) (by
    linarith only [congrArg (· * (x 2^2+x 0^2)) (sin_sq_add_cos_sq θ)])

theorem radialSquare_even (x : Point 2) : radialSquare (point 0 x) = radialSquare x := by
  have he : denominator (point 0 x) = denominator x := by
    rw [denominator,denominator,square,square]
    simp [point_apply]
  rw [radialSquare_eq,radialSquare_eq,he]
  simp [point_apply]

def halo (s : ℝ) (x : Point 2) := smoothTransition (2-radialSquare x/s^2)

theorem round (s : ℝ) : Ward.Round (halo s) where
  smooth := smoothTransition.contDiff.comp
    (contDiff_const.sub (((side_smooth.pow 2).add (time_smooth.pow 2)).div_const _))
  nonneg _ := smoothTransition.nonneg _
  le _ := smoothTransition.le_one _
  even x := by rw [halo,halo,radialSquare_even]
  rot θ x := by rw [halo,halo,radialSquare_turn]

theorem halo_one (hs : 0 < s) (hx : radialSquare x ≤ s^2) : halo s x = 1 :=
  smoothTransition.one_of_one_le (by linarith only [(div_le_one (sq_pos_of_pos hs)).mpr hx])

theorem halo_confined (hs : 0 < s) (d : ℝ) :
    Band.Confined (2*s) (fun x => Sphere.weight d x * halo s x) := by
  intro θ p _ hh
  have h₁ : radialSquare (leafPoint θ p) < 2*s^2 := by
    apply lt_of_not_ge
    intro h
    apply right_ne_zero_of_mul hh
    exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hs)).mpr h))
  have h₂ : denominator (leafPoint θ p) = Strip.den p := by rw [denominator,leafPoint_radius,Strip.den]
  rw [radialSquare_eq,leafPoint_zero,leafPoint_two,h₂,div_lt_iff₀ (sq_pos_of_pos (Strip.den_pos _))] at h₁
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (Strip.den_pos _).le)
  have hh' := congrArg (· * (p 1)^2) (sin_sq_add_cos_sq θ)
  linarith only [hh',h₁,sq_abs (p 1),sq_nonneg (s * Strip.den p)]

theorem positive_sub (hd : Δ ∈ Ioo (0:ℝ) (3/2)) (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) B G)
    (hx : DensityReads hu (future.indicator F) X)
    (hy : DensityReads hu (future.indicator G) Y) (hh : ∀ x ∈ future, G x ≤ F x) :
    Positive hu (X-Y) := by
  refine (Positive.closed hu).mem_of_tendsto
    ((hx.limit hd hf.exhaust).sub (hy.limit hd hg.exhaust)) (.of_forall fun n => ?_)
  rw [reading_sub]
  refine Positive.window hu (Sphere.Probe.diff_window (hg.exhaust.window n)
    (hf.exhaust.window n) fun x => ?_)
  by_cases hm : x ∈ future
  · rw [Upper.cut_apply,Upper.cut_apply]
    exact mul_le_mul_of_nonneg_right (hh _ hm) (curb_nonneg _ _)
  rw [image_eq_zero_of_notMem_tsupport (fun h => hm (hg.cut_support n h))]
  exact (hf.exhaust.window n).2 _

theorem Inside.dominated (hs : 0 < s) (hA : 0 ≤ A)
    (hd : Δ ∈ Ioo (0:ℝ) (3/2)) (hf : Upper (3-Δ) A F) (h : Inside s F)
    (hx : DensityReads hu (future.indicator F) X)
    (hy : DensityReads hu (future.indicator fun x => Sphere.weight (3-Δ) x * halo s x) Y) :
    Positive hu (A • Y - X) := by
  have hg := (round s).upper (3-Δ)
  refine positive_sub hd (hg.smul hA) hf (hy.smul hd hg hA) hx (fun x hm => ?_)
  by_cases hz : F x = 0
  · rw [hz]
    exact mul_nonneg hA (hg.nonneg x)
  rw [halo_one hs (h x hm hz),mul_one]
  exact hf.le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim
end
