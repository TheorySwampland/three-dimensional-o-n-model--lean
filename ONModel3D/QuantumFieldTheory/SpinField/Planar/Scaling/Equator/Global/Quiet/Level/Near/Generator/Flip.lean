module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reversal of a radial profile is the radius-two disk inversion.
The normalized preparation is real, so the physical modular mirror
acts on it by just this reversal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator

open Critical Critical.Interaction MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open Inversion (denominator denominator_pos)

theorem axis_turn {x : Point 2} (hx : x ∈ future) : axis (Disk.turn 0 2 x) = -axis x := by
  have h₀ : planeLift 0 = 0 := by
    funext i
    fin_cases i <;> simp [planeLift]
  have hr := Disk.turn_radius 0 two_pos hx
  have hp := Disk.centre_pos 0 hx
  rw [h₀,sub_zero,sub_zero] at hr
  rw [h₀,sub_zero] at hp
  rw [axis,axis,denominator,denominator,hr]
  field_simp
  ring

theorem pullback (d T : ℝ) (f : ℝ → ℝ) (x : Point 2) (hx : x ∈ future) :
    radial d T (reverse f) x = Disk.factor 0 2 x ^ d * radial d T f (Disk.turn 0 2 x) := by
  rw [radial,radial,source,source,Function.comp_apply,Function.comp_apply,reverse,axis_turn hx,
    Disk.great_weight d 0 (by norm_num : (2:ℝ)^2 = 4 + ‖(0:ℂ)‖^2) x hx]
  ring

variable {Q : FieldLaw 2} {Δ c A B T : ℝ} {f : ℝ → ℝ}
    {X : Field 2 → ℝ}
    (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)

theorem field_real (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    (Disk.Path.recordStar Q).act (fieldSource hx) = fieldSource hx := by
  rw [fieldSource,map_smulₛₗ,Complex.conj_ofReal,expVector,Disk.Path.recordStar_project]
  refine congrArg _ (congrArg (project Q) (Lp.ext ?_))
  refine (Rigid.Special.Axis.Dilation.Reality.square_ae _ _).trans ?_
  filter_upwards [lift_ae hx] with x hx'
  rw [hx',Complex.conj_ofReal]

theorem flip (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hA : 0 < A) (hB : 0 < B)
    (hF : Upper (3-Δ) A (radial (3-Δ) T f))
    (hG : Upper (3-Δ) B (radial (3-Δ) T (reverse f))) :
    let x := vector hu (radial (3-Δ) T f)
    (Disk.Path.recordStar Q).act x = x ∧
      Disk.lawCircle hd hc hm 0 two_pos x = vector hu (radial (3-Δ) T (reverse f)) := by
  obtain ⟨X,hx,hX,he⟩ := vector_spec hu hΔ hr hF hA
  obtain ⟨Y,hy,hY,he'⟩ := vector_spec hu hΔ hr hG hB
  have h := Disk.transfer hd hc hm hu ⟨hΔ.1,by linarith only [hΔ.2]⟩ 0 two_pos
    hF hG (pullback _ _ _) hX hY
  have hh : Disk.lawCircle hd hc hm 0 two_pos (expVector hx) = expVector hy :=
    h.project (f := fun x => (Real.exp x : ℂ)) (by fun_prop) (lift_ae hx) (lift_ae hy)
  have hn : ‖expVector hx‖ = ‖expVector hy‖ := by
    rw [← hh,LinearIsometryEquiv.norm_map]
  dsimp only
  rw [he,he']
  refine ⟨field_real hx,?_⟩
  rw [fieldSource,fieldSource,map_smul,hh,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Generator
