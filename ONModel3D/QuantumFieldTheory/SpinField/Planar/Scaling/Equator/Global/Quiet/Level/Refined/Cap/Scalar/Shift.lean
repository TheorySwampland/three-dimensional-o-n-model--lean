module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Limit
import Mathlib.Tactic.FinCases

/-! Translate a compact scalar source before turning about a distant
parallel line. The translation is needed only on the field space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test

open Critical Filter Real Set MeasureTheory
open Planar.Recovery.Plane (space)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane.Footprint (planeLift)
open Relocate (shift_apply)
open Disk (shiftKeeps)
open scoped Matrix ContDiff

variable {Q : FieldLaw 2} {c Δ : ℝ} (a : Test Q c) (hc : Stress.ConformalLaw Q Δ)

theorem shift_value (w : ℂ) (y : Field 2) :
    Level.value c (Relocate.shift w a.f) y =
      Level.value c a.f ((Selection.Letter.Packet.Field.Annulus.moveEquiv (planeLift w)).symm y) := by
  change c * y (componentTest 0 (Relocate.shift w a.f)) =
    c * y (SchwartzMap.compSubConstCLM ℝ (-planeLift w) (componentTest 0 a.f))
  refine congrArg (c * ·) (congrArg y (SchwartzMap.ext fun x => ?_))
  rw [SchwartzMap.compSubConstCLM_apply,componentTest_apply,componentTest_apply,shift_apply,
    sub_neg_eq_add]

theorem shifted_support {w : ℂ} {x : Point 2} (hx : x ∈ tsupport ⇑(Relocate.shift w a.f)) :
    x + planeLift w ∈ tsupport ⇑a.f := by
  have hs : tsupport ⇑(Relocate.shift w a.f) ⊆ (fun y => y+planeLift w) ⁻¹' tsupport ⇑a.f := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage (continuous_id.add_const _))
    intro z hz
    apply subset_closure
    change a.f (z + planeLift w) ≠ 0
    rwa [← shift_apply]
  exact hs hx

def offset (w : ℂ) : Test Q c where
  f := Relocate.shift w a.f
  support := a.support.comp_homeomorph (Homeomorph.subRight (-planeLift w))
  positive _ := a.positive _
  upper x hx := by
    have hh := a.upper _ (a.shifted_support hx)
    change 0 < x 0 + 0 at hh
    rwa [add_zero] at hh
  finite := by
    simp only [shift_value]
    exact a.finite.comp_measurePreserving (shiftKeeps hc w).symm.preserving

theorem offset_wave (w : ℂ) :
    (a.offset hc w).wave = (shiftKeeps hc w).symm.act a.wave := by
  rw [wave,wave,expVector,expVector,Keeps.act_project]
  let k := (shiftKeeps hc w).symm
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [lift_ae (a.offset hc w).finite,k.lift_ae (Level.lift a.finite),
    k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae a.finite)] with y h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  exact congrArg (fun t : ℝ => (exp t : ℂ)) (a.shift_value w y)

theorem twice (w : ℂ) : ((a.offset hc w).offset hc (-w)).wave = a.wave := by
  refine expVector_congr _ _ (.of_eq (funext fun y => ?_))
  change Level.value c (Relocate.shift (-w) (Relocate.shift w a.f)) y = _
  have he : Relocate.shift (-w) (Relocate.shift w a.f) = a.f := by
    refine SchwartzMap.ext fun x => ?_
    have hp : planeLift (-w) = -planeLift w := by
      ext i
      fin_cases i <;> simp [planeLift]
    rw [shift_apply,shift_apply,hp,← sub_eq_add_neg,sub_add_cancel]
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test
