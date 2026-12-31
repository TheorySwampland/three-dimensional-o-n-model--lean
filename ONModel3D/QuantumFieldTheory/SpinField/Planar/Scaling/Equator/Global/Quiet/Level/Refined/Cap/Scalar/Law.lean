module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Transport
import Mathlib.Tactic.Positivity

/-! The compact windows used to pass between coordinates are
admissible before and after each motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space project vacuum vacuum_ae future past halfSpace recordSpace)
open Projection (Inside)

variable {Q : FieldLaw 2} {c Δ : ℝ}

structure Law (Q : FieldLaw 2) (c Δ : ℝ) : Prop where
  unit : Stress.UnitCovariance (Q.map fun w => c • w) Δ
  regular : FirstZero.RegularLaw (Q.map fun w => c • w)
  scales : Scales Q Δ
  conformal : Stress.ConformalLaw Q Δ
  plane : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q
  tilts : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure

theorem Test.inside (a : Test Q c) : Inside future a.f :=
  ⟨a.support,fun x hx => a.upper x hx⟩

theorem Test.window (a : Test Q c) : Collision.Window a.f := ⟨a.support,a.positive⟩

theorem Law.mem (h : Law Q c Δ) {f : RealTest} (hf : Collision.Window f) :
    MemLp (fun w => exp (Level.value c f w)) 2 Q.toMeasure := by
  have hp : 0 < ‖reading h.unit f‖+1 := by positivity
  have ht := Level.Even.tame_reading h.unit h.regular hp hf
    (le_add_of_nonneg_right zero_le_one)
  exact (ht.exp_mem rate_pos hp).ae_eq ((reading_ae h.unit f).fun_comp exp)

theorem value_zero (c : ℝ) (w : Field 2) : Level.value c 0 w = 0 := by
  have he : componentTest (N := 2) 0 0 = 0 := by
    refine SchwartzMap.ext fun x => ?_
    rw [componentTest_apply]
    exact zero_smul ℝ _
  rw [Level.value,he,map_zero]

def empty (Q : FieldLaw 2) (c : ℝ) : Test Q c where
  f := 0
  support := by unfold HasCompactSupport; simp
  positive _ := le_rfl
  upper := by simp
  finite := by simpa [value_zero] using (memLp_const (μ := Q.toMeasure) (p := 2) (1:ℝ))

theorem empty_wave (Q : FieldLaw 2) (c : ℝ) : (empty Q c).wave = Planar.Recovery.Plane.vacuum Q := by
  have he : Level.lift (empty Q c).finite = (Planar.Recovery.Plane.vacuum Q).val := by
    apply Lp.ext
    filter_upwards [lift_ae (empty Q c).finite,vacuum_ae Q] with w hw hv
    rw [hw,hv]
    change (exp (Level.value c 0 w) : ℂ) = _
    simp [value_zero]
  rw [Test.wave,expVector,he]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
