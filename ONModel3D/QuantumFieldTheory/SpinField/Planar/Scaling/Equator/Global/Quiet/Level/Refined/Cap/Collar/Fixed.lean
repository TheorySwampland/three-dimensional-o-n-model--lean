module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Reality
import Mathlib.Tactic.Linarith

/-! The compact spherical source retains exact great-circle invariance and reality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar


open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ d T R : ℝ} {n : ℕ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

open Disk (lawCircle)
open Planar.Recovery.Plane (past halfSpace recordSpace)

variable (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w)) (hT : 0 < T)

theorem circle (n : ℕ) (w : ℂ) (hR : 0 < R) (he : R^2 = 4 + ‖w‖^2) :
    lawCircle hd hc hm w hR (source hu hΔ hg hT n) = source hu hΔ hg hT n := by
  have h := upper hT.le (3-Δ) n
  have hr := reads hu hT.le n
  have hi := Disk.transfer hd hc hm hu ⟨hΔ.1,by linarith only [hΔ.2]⟩ w hR h h
    (fixed _ _ _ w he) hr hr
  have hx := finite hu hΔ hg hT n
  have hy : lawCircle hd hc hm w hR (expVector hx) = expVector hx :=
    hi.project (f := fun t => (exp t : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_exp) (lift_ae hx) (lift_ae hx)
  rw [source,fieldSource,map_smul,hy]

theorem generator (n : ℕ) :
    ∃ a : Scalar.Test Q c, source hu hΔ hg hT n = ((‖a.wave‖⁻¹:ℝ):ℂ) • a.wave := by
  have hx := finite hu hΔ hg hT n
  let f := test (3-Δ) T n
  have h : MemLp (fun w => exp (Level.value c f w)) 2 Q.toMeasure :=
    hx.ae_eq ((reading_ae hu f).fun_comp exp)
  let a : Scalar.Test Q c := ⟨f,(valid _ hT.le n).1,(valid _ hT.le n).2,fun _ h => support _ _ _ h,h⟩
  have he : expVector hx = a.wave := expVector_congr hx h (reading_ae hu f)
  refine ⟨a,?_⟩
  rw [source,fieldSource,he]

theorem real (n : ℕ) : (Disk.Path.recordStar Q).act (source hu hΔ hg hT n) = source hu hΔ hg hT n := by
  obtain ⟨a,ha⟩ := generator hu hΔ hg hT n
  rw [ha,map_smulₛₗ,Complex.conj_ofReal,Quest.real_wave]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
end
