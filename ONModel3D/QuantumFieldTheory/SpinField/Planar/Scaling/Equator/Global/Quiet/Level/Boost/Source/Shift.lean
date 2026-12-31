module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource

/-! The pullback of a reading by a spatial shift has the same
exponential integrability. Its exponential vector is carried back
to the initial one by the forward motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory Real
open Refined.Relocate (relocate relocate_ae)
open Disk (shiftKeeps)
open Planar.Recovery.Plane (project)

variable {Q : FieldLaw 2} {Δ : ℝ} (hc : Stress.ConformalLaw Q Δ) (w : ℂ)
    {X : Lp ℝ 2 Q.toMeasure}

theorem relocate_mem (hx : MemLp (fun y => exp (X y)) 2 Q.toMeasure) :
    MemLp (fun y => exp (relocate hc w X y)) 2 Q.toMeasure := by
  refine (hx.comp_measurePreserving (shiftKeeps hc w).symm.preserving).ae_eq ?_
  exact (relocate_ae hc w X).symm.fun_comp exp

theorem exp_relocate (hx : MemLp (fun y => exp (X y)) 2 Q.toMeasure) :
    (shiftKeeps hc w).act (expVector (relocate_mem hc w hx)) = expVector hx := by
  let k := (shiftKeeps hc w).symm
  suffices k.act (expVector hx) = expVector (relocate_mem hc w hx) by
    rw [← this,Keeps.act_symm]
  rw [expVector,k.act_project,expVector]
  refine congrArg (project Q) (Lp.ext ?_)
  filter_upwards [k.lift_ae (Level.lift hx),k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae hx),
    relocate_ae hc w X,lift_ae (relocate_mem hc w hx)] with y h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄]
  exact congrArg (fun z : ℝ => (exp z:ℂ)) h₃.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
