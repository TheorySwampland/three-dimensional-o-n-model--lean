module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Action

/-! Real compact waves are fixed by time reflection. Disk inversion preserves their generating set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space project)
open Rigid.Special.Axis.Dilation
open Disk (shiftKeeps)
open Cap.Scalar (Test)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ s : ℝ}

theorem real_wave (a : Test Q c) : (Disk.Path.recordStar Q).act a.wave = a.wave := by
  rw [Test.wave,expVector,Disk.Path.recordStar_project]
  refine congrArg (project Q) (Lp.ext ?_)
  refine (Reality.square_ae _ _).trans ?_
  filter_upwards [lift_ae a.finite] with x hx
  rw [hx,Complex.conj_ofReal]

theorem inverted (d : Scalar.Law Q c Δ) (hs : 0 < s) (a : Test Q c) :
    ∃ b : Test Q c, b.wave = Disk.Path.atRadius d.scales d.conformal d.plane hs a.wave := by
  let h := shiftKeeps d.conformal 0
  let e := a.offset d.conformal (-0)
  have he : h.symm.act e.wave = a.wave := by
    have hh := a.twice d.conformal (-0)
    rw [neg_neg] at hh
    exact (e.offset_wave d.conformal 0).symm.trans hh
  refine ⟨(e.circle d 0 hs).offset d.conformal 0,?_⟩
  rw [Test.offset_wave,← Test.circle_wave,Disk.lawCircle_apply,Disk.Path.atRadius_apply,he]
  exact h.symm.act_symm _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
