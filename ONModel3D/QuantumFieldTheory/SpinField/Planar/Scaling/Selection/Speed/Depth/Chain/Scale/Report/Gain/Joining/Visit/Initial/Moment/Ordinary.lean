module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Book

/-! An actual reading at the perturbed law gives an ordinary tester without the weight on non-vacuum marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Letter.Period.Magnetic.Initial.Place (Valid)
open Critical.Interaction (Kernel)
open Calibration.High (weight)
open Calibration.High.Interpret (Stamp)

variable {κ : Type} [Fintype κ] {F : Frame κ} {u a γ d : ℝ}
    {η : Wide} {o : F.Tables} {h : Slot.Room F u η γ} {v : Table.Map F.Tone}
    {K : Kernel 2}

theorem ordinary_stamp (s : Stamp h a o v) (he : s.L = Grade.law K d) :
    Probe.Ordinary η (F.put o η.width v) K d := by
  intro w hw hp
  have hz : count w.2 = 0 := sum_eq_zero fun i _ => hp i
  have hm : Mark.word ℝ w ∈ Mark.inside ℝ :=
    Submodule.subset_span ⟨_,Mark.plain_interior h.fit hw.1 hp,rfl⟩
  rw [s.reads,Calibration.High.weight,hz,pow_zero,one_mul,s.b.state_eq s.L s.D s.printed hw.1 hw.2,
    s.b.plain s.L s.D h.fit hw.1 hp,he,Grade.law_agrees K d _ hm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
