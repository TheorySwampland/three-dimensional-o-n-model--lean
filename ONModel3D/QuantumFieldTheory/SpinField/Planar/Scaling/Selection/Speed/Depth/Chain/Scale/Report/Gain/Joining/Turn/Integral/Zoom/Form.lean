module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.System

/-! The scalar table in the measured refinement is bounded by construction. Evaluate the exact density on a single direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Room (tag SoundAt Proper)
open Acceleration.Start
open Transfer (Values)
open Transfer.RealArc (atoms dual)
open scoped Classical
variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {V W : Values} {o : F.Tables} {d : ℕ}

variable (s : F.Solvable ι T d o V)

def light (W : Values) : Table.Map ℕ :=
  tabulate (powers (F.finer T.finer).val (bounded ((F.gauge s.steady T.finer s.fine).form W) ()))

theorem light_apply (W : Values) (n : ℕ) :
    light s W n = (Transfer.RealArc.shrink s).form W n := rfl

set_option maxHeartbeats 800000 in
theorem form (hs : Physical.Sums (atoms s) rfl W) (hw : SoundAt F T F.bound (w,q))
    (j : Fin d) :
    s.density.form W (w,q,j) =
      Transfer.localValue F T W W (Physical.column (atoms s) W (Pi.single j 1))
        ((dual s).form W) (light s W) w q := by
  rw [Physical.density_form (atoms s) rfl (Pi.single j 1) (dual s) rfl hs hw (light s W)
    (Transfer.RealArc.shrink s) rfl (light_apply s W)]
  simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom
end
