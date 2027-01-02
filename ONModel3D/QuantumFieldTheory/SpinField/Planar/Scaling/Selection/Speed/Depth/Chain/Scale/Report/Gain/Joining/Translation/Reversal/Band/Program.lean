module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Band.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Forget

/-! Install the new finite-width issue only when a label is actually consumed. The ordinary branch is the same complete physical kernel, with its old-leg reporting unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace

open Shield.Frontier.Letter.Activation.Route.Trace
open Finset
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Band.Input G T u r b a₀ θ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000

def body (X : Finset Site) :
    Body I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (fee G T b r C Z) where
  ordinary S := A.bare h hs hb hw (R.measurable S none) X
  marked := Band.patch R E hb hτ hw hC X
  ordinary_priced S := A.natural h hs hb hw (R.measurable S none) X
  marked_priced := Band.priced R E hb hτ hw hC X

def program (X : Finset Site) :
    Kernels I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (Bulk.rate G T b r C)
      (fee G T b r C Z) where
  ordinary S := settled A h hs hb hw (R.measurable S none) X
  localPart S i z := Band.issue R (E z) hb hτ hw hC S i
  ordinary_priced S := settled_natural A h hs hb hw (R.measurable S none) X
  local_priced S i z := Band.natural R (E z) hb hτ hw hC S i
  positive := (Band.patch R E hb hτ hw hC X).positive
  total a _ _ j S w := collect hC a j S w X
    (fun i z => Band.issue R (E z) hb hτ hw hC S i)
    (fun z => Band.credit R (E z) hb hτ hw hC a j S Sᶜ w)

theorem program_forget (X : Finset Site) (a : Wide) (j : ℕ) (w : State I Z G u r X)
    (f : Table.Map (Label.State I Z G u r X)) :
    N.eval _ ((record (program A h hs hb hw R E hC hτ X)).run a j w)
        (N.pre forget measurable_forget f) =
      N.eval _ ((body A h hs hb hw R E hC hτ X).record.run a j (forget w)) f := by
  simp only [Route.Trace.record,program,Route.Trace.run,Route.Trace.lift,Bare.visit,body,Body.record,Patch.total,
    Patch.original,Patch.update,Label.keep,Band.patch,forget,map_add,_root_.add_apply,
    map_sum,_root_.sum_apply,N.eval_reindex]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_)
  · let g := N.pre (Prod.mk w.1) (measurable_const.prodMk measurable_id) f
    refine Eq.trans ?_ (settled_forget A h hs hb hw (R.measurable w.1.seen none) X a j w.2.2 g)
    refine congrArg (N.eval _ _) (Table.ext fun p => ?_)
    simp only [g,N.pre_apply,forget,Bare.track]
  refine congrArg (N.eval _ _) (Table.ext fun y => ?_)
  simp [N.pre_apply,Bare.track,forget]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band.Trace
end
