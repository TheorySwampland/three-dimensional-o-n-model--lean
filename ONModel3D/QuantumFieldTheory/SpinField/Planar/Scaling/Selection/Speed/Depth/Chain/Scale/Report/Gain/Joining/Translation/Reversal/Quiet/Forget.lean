module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Program

/-! Erasing the visited set recovers the full original measured physical kernel on the nose for every test and at every coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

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
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000

theorem program_forget (X : Finset Site) (a : Wide) (j : ℕ) (w : State I Z G u r X)
    (f : Table.Map (Label.State I Z G u r X)) :
    N.eval _ ((record (program A h hs hb hw R E hC hτ X)).run a j w)
        (N.pre forget measurable_forget f) =
      N.eval _ ((body A h hs hb hw R E hC hτ X).record.run a j (forget w)) f := by
  rw [← full_forget A h hs hb hw R E hC hτ X a j w f]
  simp only [record,run,map_add,_root_.add_apply]
  refine congrArg₂ (· + ·) ?_ rfl
  let g := N.pre (Prod.mk w.1) (measurable_const.prodMk measurable_id) f
  let y := N.pre (Prod.mk w.1) (measurable_const.prodMk measurable_id)
    (N.pre forget measurable_forget f)
  have he : N.pre (Bare.track w.2.1) (Bare.measurable_track w.2.1) y =
      N.pre Prod.snd measurable_snd g := by
    refine Table.ext fun p => ?_
    simp only [y,g,N.pre_apply,forget,Bare.track]
  simp only [lift,Bare.visit,N.eval_reindex]
  dsimp only [y] at he
  rw [he]
  exact settled_forget A h hs hb hw (R.measurable w.1.seen none) X a j w.2.2 g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
