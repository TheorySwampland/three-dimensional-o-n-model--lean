module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.FirstExit

/-! Split the physical row into its common-chart part and a priced first exit. This identity holds at every insertion order, for any bounded observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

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

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
    (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)


open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
variable {a : Wide}

variable {hv : X ⊆ V} {U : Finset Site} {B : ℝ}
    {P : Record G (State I Z G u r X) a₀ θ B U}

set_option maxHeartbeats 1100000 in
theorem outer_run (hv : X ⊆ V)
    (hy : Y ⊆ X) (hc' : Collar u r Y X) (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val)
    (j : ℕ) (w : State I Z G u r X) (hy' : Carrier G u r Y w.2.2.val)
    (f : Table.Map (State I Z G u r V)) :
    N.eval _ ((record (full A h hs hb hw R E hC hτ V)).run a j (nest hv w)) (discard X f) =
      N.eval _ (run (outer A h hs hb hw R E hC hτ V X) a j (nest hv w)) f := by
  simp only [record,run,map_add,_root_.add_apply,map_sum,_root_.sum_apply]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_)
  · simp only [lift,Bare.visit,N.eval_reindex]
    exact first_exit A h hs hb hw (R.measurable w.1.seen none) hv hy hc' ha hd j
      ⟨_,hy'⟩ _ _ (inspect_discard hv (S := w.2.1 ∩ X) inter_subset_right w.1 f)
  exact surplus_visit hb (R.measurable w.1.seen (some i)) (E z i).expansion hτ (E z i).law
    hw hC hv ha j w (w.1.add i z) f

theorem discharge
    (hP : Activation.Record.Scope (record (full A h hs hb hw R E hC hτ V)) P
      tracked tracked (nest hv) X)
    (hy : Y ⊆ X) (hc' : Collar u r Y X) (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val)
    (j : ℕ) (w : State I Z G u r X) (hy' : Carrier G u r Y w.2.2.val)
    (f : Table.Map (State I Z G u r V)) :
    N.eval _ ((record (full A h hs hb hw R E hC hτ V)).run a j (nest hv w)) f =
      N.eval _ (P.run a j w) (N.pre (nest hv) (measurable_nest hv) f) +
      N.eval _ ((low (outer_cheap A h hs hb hw R E hC hτ V X)).run a j (nest hv w)) f := by
  rw [scope_split hP ha hd,outer_run A h hs hb hw R E hC hτ hv hy hc' ha hd j w hy']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
