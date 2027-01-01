module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Outer

/-! At any Taylor index, a pre-existing leg cannot create the first exit of a graph whose protected cells all lie in the retained input. -/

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

set_option maxHeartbeats 1000000 in
theorem first_exit (hD : MeasurableSet D)
    (hv : X ⊆ V) (hy : Y ⊆ X) (hc' : Collar u r Y X)
    (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val) (j : ℕ) (w : Fiber G u r Y)
    (f g : Table.Map (Site × Fiber G u r V))
    (he : ∀ z, z.1 ∈ V → f z = if z.1 ∈ X then 0 else g z) :
    N.eval _ ((A.bare h hs hb hw hD V).run a j (enlarge (hy.trans hv) w)) f =
      N.eval _ ((outerBare A h hs hb hw V X hD).run a j (enlarge (hy.trans hv) w)) g := by
  have hp := (of_fit hs.fit).pos
  have hz : ∀ z, z.1 ∈ X → f z = 0 := by
    intro z hx
    rw [he z (hv hx),ite_eq_left hx]
  have h₁ := (across_contact A.stage.contact hs hc hb.spacing (hc'.trans hv) hc' hw).discard
    (hv := hv) (hy := hy) ha hd j w f hz
  have h₂ := (across_drift hp hb.spacing (hc'.trans hv) hc' A.stage.drift hw
    A.stage.drift_one).discard (hv := hv) (hy := hy) ha hd j w f hz
  have h₃ := (across_shell hp hb.spacing (hc'.trans hv) hc' A.stage.shell
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
    (RealArc.shell_law e s hK hc v h hs) hw A.stage.shell_one).discard
      (hv := hv) (hy := hy) ha hd j w f hz
  have h₄ := (across_seam hp hb.spacing (hc'.trans hv) hc' A.expansion A.positive A.law
    hw A.one).discard (hv := hv) (hy := hy) ha hd j w f hz
  simp only [Seam.Full.bare,Stage.bare,Bare.add,map_add,_root_.add_apply,h₁,h₂,h₃,h₄,
    zero_add,add_zero]
  exact surplus hb hD A.stage.bulk
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
    (RealArc.bulk_law e s hc v h hs hb) hw A.stage.bulk_one hv ha j _ f g he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
