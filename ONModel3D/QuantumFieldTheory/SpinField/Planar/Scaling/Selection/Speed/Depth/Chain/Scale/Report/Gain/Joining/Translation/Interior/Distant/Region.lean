module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Decision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Settled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Credit

/-! A cell not containing a pin assigns its entire volume to the ordinary term. Its contact, drift and seam parts need no modification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant

open Finset Filter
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

variable {Z : Type}
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000

open Acceleration.Start.Local (site region region_measurable)
variable {M₀ : Finset Site} {a : Wide} (hx : Disjoint X M₀)

include hx

theorem complete (S : Finset ↥M₀) (ha : a₀.val ≤ a.val) (j : ℕ) (w : Fiber G u r X) :
    (settled A h hs hb hw ((Cell.choose r M₀).measurable S none) X).run a j w =
      (settled A h hs hb hw MeasurableSet.univ X).run a j w := by
  have he : (volumeRow A h hs hb hw ((Cell.choose r M₀).measurable S none) X).run a j w =
      (volumeRow A h hs hb hw MeasurableSet.univ X).run a j w := by
    refine N.ext fun f => ?_
    rw [volumeRow,volumeRow,Bulk.kernel_eval _ _ _ _ _ _ _ ha,Bulk.kernel_eval _ _ _ _ _ _ _ ha]
    refine setIntegral_congr_fun (region_measurable r X) fun y hy => ?_
    have hv : site r y ∉ M₀ := disjoint_left.mp hx hy
    simp [Bulk.weight,Set.indicator,Cell.choose_none S w.val hv]
  simp only [settled,Bare.add,he]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem silent {C : ℝ} {τ : ℝ≥0} (E : ↥M₀ → Band.Input G T u r b a₀ θ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ) (S : Finset ↥M₀) (i : ↥M₀)
    (ha : a₀.val ≤ a.val) (j : ℕ) (w : Fiber G u r X) :
    (Band.issue (Cell.choose r M₀) E hb hτ hw hC S i).run a j w = 0 := by
  refine N.ext fun f => ?_
  rw [Band.issue,Band.kernel_eval _ _ _ _ _ _ _ ha,map_zero,_root_.zero_apply]
  refine (setIntegral_congr_fun (region_measurable r X) (g := fun _ => (0:ℝ)) ?_).trans
    (by simp)
  intro y hy
  have hv : site r y ∉ M₀ := disjoint_left.mp hx hy
  simp [Bulk.weight,Set.indicator,Cell.choose_none S w.val hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant
end
