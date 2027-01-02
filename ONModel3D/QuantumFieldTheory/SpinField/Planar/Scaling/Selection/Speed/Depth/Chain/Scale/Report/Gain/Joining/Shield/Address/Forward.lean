module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Response


/-! Evaluating the ordinary program on a real graph preserves the individual reports in all five contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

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
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Filter
open scoped Topology
open Transfer.RealArc (column sampled)

variable (δ : ℝ) {a : Wide} (ha : a₀.val ≤ a.val) (z : ℝ)
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X)) (V' : Site → Values)
    (hP : ∀ y, Slot.price G a.val y.2.val * P y =
      Transfer.amount c y.2.val * V' y.1 y.2.val)

include hP in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem observes (i : Site) :
    Transfer.Reads G u r X false a (Transfer.Shell.test P i) c (V' i) := by
  intro y hy
  exact (congrArg (Slot.price G a.val y * ·) (Transfer.Shell.test_eq P _ hy)).trans
    (hP (i,⟨y,hy⟩))

include ha hP

theorem marks (hz : ‖z‖ < (A.ρ:ℝ))
    (hm : Seam.Accepts G u r a₀ c (A.D (t+z)) (Seam.Actual.all e s v (t+z))) :
    RootPair (seamRow A hw δ X) z a c w P
      (∑ m ∈ Room.markSet w.val,
        Seam.Actual.all e s v (t+z) (a,m,w.val) (V' (atMark δ m w))) := by
  have he := (seam_translate A.expansion A.positive A.law hw A.one δ z hz ha w P).mul_left
    (Slot.price G a.val w.val)
  unfold RootPair
  convert (he.congr_fun (g := fun j => z^j * (Slot.price G a.val w.val *
    N.eval _ ((seamRow A hw δ X).run a j w) P)) fun _ => mul_left_comm ..) using 1
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun m h => (hm (p := (a,m,w.val)) w.property (Room.mem_markSet.mp h)
    ha _ _ (observes P V' hP _)).symm

include h hs in
theorem shells (hz : A.stage.Small z) (hr : Stage.Admissible e s v (t+z)) :
    RootPair (shell δ A.stage.shell
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs) hw A.stage.shell_one X) z a c w P
      (∑ m ∈ range w.val.1, if IsPoint w.val m then
        Transfer.Shell.raw G T (Contact.raw F o a₀ x (t+z)) (V' (atPoint δ m w))
          (column e s v (t+z)) (RealArc.matrix e s (t+z)) (sampled (RealArc.shrink s) a₀ x (t+z))
          (sampled (RealArc.shell s) a₀ x (t+z)) (a,m,w.val) else 0) := by
  have hρ := NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small)
  have he := (shell_translate A.stage.shell hρ (RealArc.shell_law e s hK hc v h hs)
    hw A.stage.shell_one δ z hz.2.2.1 ha w P).mul_left (Slot.price G a.val w.val)
  unfold RootPair
  have h₁ := he.congr_fun (g := fun j => z^j * (Slot.price G a.val w.val *
    N.eval _ ((shell δ A.stage.shell hρ (RealArc.shell_law e s hK hc v h hs)
      hw A.stage.shell_one X).run a j w) P)) fun _ => mul_left_comm ..
  convert h₁ using 1
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split
  · exact (Transfer.Shell.recover (p := (a,m,w.val)) h hs hK hc w.property ‹_› ha
      hr.1 (observes P V' hP _) _ _ _ _).symm
  rw [mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
