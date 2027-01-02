module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Support

/-! Every output of the common physical program is carried by its updated tag. No separation condition on the large and small radii is needed for this direction. -/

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

theorem old_support (δ : ℝ) (X : Finset Site) :
    Retained (legs A h hs hw δ X) := by
  intro a j w Y hy hw' f hf
  simp only [legs,Bare.add,map_add,_root_.add_apply]
  rw [contact_support δ A.stage.contact hs hc hw X a j w Y hy hw' f hf,
    drift_eval,shell_eval,zero_add]
  refine add_eq_zero_iff_eq_neg.mpr ?_
  have h₁ : (∑ m ∈ range w.val.1, if IsPoint w.val m then
      A.stage.drift.z j * f (atPoint δ m w,w) else 0) = 0 := by
    simp only [hf _ w hw',mul_zero,ite_self,sum_const_zero]
  rw [h₁,eq_comm,neg_eq_zero]
  refine sum_eq_zero fun m _ => ?_
  split
  · rename_i hm
    refine (Transfer.Shell.law_coeff A.stage.shell
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small))
      (RealArc.shell_law e s hK hc v h hs) j).vanish hw' hm
        (Transfer.Shell.adjust_le a₀ a) _ ?_
    intro y hq
    exact (Transfer.Shell.test_eq f _ (hq.enlarge le_rfl hy)).trans (hf _ _ hq)
  rfl

theorem seam_support (δ : ℝ) (X : Finset Site) :
    Retained (seamRow A hw δ X) := by
  intro a j w Y hy hw' f hf
  rw [seamRow,seam_eval]
  refine sum_eq_zero fun m hm => ?_
  refine (Seam.law_coeff A.expansion A.positive A.law j).vanish hw'
    (Room.mem_markSet.mp hm) (Transfer.Shell.adjust_le a₀ a) _ ?_
  intro y hq
  exact (Transfer.Shell.test_eq f _ (hq.enlarge le_rfl hy)).trans (hf _ _ hq)

theorem located (δ : ℝ) (hD : MeasurableSet D) (X : Finset Site) :
    (E A h hs hb hw δ hD X).Located := by
  unfold E
  apply Bare.add_located
  · apply Bare.add_located
    · exact (old_support A h hs hw δ X).located
    exact Bare.located_ofRows hw _ _
  exact (seam_support A hw δ X).located

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
