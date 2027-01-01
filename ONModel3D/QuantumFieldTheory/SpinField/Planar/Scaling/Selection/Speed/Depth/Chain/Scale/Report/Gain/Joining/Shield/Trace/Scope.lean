module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Tracked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Scope

/-! A test confined to a given set of tracked sees exactly the cheaper record on the same ambient magnetic space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}
open Acceleration.Start.Local (Row budget budget_nonneg region site)
open Acceleration.Start.Contact (PointRow length_le)
open Acceleration.Start.Transfer
open scoped NNReal

variable {P Q : Kernels I Z F u r X η θ B C K}
    {L : ℝ} {f : Table.Map (State I Z F u r X)}

open Activation.Record (Inside Scope Equivalent)

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem out (D : Bare F u r X η θ L) (a : Wide) (j : ℕ) (w : Mark F u r X)
    (hf : Inside tracked Y f) (hw : ¬w.1 ∩ X ⊆ Y) (l : Label I Z) :
    N.eval _ (lift l (D.visit a j w)) f = 0 := by
  rw [lift,Bare.visit,N.eval_reindex,N.eval_reindex]
  refine (congrArg (N.eval _ _) (show N.pre (Bare.track w.1) (Bare.measurable_track w.1)
    (N.pre (Prod.mk l) (measurable_const.prodMk measurable_id) f) = 0 from Table.ext fun z => ?_)).trans (map_zero _)
  rw [N.pre_apply,N.pre_apply]
  apply hf
  change ¬(Bare.track w.1 z).1 ∩ X ⊆ Y
  unfold Bare.track
  split
  · exact fun h => hw ((inter_subset_inter (subset_insert ..) Subset.rfl).trans h)
  exact hw

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem inward {D D' : Bare F u r X η θ L} (hh : EqualOn Y D D')
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (j : ℕ) (w : Mark F u r X) (hf : Inside tracked Y f) (l : Label I Z) :
    N.eval _ (lift l (D.visit a j w)) f = N.eval _ (lift l (D'.visit a j w)) f := by
  simp only [lift,Bare.visit,N.eval_reindex]
  apply hh a ha hb j _
  intro z hz hy
  rw [N.pre_apply,N.pre_apply]
  apply hf
  change ¬(Bare.track w.1 z).1 ∩ X ⊆ Y
  rw [Bare.track,ite_eq_left hz]
  exact fun h => hy (h (mem_inter.mpr ⟨mem_insert_self ..,hz⟩))

theorem scope (hp : Cheap Q Y) (h : ∀ S, EqualOn Y (P.ordinary S) (Q.ordinary S))
    (hl : ∀ S i z, EqualOn Y (P.localPart S i z) (Q.localPart S i z)) :
    Scope (record P) (low hp) tracked tracked id Y where
  measurable := measurable_id
  graph _ := rfl
  position _ := rfl
  outside a _ _ i f hf w hw := by
    simp only [record,run,map_add,_root_.add_apply,map_sum,_root_.sum_apply]
    rw [out (P.ordinary _) a i w.2 hf hw]
    rw [zero_add]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => out _ a i w.2 hf hw _
  run a ha hb i f hf w := by
    have he : N.pre id measurable_id f = f := Table.ext fun _ => by rw [N.pre_apply,id_eq]
    rw [he]
    simp only [id_eq,record,low,run,map_add,_root_.add_apply,map_sum,_root_.sum_apply]
    refine congrArg₂ (· + ·) (inward (h _) ha hb i w.2 hf _) ?_
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      inward (hl _ _ _) ha hb i w.2 hf _

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem initial (Y : Finset Site) (x : N (State I Z F u r X)) :
    Equivalent tracked Y id measurable_id x x :=
  fun f _ => congrArg (N.eval _ x) (show f = N.pre id measurable_id f from Table.ext fun _ => by rw [N.pre_apply,id_eq])

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
