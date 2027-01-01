module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Closed

/-! Clip the visited positions to the trial itself, including on states outside the support of its initial measure. -/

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

def tracked (w : State I Z F u r X) := sites w ∩ X

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem measurable_tracked : Measurable (tracked (I := I) (Z := Z) (F := F)
    (u := u) (r := r) (X := X)) :=
  (measurable_of_countable (fun S : Finset Site => S ∩ X)).comp measurable_sites

theorem step_card (S : Finset Site) (z : Site × Fiber F u r X) :
    ((Bare.track S z).1 ∩ X).card ≤ (S ∩ X).card + 1 := by
  rw [Bare.track]
  split
  · exact (card_le_card (show insert z.1 S ∩ X ⊆ insert z.1 (S ∩ X) by
      intro y hy
      obtain ⟨hm,hx⟩ := mem_inter.mp hy
      exact mem_insert.mpr ((mem_insert.mp hm).imp id fun h => mem_inter.mpr ⟨h,hx⟩))).trans
      (card_insert_le _ _)
  exact Nat.le_succ _

variable (P : Kernels I Z F u r X η θ B C K)

def domain : Record F (State I Z F u r X) η θ (B+K) X :=
  { record P with
    used := fun w => (tracked w).card
    support := by
      intro a j w f hf
      have hs {L : ℝ} (D : Bare F u r X η θ L) (l : Label I Z) :
          N.eval _ (lift l (D.visit a j w.2)) f = 0 := by
        rw [lift,Bare.visit,N.eval_reindex,N.eval_reindex]
        have he : N.pre (Bare.track w.2.1) (Bare.measurable_track w.2.1)
            (N.pre (Prod.mk l) (measurable_const.prodMk measurable_id) f) = 0 :=
          Table.ext fun z => by rw [N.pre_apply,N.pre_apply]; exact hf _ (step_card _ z)
        rw [he,map_zero]
      simp only [record,run,map_add,_root_.add_apply,map_sum,_root_.sum_apply,hs,
        sum_const_zero,add_zero] }

theorem local_tracked (n : ℕ) :
    ((record P).operation n).Local (grade fun w => (tracked w).card) :=
  (domain P).operation_local n

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
