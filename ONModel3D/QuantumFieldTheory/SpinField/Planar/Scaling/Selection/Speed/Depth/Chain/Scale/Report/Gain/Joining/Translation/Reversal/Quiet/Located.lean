module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Ignore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Label

/-! Ignoring the address of an old leg leaves a valid token on its original visited set, even for a formal empty carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark valid)
open scoped Classical
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}
open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (Setup result)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)
variable {hv : X ⊆ V} {hw : X ⊆ W}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}
    {T : Tuning κ} {c t : ℝ} {l : ℕ}
open Activation.Record (Inside)
open Calibration.Parent.Seed
variable {P : Bare F u r V η θ B} {Q : Bare F u r W η θ B}

theorem Retains.located (hr : ∀ {U : Finset Site} (h : U ⊆ V), Retains h h P P) :
    P.quiet.Located := by
  intro a i w f hf
  have hs : tag w ⊆ V := w.property.1
  let x : Fiber F u r (tag w) := ⟨(chart w).val,w.property.2⟩
  rw [Bare.quiet,Shell.evaluate]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun z hz => ?_)
  refine (hr hs a i x (Shell.atSite z f) 0 ?_).trans (map_zero _)
  intro j k y
  rw [Shell.atSite_apply]
  change f (z,enlarge hs y) = 0
  apply hf
  rw [Bare.track,ite_eq_right (Shell.outside hz)]
  exact ⟨hs,y.property⟩

theorem Retains.visit (h : Retains hv hw P Q)
    (a : Wide) (j : ℕ) (w : State I Z F u r X) (l : Label I Z)
    (f : Table.Map (State I Z F u r V)) :
    N.eval _ (lift l (P.quiet.visit a j (nest hv w).2)) f =
      N.eval _ (lift l (Q.quiet.visit a j (nest hw w).2))
        (restrictTest W (N.pre (nest hv) (measurable_nest hv) f)) := by
  simp only [lift,Bare.quiet_visit,N.eval_reindex]
  refine h a j w.2.2 _ _ ?_
  intro x y z
  have hs : sites (l,w.2.1 ∩ X,z) ⊆ X := inter_subset_right
  have hm (U : Finset Site) (hu : X ⊆ U) (k : Site) :
      (l,Bare.keep (nest hu w).2.1 (k,enlarge hu z)) =
      nest hu (l,w.2.1 ∩ X,z) := by
    simp only [Bare.keep,nest,inter_assoc,inter_self]
  rw [N.pre_apply,N.pre_apply,N.pre_apply,N.pre_apply,hm _ hv,hm _ hw,restrict_apply,
    retain_nest,trim_nest hw hs,one_mul,N.pre_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
