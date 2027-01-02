module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Initial

/-! Coincidence of the ordinary token transitions over the actual width interval suffices for each coefficient. The price ceilings may differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Source Token Recipe includeCell drop Insertion Channel damp width)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Embeds embed project)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {η θ : Wide} {u₁ u r B₁ B : ℝ}
    {X Y : Finset Site} {k l n : ℕ}
    (hu : u₁ ≤ u)
    {D : Bare G u₁ r X η θ B₁} {Q : Bare G u r X η θ B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source G u₁ r θ V} {T : Source G u r θ V}

set_option maxHeartbeats 900000

open Acceleration.Start (chart width_lower width_upper)

theorem token_series (P : Insertion G u r X η θ B) (R : Insertion G u r X η θ B₁)
    (he : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w, P.run a i w = R.run a i w)
    (T : Source G u r θ V) (n : ℕ) (t : ℝ) (v : V) :
    (P.recipe T).series n (fun _ => (t,v)) =
      (R.recipe T).series n (fun _ => (t,v)) := by
  have hh : Embeds (R.recipe T) (P.recipe T) (ContinuousLinearMap.id ℝ _) := by
    refine ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,?_,fun _ _ _ _ => rfl⟩
    intro n k hk i μ
    have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
    simp only [Insertion.recipe,Insertion.operation,dite_eq_left hl,ContinuousLinearMap.id_apply]
    refine N.ext fun f => ?_
    rw [Channel.push_eval,Channel.push_eval]
    refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
    change N.eval _ (damp G ((θ.val-η.val)/(max n X.card:ℕ)) (chart w).val •
      P.run (width P.room (max n X.card) (k+1)) i w) f =
        N.eval _ (damp G ((θ.val-η.val)/(max n X.card:ℕ)) (chart w).val •
          R.run (width R.room (max n X.card) (k+1)) i w) f
    rw [he _ (width_lower ..) (width_upper ..)]
  exact hh.evaluate n t v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
