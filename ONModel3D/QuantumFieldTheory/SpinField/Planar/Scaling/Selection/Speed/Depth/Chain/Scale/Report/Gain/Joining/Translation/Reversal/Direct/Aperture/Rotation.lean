module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Dual

/-! Recover order independence on the true narrow program from the order independence of the broad unmarked trajectory. -/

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

open Acceleration.Start (chart tag entry measurable_chart measurable_tag)
open Acceleration.Support (Carrier measurable_carrier unit)
open Precision.Seed (valid reduce restrict)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {a : Wide}

open Turn.Seed (Match Dual Rotates)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item item_one)
open Network.Flow.Mark.Orbit (polarity)

variable {hu}

theorem Corresponds.tokens (h : Corresponds hu D Q) (hd : D.Located)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (i : ℕ) (x : Token G u₁ r X) :
    Q.unmarked.run a i (grow hu x) =
      N.reindex (grow hu) (measurable_grow hu) (D.unmarked.run a i x) := by
  change reduce G u r X (Q.visit a i (mark hu (Precision.Seed.mark x))) = _
  rw [h.visit ha hb i,D.agrees hd a i]
  refine N.ext fun f => ?_
  simp only [reduce,enter,embed,N.eval_reindex]
  refine congrArg (N.eval _ _) (Table.ext fun w => ?_)
  simp only [N.pre_apply]
  have hw : (mark hu (Precision.Seed.mark w)).2 ∈ valid (mark hu (Precision.Seed.mark w)).1 :=
    (grow hu w).property
  rw [Precision.Seed.restrict,dite_eq_left hw]
  rfl

theorem Corresponds.rotates (h : Corresponds hu D Q) (hd : D.Located)
    (hr : Rotates 1 Q.unmarked Q.unmarked) : Rotates 1 D.unmarked D.unmarked := by
  intro a ha hb i x y hxy f g hfg
  have he := hr a ha hb i (grow hu x) (grow hu y) hxy (extended hu f) (extended hu g)
    (dual hu hfg)
  have h₁ (f : Table.Map (Token G u₁ r X)) :
      N.pre (grow hu) (measurable_grow hu) (extended hu f) = f :=
    Table.ext fun w => (N.pre_apply ..).trans (extended_grow hu f w)
  rw [h.tokens hd ha hb,h.tokens hd ha hb,← map_smul,← map_smul,
    N.eval_reindex,N.eval_reindex,h₁,h₁] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
