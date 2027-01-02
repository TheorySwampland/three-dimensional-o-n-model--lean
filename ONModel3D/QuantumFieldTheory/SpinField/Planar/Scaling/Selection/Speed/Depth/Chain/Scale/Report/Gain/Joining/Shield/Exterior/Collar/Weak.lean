module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Limit

/-! A weakly vanishing physical residual on fixed supports suffices for differentiating the full paired readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Precision.Shuffle (splitAt)

def Vanishes (D : Program F u r η θ B) (T : Tables F u r) : Prop :=
  ∀ V : Finset Site, ∃ (W : ℕ → Finset Site) (hV : ∀ i, V ⊆ W i),
    ∀ (a : Wide), η.val < a.val → a.val ≤ θ.val →
      ∀ (x : Space F u r V) (j : ℕ),
        Tendsto (fun i => N.eval _ x (Response.restrict hV
          (fun i => Duhamel.residual (plain (D (W i))) (T (W i)) a j) i)) atTop (𝓝 0)

theorem pair_grow (h : RoomFor r u u u X Y V) (hl : V ⊆ L)
    (a : Wide) (x : Space F u r X) (y : Space F u r Y) (f : Table.Map (Fiber F u r L)) :
    pair (grow h hl) a x y f =
      N.eval _ (h.glue a x y) (N.pre (enlarge hl) (measurable_enlarge hl) f) := by
  rw [← pair_glue,pair_apply,pair_apply]
  apply congrArg (N.eval _ (N.product x y))
  refine Table.ext fun ⟨w,z⟩ => ?_
  rw [together,together,N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

variable {D : Program F u r η θ B} {T : Tables F u r}
    (hn : ∀ V, (D V).Natural) (ht : Coherent η T) (hv : Vanishes D T)

include hn ht hv in
theorem slopes (s : Step η θ) (h : RoomFor r u u u X Y V)
    (μ : Input F u r X) (ν : Space F u r Y) (m : ℕ) :
    ∃ (W : ℕ → Finset Site) (hV : ∀ i, V ⊆ W i),
      Tendsto (fun i => s.slope D μ ν (T (W i)) (grow h (hV i)) m) atTop
        (𝓝 (((m+1:ℕ):ℝ) * value h s.a μ ν (T V) (m+1))) := by
  obtain ⟨W,hV,hl⟩ := hv V
  refine ⟨W,hV,?_⟩
  have hk := hl s.a (s.lower.trans s.less) s.upper
  let E := fun i j => Duhamel.residual (plain (D (W i))) (T (W i)) s.a j
  have hs : Tendsto (fun i => splitAt m fun p j =>
      pair (grow h (hV i)) s.a (μ p) ν (E i j)) atTop (𝓝 0) := by
    have hq (p : ℕ) : Tendsto (fun i =>
        pair (grow h (hV i)) s.a (μ p) ν (E i (m-p))) atTop (𝓝 0) := by
      refine (hk (h.glue s.a (μ p) ν) (m-p)).congr' (Eventually.of_forall fun i => ?_)
      exact (pair_grow h (hV i) s.a (μ p) ν (E i (m-p))).symm
    simpa only [splitAt,sum_const_zero] using tendsto_finsetSum (range (m+1)) (fun p _ => hq p)
  let q := ((m+1:ℕ):ℝ) * value h s.a μ ν (T V) (m+1)
  have he := hs.const_add q
  rw [add_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [Step.slope_error hn ht,ht.value_eq (grow h (hV i)) h (s.lower.trans s.less).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
