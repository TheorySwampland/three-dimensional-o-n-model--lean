module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Carry

/-! Apply the physical equation only after testing on fixed inputs and passing to increasing domains. The entire generator on the exterior vanishes by the original hypothesis. -/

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

variable {m : ℕ} {Z : Finset Site} {μ : Input F u r X} {T : Tables F u r}
    {D : Program F u r η θ B}
    (hn : ∀ V, (D V).Natural) (hs : Splits D) (ht : Coherent η T) (hv : Vanishes D T)
    (s : Step η θ)

theorem outside (hy : Y ⊆ V) (hd : Disjoint L Y) : Y ⊆ V \ L :=
  fun _ hj => mem_sdiff.mpr ⟨hy hj,fun hk => disjoint_left.mp hd hk hj⟩

theorem remote (hz : Z ⊆ L) (V : Finset Site) : Disjoint Z (V \ L) :=
  disjoint_left.mpr fun _ hj hk => (mem_sdiff.mp hk).2 (hz hj)

include hn hs ht hv in
theorem Silent.advance (hx : X ⊆ Z) (hl : Margin r u Z L)
    (he : Silent T s.a Z μ (m+1)) :
    Silent T s.b L (s.advance D (hx.trans hl.sub) μ) m := by
  intro Y V hd h₁ ν j hj
  let h := left_room h₁ (hx.trans hl.sub)
  refine s.cancel h₁ _ _ j (ht.invariant s.lower.le) (fun y => ?_) ν
  obtain ⟨W,hV,hle⟩ := slopes hn ht hv s h μ y j
  rw [he (Disjoint.mono_left hl.sub hd) h y _ (Nat.succ_le_succ hj),mul_zero] at hle
  refine tendsto_nhds_unique tendsto_const_nhds (hle.congr' (Eventually.of_forall fun i => ?_))
  have h₁' := grow h₁ (hV i)
  have h₂ := (hl.shrink hx).outer h₁'.fst
  have hy := outside h₁'.snd hd
  rw [s.balance hs (hx.trans hl.sub) hy _ h₁' h₂ (divide_set _ _) μ y (T (W i))
    (ht.invariant s.lower.le) (ht.scale (s.lower.trans s.less).le s.lower.le)]
  rw [ht.value_eq h₁' h₁ s.lower.le]
  rw [add_eq_left]
  refine split_vanish _ _ fun k q hq => ?_
  exact he.carry s ht (remote hl.sub _) h₂.swap _ q (hq.trans (hj.trans (Nat.le_succ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
