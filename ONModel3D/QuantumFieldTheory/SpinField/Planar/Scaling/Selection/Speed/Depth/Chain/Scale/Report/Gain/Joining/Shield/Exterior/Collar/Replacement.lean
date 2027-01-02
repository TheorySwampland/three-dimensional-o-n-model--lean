module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Advance
import Mathlib.Tactic.Linarith

/-! At any fixed order, local identities tested on the true chart also hold on the unmarked finite evolution once the collar fits. The proof retains the external and internal summands of the derivative. -/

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

variable {D : Program F u r η θ B} {T : Tables F u r}
    (hn : ∀ V, (D V).Natural) (hs : Splits D) (ht : Coherent η T) (hv : Vanishes D T)
    {Z U : Finset Site} {m : ℕ} {μ : Input F u r X}

theorem intermediate (ha : η.val < a.val) (hb : a.val ≤ θ.val) :
    ∃ s : Step η θ, s.a = a := by
  let b : Wide := ⟨(η.val+a.val)/2,by
    constructor <;> linarith only [ha,η.nonneg,a.le_one]⟩
  exact ⟨⟨a,b,by change η.val < (η.val+a.val)/2; linarith,
    by change (η.val+a.val)/2 < a.val; linarith,hb⟩,rfl⟩

include ht in
theorem replace_zero (hd : Disjoint Z Y)
    (h : RoomFor r u u u X Y V) (ha : η.val < a.val)
    (he : Silent T a Z μ m) (ν : Space F u r Y) :
    value h a μ ν (forward D T V) 0 = 0 := by
  have h₀ := he hd h ν 0 (Nat.zero_le m)
  simpa only [value,splitAt,Nat.zero_add,sum_range_one,Nat.sub_zero,
    Forward.zero D ht ha.le] using h₀

include hn hs ht hv in
theorem replacement (hx : X ⊆ Z) (hc : Covers r u m Z U) (hu : U ⊆ V)
    (hd : Disjoint U Y) (h : RoomFor r u u u X Y V)
    (ha : η.val < a.val) (hb : a.val ≤ θ.val)
    (he : Silent T a Z μ m) (ν : Space F u r Y) (j : ℕ) (hj : j ≤ m) :
    value h a μ ν (forward D T V) j = 0 := by
  induction m generalizing X Z U Y μ a j with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj]
    exact replace_zero ht (Disjoint.mono_left hc.sub hd) h ha he ν
  | succ m ih =>
    cases j with
    | zero => exact replace_zero ht (Disjoint.mono_left hc.sub hd) h ha he ν
    | succ j =>
      have hj' := Nat.le_of_succ_le_succ hj
      obtain ⟨L,hz,hl⟩ := hc
      obtain ⟨s,rfl⟩ := intermediate ha hb
      have hlv := hl.sub.trans hu
      have hly := Disjoint.mono_left hl.sub hd
      have h₂ := (hz.margin.shrink hx).outer hlv
      have hy := outside h.snd hly
      have h₀ := hl.margin.inner hu h.snd hd
      have hb' := s.less.le.trans s.upper
      apply mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos j) : (0:ℝ) < (j+1:ℕ)).ne'
      rw [mul_zero,← s.slope_eq D μ ν (forward D T V) h (Forward.generator hn s),
        s.balance hs (hx.trans hz.sub) hy h h₀ h₂ (divide_set _ _) μ ν (forward D T V)
          (Forward.invariant hn ht hs s.lower hb') (Forward.scale hn s)]
      rw [ih (Subset.refl L) hl hu hd h₀ s.lower hb'
          (he.advance hn hs ht hv s hx hz.margin) _ _ hj',zero_add]
      refine split_vanish j _ fun k q hq => ?_
      exact ih hx hz hlv (remote (Subset.refl L) V) h₂.swap s.lower hb'
        (Silent.lower (he.carry s ht) (Nat.le_succ _)) _ _ (hq.trans hj')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
