module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Interior

/-! Read the exact unmarked finite evolution from the common zero-order table. Its equation holds at each strictly interior price and keeps the full order of the input. -/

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

def forward (D : Program F u r η θ B) (T : Tables F u r) : Tables F u r :=
  fun V => (plain (D V)).finite (T V η 0)

namespace Forward

variable {D : Program F u r η θ B} {T : Tables F u r} (hn : ∀ V, (D V).Natural)

theorem zero (D : Program F u r η θ B) (ht : Coherent η T)
    (ha : η.val ≤ a.val) : forward D T V a 0 = T V a 0 := by
  apply Table.ext
  intro w
  apply mul_left_cancel₀ (price_pos F a.val w.val).ne'
  rw [forward,finite,evolution,jet]
  exact ((plain (D V)).seed_price (T V η 0) a ha w).trans (ht le_rfl ha 0 w w rfl)

include hn

theorem scale (s : Step η θ) (j : ℕ) (w : Fiber F u r V) :
    forward D T V s.a j w = damp F (s.a.val-s.b.val) w.val * forward D T V s.b j w :=
  ((plain (D V)).jet_matches _ (closed_natural (plain_closed _ (hn V)))
    ((plain (D V)).seed_matches (T V η 0)) j s.b s.a s.lower s.less.le s.upper w).symm

theorem equation (ha : η.val < a.val) (hb : a.val ≤ θ.val) (j : ℕ)
    (w : Fiber F u r V) :
    (∑ i ∈ range (j+1), N.eval _ ((plain (D V)).run a i w) (forward D T V a (j-i))) =
      ((j+1:ℕ):ℝ) * forward D T V a (j+1) w := by
  let R := plain (D V)
  have hr := closed_natural (plain_closed _ (hn V))
  let f := R.seed (T V η 0)
  change _ = _ * R.jet f (j+1) a w
  rw [R.jet_succ,mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Nat.succ_pos j)).ne']
  refine sum_congr rfl fun i _ => ?_
  exact (R.insertRow_eq hr (R.jet_matches f hr (R.seed_matches _) (j-i)) a ha hb i w).symm

theorem generator (s : Step η θ) (j : ℕ) :
    s.generator D (forward D T V) j = ((j+1:ℕ):ℝ) • forward D T V s.a (j+1) := by
  refine Table.ext fun w => ?_
  rw [s.generator_apply,equation hn s.lower (s.less.le.trans s.upper)]
  change _ = ((j+1:ℕ):ℝ) * forward D T V s.a (j+1) w
  rw [scale hn s,mul_left_comm]

theorem invariant (ht : Coherent η T) (hs : Splits D)
    (ha : η.val < a.val) (hb : a.val ≤ θ.val) (j : ℕ) :
    Stack.Symmetric a (forward D T V a j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [zero D ht ha.le]; exact ht.invariant ha.le _
    | succ j =>
      intro w z he
      apply mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos j) : (0:ℝ) < (j+1:ℕ)).ne'
      rw [mul_left_comm,mul_left_comm _ (Slot.price ..),← equation hn ha hb,← equation hn ha hb,
        mul_sum,mul_sum]
      exact sum_congr rfl fun i _ => hs.invariant V ha.le i (ih (j-i) (by omega)) w z he

end Forward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
