module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Read

/-! Give every starting degree its own derivative recursion on the full chart. The insertion counter is distinct from the initial degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

def history (n l : ℕ) : ℕ → ℕ → N W
  | 0 => fun i => if i = 0 then x l else 0
  | k+1 => advance (D.operation n) k (history n l k)

def physical (n l k i : ℕ) := t^l • D.history x n l k i

theorem physical_follows (n l : ℕ) :
    follows n (D.operation n) (D.physical x t n l) := by
  intro k _ m
  simp only [physical,history,advance,splitAt,smul_add,map_smul,smul_sum]
  exact congrArg (· + _) (smul_comm _ _ _)

theorem history_lower (hd : D.closed) (hm : m ≤ n) (hk : k ≤ m) (l j : ℕ) :
    D.lower (D.level_le hm hk) (D.history x n l k j) = D.history x m l k j := by
  induction k generalizing j with
  | zero =>
    have e (n : ℕ) : D.level n 0 = θ := width_zero ..
    have h := D.lower_same θ (D.history x n l 0 j)
    simp only [history] at h ⊢
    convert h using 2; simp only [e]
  | succ k ih =>
    simp only [history,advance,splitAt,map_add,map_smul,map_sum]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · rw [D.lower_relax hm hk,ih (Nat.le_of_succ_le hk)]
    rw [D.lower_insert hd hm hk,ih (Nat.le_of_succ_le hk)]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
