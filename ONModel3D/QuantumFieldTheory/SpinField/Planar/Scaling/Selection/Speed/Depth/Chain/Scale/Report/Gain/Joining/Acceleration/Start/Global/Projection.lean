module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Restricted

/-! Compute each exact support coefficient using only the rows retained on that set, on a common schedule of widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

open Precision.Shuffle (advance splitAt coefficient)
namespace Bound

variable (A : Finset I) (h : Bound η θ h₀ B K)
    (g : Bound η θ A.card B (Global.restricted A K))
    (hs : ∀ a i (w : Surface.State I Z M m), ¬w.1.seen ⊆ A → gate A (K a i w) = 0)
    (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)
local notation "y" => (fun l => gate A (x l))

include hs

theorem gate_history (hn : h₀ ≤ n) (hg : A.card ≤ n) (hk : k ≤ n) (l j : ℕ) :
    gate A (h.history x n l k j) = g.history y n l k j := by
  induction k generalizing j with
  | zero =>
    by_cases hj : j = 0 <;> simp [history,hj]
  | succ k ih =>
    have hk' := Nat.lt_of_succ_le hk
    change gate A (Precision.Shuffle.advance (h.operation n) k (h.history x n l k) j) =
      Precision.Shuffle.advance (g.operation n) k (g.history y n l k) j
    simp only [Precision.Shuffle.advance,splitAt,map_add,map_smul,map_sum]
    rw [gate_relax A h _ g hn hg,ih hk'.le]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    rw [gate_insert A h _ g hs hn hg hk',ih hk'.le]

theorem gate_reverse (hd : Natural η θ K) (n : ℕ) :
    gate A (h.reverse x t n) = g.reverse y t n := by
  let q := n + h₀ + A.card
  have hn : n ≤ q := by unfold q; omega
  have hh : h₀ ≤ q := by unfold q; omega
  have hg : A.card ≤ q := by unfold q; omega
  rw [← h.recovered x t hd hn,← g.recovered y t (hd.restricted A) hn]
  simp only [coefficient,Precision.Shuffle.final,Precision.Shuffle.evaluate,splitAt,
    map_sum,map_smul]
  refine sum_congr rfl fun l _ => congrArg (_ • ·) (sum_congr rfl fun k hk =>
    congrArg (_ • ·) ?_)
  have hk' : k ≤ q := (Nat.le_of_lt_succ (mem_range.mp hk)).trans
    ((Nat.sub_le n l).trans hn)
  have he : h.level q k = g.level q k := by simp only [level,max_eq_left hh,max_eq_left hg]
  change gate A (lower η (h.level q k) _) = lower η (g.level q k) _
  rw [gate_lower,he,gate_history A h g hs x hh hg hk']

theorem projected (hd : Natural η θ K) (n : ℕ) :
    slice A (h.reverse x t n) = slice A (g.reverse y t n) := by
  rw [← h.gate_reverse A g hs x t hd,slice_gate]

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
