module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Local

/-! A source with at most one new active site at each step contributes nothing below its support size. -/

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

open Letter.Period.Magnetic.Initial (Tested)
namespace Bound
variable (h : Bound η θ h₀ B K)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N (Surface.State I Z M m)) (t : ℝ)

open Activation (grade)
variable (used : Surface.State I Z M m → ℕ)

theorem terminal_mem {v : N W} (hv : v ∈ Activation.grade used l) (n k : ℕ) :
    h.terminal n k v ∈ Activation.grade used l := by
  intro f hf
  change N.eval _ (lower η (h.level n k) v) f = 0
  rw [lower,N.eval_push]
  exact hv _ fun w hw => by rw [N.pull_apply,id_eq,hf w hw,mul_zero]

theorem history_mem (ho : (h.operation n).Local (Activation.grade used))
    (hx : x l ∈ Activation.grade used l) (k j : ℕ) :
    h.history x n l k j ∈ Activation.grade used (l+k) := by
  induction k generalizing j with
  | zero =>
    simp only [history,Nat.add_zero]
    split
    · exact hx
    exact (Activation.grade used _).zero_mem
  | succ k ih =>
    change Precision.Shuffle.advance (h.operation n) k (h.history x n l k) j ∈ _
    rw [Precision.Shuffle.advance,Precision.Shuffle.splitAt,← Nat.add_assoc]
    exact (Activation.grade used _).add_mem ((Activation.grade used _).smul_mem _ (ho.relax _ _ _ (ih _)))
      ((Activation.grade used _).sum_mem fun i _ => ho.insert _ _ _ _ (ih _))

theorem reverse_mem (ho : (h.operation n).Local (Activation.grade used))
    (hx : ∀ l, x l ∈ Activation.grade used l) :
    h.reverse x t n ∈ Activation.grade used n := by
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,Precision.Shuffle.evaluate,
    splitAt]
  refine (Activation.grade used _).sum_mem fun l hl => (Activation.grade used _).smul_mem _
    ((Activation.grade used _).sum_mem fun k hk => (Activation.grade used _).smul_mem _ ?_)
  have hl' := mem_range.mp hl
  have hk' := mem_range.mp hk
  have hh := h.history_mem x used ho (hx l) k (n-l-k)
  refine h.terminal_mem used ?_ _ _
  intro f hf
  exact hh f fun w hw => hf w (hw.trans (by omega))

theorem reverse_zero (n : ℕ) :
    h.reverse x 0 n = lower η θ (x n) := by
  unfold reverse Precision.Shuffle.coefficient splitAt
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · simp only [Nat.sub_self,Precision.Shuffle.final,pow_zero,one_smul,
      splitAt,Nat.zero_add,range_one,sum_singleton,Precision.Shuffle.evaluate,sign,
      Nat.factorial_zero,Nat.cast_one,div_one,history_zero]
    change lower η (Start.width h.room (max n h₀) 0) (x n) = _
    rw [width_zero]
  intro l hl hne
  change Precision.Shuffle.final 0 (h.terminal n) (h.history x n l) (n-l) = 0
  rw [Precision.Shuffle.final,zero_pow (by have := mem_range.mp hl; omega : n-l ≠ 0),zero_smul]

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
