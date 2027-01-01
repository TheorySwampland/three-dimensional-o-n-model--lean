module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Weighted

/-! The occupancy counter may differ from the number of auxiliary letters already sampled. Monitor both by the same insertion recursion. -/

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

variable {T : Reading W} (sites : W → Finset Site)

variable {count : W → ℕ} {b₀ : ℕ}

theorem lower_grade (h : a.val ≤ b.val) {μ : N W} (hx : μ ∈ grade count n) :
    D.lower h μ ∈ grade count n := by
  intro f hf
  rw [lower,N.eval_push]
  exact hx _ fun w hw => by rw [N.pull_apply,id_eq,hf w hw,mul_zero]

theorem history_grade (ho : (D.operation n).Local (grade count))
    (hx : x l ∈ grade count (b₀+l)) (k j : ℕ) :
    D.history x n l k j ∈ grade count (b₀+l+k) := by
  induction k generalizing j with
  | zero =>
    simp only [history,Nat.add_zero]
    split
    · exact hx
    exact (grade count _).zero_mem
  | succ k ih =>
    rw [history,advance,splitAt,← Nat.add_assoc]
    exact (grade count _).add_mem ((grade count _).smul_mem _ (ho.relax _ _ _ (ih _)))
      ((grade count _).sum_mem fun i _ => ho.insert _ _ _ _ (ih _))

theorem reverse_grade (ho : (D.operation n).Local (grade count))
    (hx : ∀ l, x l ∈ grade count (b₀+l)) :
    D.reverse x n ∈ grade count (b₀+n) := by
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,Precision.Shuffle.evaluate,
    splitAt,one_pow,one_smul]
  refine (grade count _).sum_mem fun l hl => (grade count _).sum_mem fun k hk =>
    (grade count _).smul_mem _ ?_
  have hl' := mem_range.mp hl
  have hk' := mem_range.mp hk
  have h := D.history_grade x ho (hx l) k (n-l-k)
  refine D.lower_grade _ ?_
  intro f hf
  exact h f fun w hw => hf w (hw.trans (by omega))

theorem activated_grade (hs : Measurable sites) (hx : ∀ l, x l ∈ grade D.used (b₀+l))
    (Y : Finset Site) (n : ℕ) :
    D.activation x sites hs Y n ∈ grade D.used (b₀+n) :=
  part_mem sites hs (D.reverse_grade x (D.operation_local n) hx) Y

theorem activated_order (hs : Measurable sites)
    (ho : (D.operation n).Local (grade (fun w => (sites w).card)))
    (hx : ∀ l, x l ∈ grade (fun w => (sites w).card) l)
    {Y : Finset Site} (hn : n < Y.card) :
    D.activation x sites hs Y n = 0 := by
  refine part_zero sites hs ?_ hn
  simpa only [Nat.zero_add] using D.reverse_grade x (b₀ := 0) ho
    (fun l => by simpa only [Nat.zero_add] using hx l)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
