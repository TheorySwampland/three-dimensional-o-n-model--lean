module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Stay

/-! Integrate the one-step budget on the prefix tree. Every
successor has the same history up to the last strictly earlier stay.
After cancelling the intervening partition function, each new reading
is a single arrival on the extended prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) {q : I → ℝ} (a : I)

private theorem local_add (q : I → ℝ) (j : I) (w : List I)
    {F H : History I → ℝ≥0∞} (hf : Measurable F) (hh : Measurable H) :
    arrival G q a j w (fun t => F t + H t) =
      arrival G q a j w F + arrival G q a j w H := by
  let B (b : Bool) := if b then F else H
  have hm (b : Bool) : Measurable (B b) := by
    cases b
    · exact hh
    · exact hf
  simpa only [Fintype.sum_bool,B,ite_true,Bool.false_eq_true,ite_false] using
    arrival_sum G Finset.univ q a j w hm

def node (q : I → ℝ) (D : List I → I → (I → ℝ) → ℝ≥0∞) (u : List I) : ℝ≥0∞ :=
  ∑ y, arrival G q a y u (fun t => D u y (t 0))

private theorem node_nil (q : I → ℝ) (D : List I → I → (I → ℝ) → ℝ≥0∞) :
    node G a q D [] = D [] a q := by
  rw [node,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [arrival,List.nil_append,List.head?_cons,ite_true,List.tail_cons,run_nil,initial]
    exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (vacuum_pos G q)).ne'
      ENNReal.ofReal_ne_top
  · intro y _ hy
    simp [arrival,hy]

theorem telescope (hq : 0 ≤ q) (D C : List I → I → (I → ℝ) → ℝ≥0∞)
    (hd : ∀ u y, Measurable (D u y)) (hc : ∀ u y, Measurable (C u y))
    (h : ∀ u y r, 0 ≤ r → r ≤ q →
      D u y r + nextStep G y r (C (u ++ [y])) ≤ C u y r) :
    ∑' u, node G a q D u ≤ C [] a q := by
  rw [← node_nil G a q C]
  refine tree _ _ fun u => ?_
  unfold node
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  let F (t : History I) := D u y (t 0)
  let H (j : I) (t : History I) :=
    arrival G (t 0) y j [y] (fun v => C (u ++ [y]) j (v 0))
  have hf : Measurable F := (hd u y).comp (measurable_pi_apply 0)
  have hh (j : I) : Measurable (H j) :=
    (Choose.arrival_measurable G _ _ _ (hc _ _)).comp (measurable_pi_apply 0)
  have hh' : Measurable (fun t => ∑ j, H j t) :=
    Finset.measurable_sum _ fun j _ => hh j
  have he (j : I) :
      arrival G q a j (u ++ [y]) (fun v => C (u ++ [y]) j (v 0)) =
        arrival G q a y u (H j) :=
    Choose.arrival_join G q a j y u [] _
  simp_rw [he]
  rw [← arrival_sum G _ q a y u hh,← local_add G a _ _ _ hf hh']
  exact arrival_mono G hq fun t hr hu _ => h u y (t 0) hr hu

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
