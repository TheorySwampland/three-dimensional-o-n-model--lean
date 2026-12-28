module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The total weight of the retained paths, summed over every retained
position in the original window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge Chain Sector
open Chain.Signed (seen measurable_seen)
open Scaling.Thermal.Length.Arrival (four)
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (D : Finset α) (P : α → I)
    (y v a b : I)

theorem core_flip (X N : List I) :
    core G q y v a b X N = core G q v y b a X N := by
  rw [core,core,twin,twin,act_comm _ _ (measurable_seen ..)]

theorem core_one_total (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ i ∈ D, core G q y v (P i) b [P i] [a]) ≤
      attach G q y v a b (clock q D P) := by
  have ha := attach_nonneg G y v a b hq (fun r _ ht => clock_nonneg D P ht)
  apply (ENNReal.ofReal_le_ofReal_iff ha).mp
  apply (ENNReal.mul_le_mul_iff_right (Z_pos G q).ne' (Z_top G q)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => core_nonneg ..),Finset.mul_sum,
    ← rejoin_sum G D P y v a b hq hu]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← core_eq G _ _ _ _ hq hu]
  exact le_of_eq (twin_congr G y v (P i) b hq
    (H := act (bare G (P i) a) (Z G)) (fun r hr _ => one_seen G hr _ _))

def doubleCost (q : I → ℝ) (a b : I) :=
  attach G q y v a b (fun r => (clock q D P r)^2) +
    attach G q v y b a (fun r => (clock q D P r)^2)

theorem doubleCost_nonneg (hq : 0 ≤ q) :
    0 ≤ doubleCost G D P y v q a b :=
  add_nonneg (attach_nonneg G _ _ _ _ hq fun _ _ _ => sq_nonneg _)
    (attach_nonneg G _ _ _ _ hq fun _ _ _ => sq_nonneg _)

theorem doubleCost_bound (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ i ∈ D, ∑ j ∈ D, twin G q y v (P i) (P j)
      (act (bare G (P i) a) (act (bare G (P j) b) (Z G)))) ≤
        Z G q * ENNReal.ofReal (doubleCost G D P y v q a b) := by
  rw [doubleCost,ENNReal.ofReal_add (attach_nonneg G _ _ _ _ hq fun _ _ _ => sq_nonneg _)
    (attach_nonneg G _ _ _ _ hq fun _ _ _ => sq_nonneg _),mul_add]
  exact rejoin_sum_two G D P y v a b hq hu

theorem core_two_total (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ i ∈ D, ∑ j ∈ D, core G q y v (P i) (P j) [P i,P j] [a,b]) ≤
      doubleCost G D P y v q a b + doubleCost G D P y v q b a := by
  have ha := doubleCost_nonneg G D P y v a b hq
  have hb := doubleCost_nonneg G D P y v b a hq
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg ha hb)).mp
  apply (ENNReal.mul_le_mul_iff_right (Z_pos G q).ne' (Z_top G q)).mp
  rw [ENNReal.ofReal_add ha hb,mul_add]
  refine le_trans ?_ (add_le_add (doubleCost_bound G D P y v a b hq hu)
    (doubleCost_bound G D P y v b a hq hu))
  rw [ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => core_nonneg ..),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => core_nonneg ..),Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← core_eq G _ _ _ _ hq hu,
    ← twin_add G _ _ _ _ (measurable_act _ (measurable_act _ (measurable_Z G)))]
  exact le_of_eq (twin_congr G _ _ _ _ hq fun _ hr ht => two_seen G hr (ht.trans hu) _ _ _ _)

theorem doubleCost_total :
    (∑ i ∈ D, ∑ j ∈ D, doubleCost G D P y v q (P i) (P j)) =
      coupled G q D P y v (fun r => (clock q D P r)^2) := by
  simp only [doubleCost,coupled,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem core_four_total (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ i ∈ D, ∑ j ∈ D, ∑ x ∈ D, ∑ z ∈ D,
      core G q y v (P x) (P z) [P x,P z] [P i,P j]) ≤
        2 * coupled G q D P y v (fun r => (clock q D P r)^2) := by
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    core_two_total G D P y v (P i) (P j) hq hu) ?_
  rw [two_mul,← doubleCost_total]
  simp only [Finset.sum_add_distrib]
  exact le_of_eq (congrArg (_ + ·) Finset.sum_comm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
