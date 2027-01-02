module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Weight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compare finite sums and products directly in the jet seminorm. The common small parameter is charged once to the whole expression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Finset Filter Network WordJet
open Network.Flow (Frame Wide Tuning Hulled Sphere)
open Meet.Graph (Entries)

open Real (exp log)
open scoped Classical Matrix Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {k : ℕ} {A B H Z : ℝ}

structure Comparison (k : ℕ) (Z A : ℝ) (u x : Direction) : Prop where
  estimate : testNorm k 1 x ≤ A
  error : testNorm k 1 (u-x) ≤ A*Z

variable {u v x y : Direction}

theorem Comparison.nonneg (h : Comparison k Z A u x) : 0 ≤ A :=
  (apply_nonneg ..).trans h.estimate

theorem Comparison.mono (h : Comparison k Z A u x) (hz : 0 ≤ Z) (he : A ≤ B) :
    Comparison k Z B u x :=
  ⟨h.estimate.trans he,h.error.trans (mul_le_mul_of_nonneg_right he hz)⟩

theorem Comparison.sub (h : Comparison k Z A u x) (h' : Comparison k Z B v y) :
    Comparison k Z (A+B) (u-v) (x-y) := by
  refine ⟨(map_sub_le_add ..).trans (add_le_add h.estimate h'.estimate),?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (map_sub_le_add ..).trans (add_le_add h.error h'.error)

theorem Comparison.actual (h : Comparison k Z A u x) (hz : Z ≤ 1) :
    testNorm k 1 u ≤ 2*A := by
  conv_lhs => rw [← sub_add_cancel u x]
  rw [two_mul]
  exact (map_add_le_add ..).trans (add_le_add
    (h.error.trans (mul_le_of_le_one_right h.nonneg hz)) h.estimate)

theorem Comparison.mul (h : Comparison k Z A u x) (h' : Comparison k Z B v y)
    (hz : Z ∈ Set.Icc (0:ℝ) 1) : Comparison k Z (3*A*B) (u*v) (x*y) := by
  have ha := h.nonneg
  have hb := h'.nonneg
  refine ⟨(map_mul_le_mul ..).trans ((mul_le_mul h.estimate h'.estimate (apply_nonneg ..) ha).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha (by norm_num : (1:ℝ) ≤ 3)) hb)),?_⟩
  rw [show u*v-x*y = (u-x)*v + x*(v-y) by ring]
  refine (map_add_le_add ..).trans ((add_le_add
    ((map_mul_le_mul ..).trans (mul_le_mul h.error (h'.actual hz.2) (apply_nonneg ..)
      (mul_nonneg ha hz.1)))
    ((map_mul_le_mul ..).trans (mul_le_mul h.estimate h'.error (apply_nonneg ..) ha))).trans_eq ?_)
  ring

theorem Comparison.scale (h : Comparison k Z A u x) (c : ℝ) :
    Comparison k Z (|c| * A) (PowerSeries.C c*u) (PowerSeries.C c*x) := by
  refine ⟨(TreeJet.scaled ..).trans (mul_le_mul_of_nonneg_left h.estimate (abs_nonneg _)),?_⟩
  rw [← mul_sub,mul_assoc]
  exact (TreeJet.scaled ..).trans (mul_le_mul_of_nonneg_left h.error (abs_nonneg _))

theorem Comparison.sum {ι : Type} [Fintype ι] {f g : ι → Direction} {a : ι → ℝ}
    (h : ∀ i, Comparison k Z (a i) (f i) (g i)) :
    Comparison k Z (∑ i, a i) (∑ i, f i) (∑ i, g i) := by
  refine ⟨(map_sum_le_sum ..).trans (sum_le_sum fun i _ => (h i).estimate),?_⟩
  rw [← sum_sub_distrib,sum_mul]
  exact (map_sum_le_sum ..).trans (sum_le_sum fun i _ => (h i).error)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
