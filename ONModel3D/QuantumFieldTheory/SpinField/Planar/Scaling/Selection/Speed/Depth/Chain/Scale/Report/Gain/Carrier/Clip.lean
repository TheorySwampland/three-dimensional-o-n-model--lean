module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clipping the exterior approximation bounds the price of replacing the joint table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Reference
open Meet.Reading (project)
open Meet.Taylor (table)
open Network.Eliminate.Origin.Point.Trim (clip abs_sub_clip_le)
open scoped Classical

theorem clip_le {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : |clip T x| ≤ T := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hT) (min_le_left _ _)⟩

private theorem clip_dist (T x y : ℝ) : |clip T x - clip T y| ≤ |x - y| := by
  unfold clip
  rw [max_comm (-T), max_comm (-T)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] using
    abs_min_sub_min_le_max T x T y

theorem clip_error {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {W V S : Finset Site} (hp : ∀ V x, 0 < entries p V x)
    (h : W ⊆ V) {T : ℝ} (hT : 0 ≤ T) (k : ℕ)
    (F : (↥W → A) → ℝ) (G : (↥(V \ S) → A) → ℝ) :
    (∑ x : ↥V → A, splice p h S x *
      |clip T (F (project h x)) - clip T (G (project sdiff_subset x))| ^ k) ≤
    (table p hp V).mean (fun x => |F (project h x) - G (project sdiff_subset x)| ^ k) +
      (2 * T) ^ k * discrepancy p h S := by
  change _ ≤ (∑ x : ↥V → A, entries p V x * |F (project h x) - G (project sdiff_subset x)| ^ k) +
    (2 * T) ^ k * ∑ x, |entries p V x - splice p h S x|
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  let a := F (project h x)
  let b := G (project sdiff_subset x)
  let P := entries p V x
  let Q := splice p h S x
  let E := |clip T a - clip T b| ^ k
  have hP : 0 ≤ P := (hp V x).le
  have hE : 0 ≤ E := pow_nonneg (abs_nonneg _) _
  have hQ : Q ≤ P + |P - Q| := by linarith only [neg_le_abs (P - Q)]
  have hf : E ≤ |a - b| ^ k := pow_le_pow_left₀ (abs_nonneg _) (clip_dist T a b) k
  have hb : E ≤ (2 * T) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      ((add_le_add (clip_le hT a) (clip_le hT b)).trans_eq (by ring))) k
  change Q * E ≤ P * |a - b| ^ k + (2 * T) ^ k * |P - Q|
  calc
    _ ≤ (P + |P - Q|) * E := mul_le_mul_of_nonneg_right hQ hE
    _ = P * E + E * |P - Q| := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hf hP)
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem unclip {T : ℝ} (hT : 0 < T) (k : ℕ) (x y : ℝ) :
    |x - y| ^ k ≤ 2 ^ k * (|x| ^ (2 * k) / T ^ k + |clip T x - y| ^ k) := by
  have htail := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clip_le hT x) k
  rw [← sq_abs x, div_pow, ← pow_mul] at htail
  calc
    _ ≤ (|x - clip T x| + |clip T x - y|) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le x (clip T x) y) k
    _ ≤ 2 ^ (k - 1) * (|x - clip T x| ^ k + |clip T x - y| ^ k) :=
      add_pow_le (abs_nonneg _) (abs_nonneg _) k
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.sub_le k 1))
      (add_le_add htail le_rfl) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
