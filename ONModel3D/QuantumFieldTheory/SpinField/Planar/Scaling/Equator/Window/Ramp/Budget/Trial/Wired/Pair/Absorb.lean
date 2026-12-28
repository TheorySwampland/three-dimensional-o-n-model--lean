module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Charging the two terminal arms to a four-point function

Both rows are measured on the same depleted graph. A small product
is charged to the ordinary bridge. Otherwise the two-copy inequality
pays for the whole product from the averaged four-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Thermal.Length.Arrival (average average_nonneg window product product_eq product_sq)
open Current.Twist.Row.Jump (mean)
open NonGaussian.Bridge (response_nonneg)

variable {K D δ : ℝ}

def priceOf (K D δ : ℝ) : ℝ := K^2 * (1 + D/δ)

theorem priceOf_nonneg (hD : 0 < D) (hδ : 0 < δ) :
    0 ≤ priceOf K D δ := by unfold priceOf; positivity

private theorem young {p g w H b : ℝ}
    (hδ : 0 < δ) (hD : 0 < D) (hb : 0 < b) (hg : 0 ≤ g) (hH : 0 ≤ H)
    (hw : w ≤ D * b) (hp : p^2 ≤ H * (p + g * w)) :
    p ≤ (1 + D/δ) * H + δ*b*g := by
  rcases le_or_gt p (δ*b*g) with h|h
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  have hu : g * w ≤ D/δ * p := by
    refine (mul_le_mul_of_nonneg_left hw hg).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith only [mul_le_mul_of_nonneg_left h.le hD.le]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_lt (by positivity) h)
  rw [← sq]
  refine (hp.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) hH)).trans_eq ?_
  ring

theorem absorb {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (q : V → ℝ) (T : Finset ι) (f : ι → V)
    (u v : V) {l m n : ℝ} (hl : 0 < l) (hK : 0 < K) (hD : 0 < D) (hδ : 0 < δ)
    (hw : window g q T f ≤ D * l^2) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hu : m ≤ K / l * mean g q f T u)
    (hv : n ≤ K / l * mean g q f T v) :
    m * n ≤ priceOf K D δ / l^2 * average g T f u v q +
      (K^2*δ) * response g q u v := by
  have hh := young hδ hD (pow_pos hl _) (response_nonneg g q u v)
    (average_nonneg g T f u v q) hw (product_sq g q u v T f)
  have ht : m * n ≤ (K/l)^2 * product g q u v T f := by
    rw [product_eq,sq,mul_mul_mul_comm (K/l) (K/l)]
    exact mul_le_mul hu hv hn (hm.trans hu)
  refine (ht.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))).trans_eq ?_
  unfold priceOf
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
