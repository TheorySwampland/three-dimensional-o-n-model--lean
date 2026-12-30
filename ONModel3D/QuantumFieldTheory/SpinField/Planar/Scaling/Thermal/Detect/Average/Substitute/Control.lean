module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
import Mathlib.Tactic.Linarith

/-! The actual row estimates meet all three untruncated tests, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open Filter Finset
open Plan.Scale (sigma margin)
open Plan.Row (B Estimates)
open Magnetic (Tag)
open Magnetic.Signs (price interaction)
open Magnetic.Signs.Tail (rate Small)
open Magnetic.Joint
variable {ν : Channel.State} {X N α h H u : ℝ} {q r : ℕ} {A : Finset Magnetic.Tag}
    {D : Finset White.Tag} {j : Magnetic.Tag} {m : Magnetic.Tag → ℝ} {c : Copies X D 1}

open StatisticalMechanics


namespace Order
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Order

variable (t : Order α h H N r q) (z : Plan.Row.Estimates ν A j D (Copy.b c) m N α h H)
include t

include z

theorem small (hν : Row β ν) (hj : j ∉ A)
    (hm : ∀ i ∈ insert j A, 0 ≤ m i) : Magnetic.Signs.Tail.Small (insert j A) m (Plan.Row.B ν) q := by
  apply t.bound.small
  · intro i hi
    exact ⟨hm i hi, le_of_sq_le_sq ((t.mean z i hi).trans (by norm_num)) (by norm_num)⟩
  · exact fun i _ k _ => Plan.Row.nonneg hν i k
  · exact fun i hi => (z.diagonal i hi).trans (t.envelope (min_le_left ..))
  · refine (off_bound z hj).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (three H r)
      (Real.rpow_nonneg t.pos.le _)).trans (t.compare (min_le_right ..))

end Order

end

section

variable {β : ℝ}

open Filter Finset
open Plan.Scale (sigma margin)
open Plan.Row (B Estimates)
open Magnetic (Tag)
open Magnetic.Signs (price interaction)
open Magnetic.Signs.Tail (rate Small)
open Magnetic.Joint
variable {ν : Channel.State} {X N α h H u : ℝ} {q r : ℕ} {A : Finset Magnetic.Tag}
    {D : Finset White.Tag} {j : Magnetic.Tag} {m : Magnetic.Tag → ℝ} {c : Copies X D 1}

open StatisticalMechanics


namespace Order
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Order

variable (t : Order α h H N r q) (z : Plan.Row.Estimates ν A j D (Copy.b c) m N α h H)
include t z

/-- The three untruncated moment tests follow from the same row bound.
The trial column contains both magnetic and Gaussian terms. -/
theorem control (hν : Row β ν) (hj : j ∉ A)
    (hm : ∀ i ∈ insert j A, 0 ≤ m i) (ha : ((insert j A).card:ℝ) ≤ N^4) :
    Control A c j m (Plan.Row.B ν) r q (rowConstant H r * N^(-(Plan.Scale.margin α / 512))) := by
  let u := 2 * Magnetic.Signs.price r
  let y := H * N^(-(Plan.Scale.margin α / 512))
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (Magnetic.Signs.price_pos r).le
  have hy : 0 ≤ y := (sum_nonneg fun i _ => sq_nonneg (m i)).trans z.means
  have h₁ := t.compare (min_le_right (Plan.Scale.sigma α h / 2) (Plan.Scale.margin α / 512))
  have h₂ := h₁.trans t.tiny
  have hc : ∀ a : ℝ, 0 ≤ a → a ≤ 100 * (1 + u)^2 →
      a * y ≤ rowConstant H r * N^(-(Plan.Scale.margin α / 512)) := by
    intro a ha' hb
    unfold y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coefficient_bound H r ha' hb)
      (Real.rpow_nonneg t.pos.le _)
  refine ⟨(Order.small t) z hν hj hm,t.bound.even,t.bound.degree,
    t.bound.tail _ (by simpa using ha),mul_nonneg (zero_le_one.trans (rowConstant_one H r))
      (Real.rpow_nonneg t.pos.le _),h₂.trans (by norm_num),?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (bulk_bound z hu) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact hc _ (mul_nonneg (by norm_num) (multiplier_nonneg hu))
      (by unfold multiplier; nlinarith only [hu,sq_nonneg u])
  · have ha' := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu
    exact (bulk_bound z ha').trans ((hc _ (multiplier_nonneg ha')
      (by unfold multiplier; nlinarith only [hu,sq_nonneg u])).trans (h₂.trans (by norm_num)))
  have hv : 4 * m j ^ 2 * Copy.bulk A c u m (Plan.Row.B ν) ≤ 4 * (multiplier u * y) := by
    apply (mul_le_mul_of_nonneg_left (bulk_bound z hu)
      (by positivity : 0 ≤ 4 * m j ^ 2)).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [t.mean z j (mem_insert_self ..)])
      (mul_nonneg (multiplier_nonneg hu) hy)
  have hw : 8 * u * Copy.column A c j (Plan.Row.B ν) ≤ 8 * u * (2 * y) :=
    mul_le_mul_of_nonneg_left (column_bound z) (by positivity)
  apply (add_le_add hv hw).trans
  rw [← mul_assoc,← mul_assoc (8 * u),← add_mul]
  exact hc _ (add_nonneg (mul_nonneg (by norm_num) (multiplier_nonneg hu)) (by positivity))
    (by unfold multiplier; nlinarith only [hu,sq_nonneg u])

end Order

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
