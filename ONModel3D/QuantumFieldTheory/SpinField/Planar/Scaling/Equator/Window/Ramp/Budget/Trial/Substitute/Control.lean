module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Control
import Mathlib.Tactic.Linarith

/-! The actual row estimates meet all three untruncated tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open Filter Finset
open Plan.Scale (sigma margin)
open Plan.Row (B Estimates)
open Magnetic (Tag)
open Magnetic.Signs (price interaction)
open Magnetic.Signs.Tail (rate Small)
open Magnetic.Joint
variable {ν : Channel.State} {X N α h H u : ℝ} {q r : ℕ} {A : Finset Tag}
    {D : Finset White.Tag} {j : Tag} {m : Tag → ℝ} {c : Copies X D 1}

open StatisticalMechanics
open NonGaussian (betaChi)

namespace Order

variable (t : Order α h H N r q) (z : Estimates ν A j D (Copy.b c) m N α h H)
include t z

/-- The three untruncated moment tests follow from the same row bound.
The trial column contains both magnetic and Gaussian terms. -/
theorem control (hν : IsFreeBoundaryState betaChi ν) (hj : j ∉ A)
    (hm : ∀ i ∈ insert j A, 0 ≤ m i) (ha : ((insert j A).card:ℝ) ≤ N^4) :
    Control A c j m (B ν) r q (rowConstant H r * N^(-(margin α / 512))) := by
  let u := 2 * price r
  let y := H * N^(-(margin α / 512))
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (Magnetic.Signs.price_pos r).le
  have hy : 0 ≤ y := (sum_nonneg fun i _ => sq_nonneg (m i)).trans z.means
  have h₁ := t.compare (min_le_right (sigma α h / 2) (margin α / 512))
  have h₂ := h₁.trans t.tiny
  have hc : ∀ a : ℝ, 0 ≤ a → a ≤ 100 * (1 + u)^2 →
      a * y ≤ rowConstant H r * N^(-(margin α / 512)) := by
    intro a ha' hb
    unfold y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coefficient_bound H r ha' hb)
      (Real.rpow_nonneg t.pos.le _)
  refine ⟨t.small z hν hj hm,t.bound.even,t.bound.degree,
    t.bound.tail _ (by simpa using ha),mul_nonneg (zero_le_one.trans (rowConstant_one H r))
      (Real.rpow_nonneg t.pos.le _),h₂.trans (by norm_num),?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (bulk_bound z hu) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_assoc]
    exact hc _ (mul_nonneg (by norm_num) (multiplier_nonneg hu))
      (by unfold multiplier; nlinarith only [hu,sq_nonneg u])
  · have ha' := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu
    exact (bulk_bound z ha').trans ((hc _ (multiplier_nonneg ha')
      (by unfold multiplier; nlinarith only [hu,sq_nonneg u])).trans (h₂.trans (by norm_num)))
  have hv : 4 * m j ^ 2 * Copy.bulk A c u m (B ν) ≤ 4 * (multiplier u * y) := by
    apply (mul_le_mul_of_nonneg_left (bulk_bound z hu)
      (by positivity : 0 ≤ 4 * m j ^ 2)).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [t.mean z j (mem_insert_self ..)])
      (mul_nonneg (multiplier_nonneg hu) hy)
  have hw : 8 * u * Copy.column A c j (B ν) ≤ 8 * u * (2 * y) :=
    mul_le_mul_of_nonneg_left (column_bound z) (by positivity)
  apply (add_le_add hv hw).trans
  rw [← mul_assoc,← mul_assoc (8 * u),← add_mul]
  exact hc _ (add_nonneg (mul_nonneg (by norm_num) (multiplier_nonneg hu)) (by positivity))
    (by unfold multiplier; nlinarith only [hu,sq_nonneg u])

end Order

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
