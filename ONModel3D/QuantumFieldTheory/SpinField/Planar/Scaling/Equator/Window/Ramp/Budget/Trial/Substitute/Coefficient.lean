module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Threshold
import Mathlib.Tactic.Linarith

/-! The lattice pairing matrix satisfies the clipping criterion
at the same order as the ambient Gaussian reports. -/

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

theorem coefficient_bound (H : ℝ) (r : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hu : a ≤ 100 * (1 + 2 * price r)^2) : a * H ≤ rowConstant H r := by
  exact (mul_le_mul_of_nonneg_left (le_trans (le_abs_self H)
    (le_add_of_nonneg_left zero_le_one)) ha).trans (mul_le_mul_of_nonneg_right hu (by positivity))

theorem three (H : ℝ) (r : ℕ) : 3 * H ≤ rowConstant H r := by
  apply coefficient_bound H r (by norm_num)
  nlinarith only [Magnetic.Signs.price_pos r,sq_nonneg (price r)]

theorem constant (H : ℝ) (r : ℕ) : H ≤ rowConstant H r := by
  apply (one_mul H).symm.le.trans
  exact coefficient_bound H r zero_le_one
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith only [Magnetic.Signs.price_pos r])))

namespace Order

variable (t : Order α h H N r q) (z : Estimates ν A j D (Copy.b c) m N α h H)
include t

theorem envelope {δ : ℝ} (hδ : decay α h ≤ δ) :
    H * N^(-δ) ≤ rowConstant H r * N^(-decay α h) :=
  (mul_le_mul_of_nonneg_right (constant H r) (Real.rpow_nonneg t.pos.le _)).trans (t.compare hδ)

include z

theorem mean (i : Tag) (hi : i ∈ insert j A) : m i ^ 2 ≤ 1/1024 :=
  ((mean_bound z i hi).elim (fun h => h.trans (t.envelope (min_le_right ..)))
    (fun h => h.trans (t.envelope (min_le_left ..)))).trans t.tiny

theorem small (hν : IsFreeBoundaryState betaChi ν) (hj : j ∉ A)
    (hm : ∀ i ∈ insert j A, 0 ≤ m i) : Small (insert j A) m (B ν) q := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
