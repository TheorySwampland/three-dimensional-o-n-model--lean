module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Allowance
import Mathlib.Tactic.Ring

/-! Aggregate the magnetic and Gaussian row estimates with the
weights of the dyadic moment comparison. -/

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

/-- Total multiplier of the two first-moment and four second-moment
row contributions. -/
def multiplier (u : ℝ) := 2*u + 4*u^2

theorem multiplier_nonneg (hu : 0 ≤ u) : 0 ≤ multiplier u := by
  unfold multiplier
  positivity

theorem bulk_bound (z : Estimates ν A j D (Copy.b c) m N α h H) (hu : 0 ≤ u) :
    Copy.bulk A c u m (B ν) ≤ multiplier u * (H * N^(-(margin α / 512))) := by
  unfold Copy.bulk interaction multiplier
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left z.means hu)
    (mul_le_mul_of_nonneg_left z.old (sq_nonneg u))) (mul_le_mul_of_nonneg_left z.white hu))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left z.mixed (by norm_num : (0:ℝ) ≤ 2)) z.block)
      (sq_nonneg u))).trans_eq ?_
  ring

theorem column_bound (z : Estimates ν A j D (Copy.b c) m N α h H) :
    Copy.column A c j (B ν) ≤ 2 * (H * N^(-(margin α / 512))) :=
  (add_le_add z.trial z.cross).trans_eq (two_mul _).symm

/-- The inserted trial contributes its column twice to the
off-diagonal sum. -/
theorem off_bound (z : Estimates ν A j D (Copy.b c) m N α h H) (hj : j ∉ A) :
    (∑ i ∈ insert j A, ∑ k ∈ (insert j A).erase i, B ν i k ^ 2) ≤
      3 * (H * N^(-(margin α / 512))) := by
  rw [sum_insert hj,erase_insert hj]
  have he : (∑ i ∈ A, ∑ k ∈ (insert j A).erase i, B ν i k ^ 2) =
      (∑ i ∈ A, B ν j i ^ 2) + ∑ i ∈ A, ∑ k ∈ A.erase i, B ν i k ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h : j ≠ i := fun he => hj (he.symm ▸ hi)
    rw [erase_insert_of_ne h, sum_insert (fun hk => hj (mem_of_mem_erase hk)),
      Plan.Row.symm ν i j]
  rw [he]
  exact (add_le_add z.trial (add_le_add z.trial z.old)).trans_eq (by ring)

theorem mean_bound (z : Estimates ν A j D (Copy.b c) m N α h H)
    (i : Tag) (hi : i ∈ insert j A) :
    m i ^ 2 ≤ H * N^(-(margin α / 512)) ∨ m i ^ 2 ≤ H * N^(-(sigma α h / 2)) := by
  rcases mem_insert.mp hi with rfl|ha
  · exact .inr z.trialMean
  exact .inl ((single_le_sum (f := fun k => m k ^ 2) (fun _ _ => sq_nonneg _) ha).trans z.means)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
