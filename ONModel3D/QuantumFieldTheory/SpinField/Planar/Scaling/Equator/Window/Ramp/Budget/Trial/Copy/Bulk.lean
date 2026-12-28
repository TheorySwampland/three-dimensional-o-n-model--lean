module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Mass
import Mathlib.Tactic.Ring

/-! # Diagonal-free energy bound after replication -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag} {A L : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {n : ℕ}

open Signs

private theorem split_pairs {E : Finset Tag} (he : Disjoint A E)
    {P : Tag → Tag → ℝ} (hs : ∀ j k, P j k = P k j) :
    (∑ j ∈ A ∪ E, ∑ k ∈ (A ∪ E).erase j, P j k ^ 2) ≤
      (∑ j ∈ A, ∑ k ∈ A.erase j, P j k ^ 2) +
      (2 * (∑ j ∈ A, ∑ k ∈ E, P j k ^ 2) + ∑ j ∈ E, ∑ k ∈ E, P j k ^ 2) := by
  have h₁ (j : Tag) (hj : j ∈ A) :
      (∑ k ∈ (A ∪ E).erase j, P j k ^ 2) =
        (∑ k ∈ A.erase j, P j k ^ 2) + ∑ k ∈ E, P j k ^ 2 := by
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp he hj),
      sum_union (he.mono_left (erase_subset j A))]
  have h₂ (j : Tag) :
      (∑ k ∈ (A ∪ E).erase j, P j k ^ 2) ≤
        (∑ k ∈ A, P k j ^ 2) + ∑ k ∈ E, P j k ^ 2 := by
    apply (sum_le_sum_of_subset_of_nonneg (erase_subset j (A ∪ E))
      (fun _ _ _ => sq_nonneg _)).trans
    rw [sum_union he]
    exact add_le_add (le_of_eq (sum_congr rfl fun k _ => by rw [hs j k])) le_rfl
  rw [sum_union he,sum_congr rfl h₁,sum_add_distrib]
  refine (add_le_add (le_refl _) (sum_le_sum fun j (_ : j ∈ E) => h₂ j)).trans ?_
  have h₃ : (∑ j ∈ E, ∑ k ∈ A, P k j ^ 2) = ∑ k ∈ A, ∑ j ∈ E, P k j ^ 2 := sum_comm
  rw [sum_add_distrib,h₃]
  exact le_of_eq (by ring)

theorem bulk_le (c : Copies X D 1) (e : Copies X D n) (hn : 0 < n)
    (he : Disjoint A e.labels) (hB : ∀ i j, B i j = B j i) (u : ℝ) :
    interaction (A ∪ e.labels) u (mean c e m) (pair c e B) ≤ bulk A c u m B := by
  have h₁ : (∑ j ∈ A, ∑ k ∈ A.erase j, pair c e B j k ^ 2) =
      ∑ j ∈ A, ∑ k ∈ A.erase j, B j k ^ 2 :=
    sum_congr rfl fun _ hj => sum_congr rfl fun _ hk => by
      rw [pair_old c he B hj (mem_of_mem_erase hk)]
  have hp := split_pairs he (pair_symm c e hB)
  rw [h₁,cross_sq c e hn he B,white_sq c e hn B] at hp
  rw [interaction,mean_sq c e hn he,bulk,interaction]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _))).trans ?_
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
