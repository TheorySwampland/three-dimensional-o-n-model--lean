module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Energy
import Mathlib.Tactic.Ring

/-! # Removing one or two marked windows from the coefficient sum

After removal, each pair sum is over distinct indices. In particular,
the coefficient estimate does not charge the diagonal variances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

theorem sum_erase (A : Finset Tag) (c : ℝ) (g : Tag → Finset Tag → ℝ) :
    (∑ S ∈ A.powerset, c ^ S.card * ∑ i ∈ S, g i (S.erase i)) =
      c * ∑ i ∈ A, ∑ T ∈ (A.erase i).powerset, c ^ T.card * g i T := by
  simp only [mul_sum]
  rw [sum_comm' (t' := A) (s' := fun i => A.powerset.filter fun S => i ∈ S) (by
    intro S i
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h,h.1 h.2⟩,fun h => h.1⟩)]
  refine sum_congr rfl fun i hi => ?_
  refine sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp (mem_filter.mp hS).1))
  · intro T hT
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hi ((mem_powerset.mp hT).trans (erase_subset _ _))),mem_insert_self _ _⟩
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2
  · intro T hT
    exact erase_insert (fun h => notMem_erase i A (mem_powerset.mp hT h))
  intro S hS
  have hm := (mem_filter.mp hS).2
  rw [show S.card = (S.erase i).card + 1 from (card_erase_add_one hm).symm,pow_succ',mul_assoc]

theorem energy_mono {A B : Finset Tag} {c : ℝ} (h : A ⊆ B) (hc : 0 ≤ c)
    (w : Finset Tag → ℝ) : energy A c w ≤ energy B c w := by
  exact sum_le_sum_of_subset_of_nonneg
    (powerset_mono.mpr h) (fun _ _ _ => mul_nonneg (pow_nonneg hc _) (sq_nonneg _))

def singlePart (m : Tag → ℝ) (w : Finset Tag → ℝ) (S : Finset Tag) : ℝ :=
  ∑ i ∈ S, m i ^ 2 * w (S.erase i) ^ 2

def pairPart (B : Tag → Tag → ℝ) (w : Finset Tag → ℝ) (S : Finset Tag) : ℝ :=
  ∑ i ∈ S, singlePart (B i) w (S.erase i)

theorem single_sum_le (A : Finset Tag) {c : ℝ} (hc : 0 ≤ c)
    (m : Tag → ℝ) (w : Finset Tag → ℝ) :
    (∑ S ∈ A.powerset, c ^ S.card * singlePart m w S) ≤
      c * (∑ i ∈ A, m i ^ 2) * energy A c w := by
  simp only [singlePart]
  rw [sum_erase A c (fun i S => m i ^ 2 * w S ^ 2),mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hc
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (energy_mono (erase_subset i A) hc w) (sq_nonneg (m i)))
  rw [energy,mul_sum]
  exact le_of_eq (sum_congr rfl fun S _ => by ring)

theorem pair_sum_le (A : Finset Tag) {c : ℝ} (hc : 0 ≤ c)
    (B : Tag → Tag → ℝ) (w : Finset Tag → ℝ) :
    (∑ S ∈ A.powerset, c ^ S.card * pairPart B w S) ≤
      c ^ 2 * (∑ i ∈ A, ∑ k ∈ A.erase i, B i k ^ 2) * energy A c w := by
  simp only [pairPart]
  rw [sum_erase A c (fun i S => singlePart (B i) w S),sq c,mul_assoc c c,mul_assoc c,
    mul_assoc c _ (energy A c w),sum_mul]
  conv_rhs => arg 2; rw [mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hc
  apply (single_sum_le (A.erase i) hc (B i) w).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (energy_mono (erase_subset i A) hc w) (sum_nonneg fun _ _ => sq_nonneg _)) hc

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
