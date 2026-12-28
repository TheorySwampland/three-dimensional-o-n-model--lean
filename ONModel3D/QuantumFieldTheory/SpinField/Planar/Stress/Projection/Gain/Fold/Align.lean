module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Switch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Aligning a pair of planar spins

Put the larger absolute first component on the reflected side. Since
both spins have unit length, the larger absolute second component is
then on the original side. One sign choice in each component makes
both sums and both oriented differences nonnegative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Critical.AxialComparison (planar_squares)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

def top (i : Fin 2) (x : Site) := if i = 0 then M x else x

@[simp] theorem half_top (i : Fin 2) (x : Site) : half (top i x) = half x := by
  unfold top
  split <;> simp

theorem plus_top (i : Fin 2) (x : Site) : plus i x =
    leg i (top i x) + leg i (M (top i x)) := by
  rw [← plus]
  unfold top
  split <;> simp

theorem minus_top (i : Fin 2) (x : Site) : minus i x =
    leg i (top i x) - leg i (M (top i x)) := by
  unfold minus top
  split <;> simp

def order (ω : SpinConfiguration 2) : Switch where
  swap x := decide (|leg 0 (M x) ω| < |leg 0 x ω|)
  sign _ _ := true

def align (ω : SpinConfiguration 2) : Switch where
  swap := (order ω).swap
  sign x i := decide (0 ≤ leg i ((order ω).image (top i x)) ω)

theorem first_le (ω : SpinConfiguration 2) {x : Site} (hx : 0 ≤ x 0) :
    |leg 0 ((order ω).image x) ω| ≤ |leg 0 ((order ω).image (M x)) ω| := by
  rw [Switch.image_M, Switch.image, half_eq hx]
  simp only [order, decide_eq_true_eq]
  split
  · rw [M_M]
    exact le_of_lt (by assumption)
  · exact le_of_not_gt (by assumption)

theorem second_le (ω : SpinConfiguration 2) {x : Site} (hx : 0 ≤ x 0) :
    |leg 1 ((order ω).image (M x)) ω| ≤ |leg 1 ((order ω).image x) ω| := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (first_le ω hx) 2
  rw [sq_abs, sq_abs] at h
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, sq_abs]
  unfold leg at h ⊢
  linarith! only [h, planar_squares (ω ((order ω).image x)),
    planar_squares (ω ((order ω).image (M x)))]

theorem top_le (ω : SpinConfiguration 2) (i : Fin 2) {x : Site} (hx : 0 ≤ x 0) :
    |leg i (M (top i x)) ((align ω).apply ω)| ≤ leg i (top i x) ((align ω).apply ω) := by
  have he (y : Site) : (align ω).image y = (order ω).image y := rfl
  have hf (y : Site) : |(align ω).coefficient y i| = 1 := by
    unfold Switch.coefficient
    split <;> simp
  rw [Switch.apply_leg, Switch.apply_leg, he, he, abs_mul, hf, one_mul]
  have hg : (align ω).coefficient (top i x) i * leg i ((order ω).image (top i x)) ω =
      |leg i ((order ω).image (top i x)) ω| := by
    rw [Switch.coefficient, half_top, half_eq hx]
    simp only [align, decide_eq_true_eq]
    split
    · rw [one_mul, abs_of_nonneg (by assumption)]
    · rw [neg_one_mul, abs_of_neg (by exact lt_of_not_ge (by assumption))]
  rw [hg]
  fin_cases i
  · simpa [top] using first_le ω hx
  · simpa [top] using second_le ω hx

theorem align_nonneg (ω : SpinConfiguration 2) (i : Fin 2) {x : Site} (hx : 0 ≤ x 0) :
    0 ≤ plus i x ((align ω).apply ω) ∧ 0 ≤ minus i x ((align ω).apply ω) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (top_le ω i hx)
  rw [plus_top, minus_top, Pi.add_apply, Pi.sub_apply]
  exact ⟨by rw [add_comm]; exact neg_le_iff_add_nonneg.mp h₁, sub_nonneg.mpr h₂⟩

def fill (n : ℕ) : Pattern 2 (box n) → SpinConfiguration 2 :=
  fillRegion (box n) (exterior 0)

theorem exterior_nonneg (i : Fin 2) (x : Site) : 0 ≤ leg i x (exterior 0) := by
  change 0 ≤ EuclideanSpace.single (0 : Fin (2:ℕ+)) (1:ℝ) i
  by_cases h : i = (0 : Fin 2)
  · subst i
    erw [PiLp.single_eq_same]
    exact zero_le_one
  · erw [PiLp.single_eq_of_ne 2 h]

theorem stage_nonneg (η : Pattern 2 (box n)) (i : Fin 2) {x : Site} (hx : 0 ≤ x 0) :
    let ω := fill n η
    0 ≤ plus i x ((align ω).stage n ω) ∧ 0 ≤ minus i x ((align ω).stage n ω) := by
  intro ω
  by_cases h : x ∈ box n
  · simpa only [Switch.stage_plus, Switch.stage_minus, ite_eq_left h,
      Switch.apply_plus, Switch.apply_minus] using align_nonneg ω i hx
  · rw [Switch.stage_plus, Switch.stage_minus, ite_eq_right h, ite_eq_right h, one_mul, one_mul]
    have h₁ : leg i x ω = leg i x (exterior 0) := by simp [leg, ω, fill, fillRegion, h]
    have h₂ : leg i (M x) ω = leg i x (exterior 0) := by
      simp [leg, ω, fill, fillRegion, M_mem, h, exterior]
    unfold plus minus
    split <;> rw [Pi.add_apply, Pi.sub_apply, h₁, h₂, sub_self] <;>
      exact ⟨add_nonneg (exterior_nonneg _ _) (exterior_nonneg _ _), le_rfl⟩

theorem Monomial.aligned (h : Monomial X) (η : Pattern 2 (box n)) :
    0 ≤ X ((align (fill n η)).stage n (fill n η)) := by
  induction h with
  | one => exact zero_le_one
  | plus i x hx => exact (stage_nonneg η i hx).1
  | minus i x hx => exact (stage_nonneg η i hx).2
  | mul _ _ hf hg => exact mul_nonneg hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
