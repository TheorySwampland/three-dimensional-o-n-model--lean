module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition

/-!
# Subtracting a local stress representative

A representative of the same cubic type can be subtracted on a common
mesh. A zero reflected norm of the remainder at each physical radius
then gives a small free prediction via single-mirror detection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

namespace Local

open Shell

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Part} {n : ℕ → ℕ} {p : ℝ}

/-- A signed linear combination at the larger of the two support radii. -/
def perturb (Z : Local c n) (a : ℝ) (Y : Local c n) : Local c n where
  X j := Z.X j + a • Y.X j
  r j := max (Z.r j) (Y.r j)
  admissible j := (Z.admissible j).add ((Y.admissible j).smul a)
  support j := by
    simpa only [one_smul] using dependsOn_box_combination (Z.support j) (Y.support j) 1 a
  shrinks K := by
    filter_upwards [Z.shrinks K, Y.shrinks K] with j h₁ h₂
    rw [mul_max_of_nonneg _ _ (Nat.zero_le K)]
    exact max_le h₁ h₂

theorem Degree.perturb {Z Y : Local c n} (hz : Z.Degree p) (hy : Y.Degree p) (a : ℝ) :
    (Z.perturb a Y).Degree p := by
  obtain ⟨A, hA, ha⟩ := hz
  obtain ⟨B, hB, hb⟩ := hy
  refine ⟨A + |a| * B, by positivity, fun u hu hu' => ?_⟩
  filter_upwards [ha u hu hu', hb u hu hu'] with j hj hj'
  have h := prediction_add_le (Z.bounded j) ((Y.bounded j).smul a) ⌊u * n j⌋₊
  rw [prediction_smul] at h
  rw [add_mul, mul_assoc]
  exact h.trans (add_le_add hj (mul_le_mul_of_nonneg_left hj' (abs_nonneg _)))

/-- The insertion is zero in the one-mirror quotient. -/
def Vanishes (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 →
    Tendsto (fun j => mirror ν (Z.X j) ⌊u * n j⌋₊) atTop (𝓝 0)

theorem Vanishes.prediction_zero {Z : Local c n} (h : Z.Vanishes ν) (hd : Detects ν)
    (hn : Tendsto n atTop atTop) (hz : Z.Degree p) :
    Tendsto (fun j => prediction (Z.X j) (n j)) atTop (𝓝 0) :=
  hd n Z.r Z.X hn Z.bounded Z.support Z.shrinks (fun _ => hz.bounded) h

/-- A vanishing prediction of the difference leaves only the wall cost
of the retained multiple of the standard insertion. -/
theorem prediction_le_of_zero {Z Y : Local c n} {a A : ℝ}
    (ht : Tendsto (fun j => prediction ((Z.perturb a Y).X j) (n j)) atTop (𝓝 0))
    (hA : ∀ᶠ j in atTop, prediction (Y.X j) (n j) ≤ A)
    {d : ℝ} (he : 0 < d) :
    ∀ᶠ j in atTop, prediction (Z.X j) (n j) ≤ A * |a| + d := by
  filter_upwards [hA, ht.eventually_le_const he] with j hj hsmall
  have hb := (abs_le.mp (abs_prediction_add_sub_le (Z.admissible j).1
    ((Y.bounded j).smul a) (n j))).1
  rw [prediction_smul] at hb
  change prediction (Z.X j + a • Y.X j) (n j) ≤ d at hsmall
  linarith only [hb, hsmall, mul_le_mul_of_nonneg_left hj (abs_nonneg a)]

/-- A nonzero stress component has a known wall cost. The invisible
remainder contributes an error tending to zero. -/
theorem Vanishes.prediction_le {Z Y : Local c n} {a A : ℝ}
    (h : (Z.perturb a Y).Vanishes ν) (hd : Detects ν)
    (hn : Tendsto n atTop atTop) (hz : Z.Degree p) (hy : Y.Degree p)
    (hA : ∀ᶠ j in atTop, prediction (Y.X j) (n j) ≤ A)
    {d : ℝ} (he : 0 < d) :
    ∀ᶠ j in atTop, prediction (Z.X j) (n j) ≤ A * |a| + d :=
  prediction_le_of_zero (h.prediction_zero hd hn (hz.perturb hy a)) hA he

end Local

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
