module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.UniformWidth

/-!
# Uniform scalar cost for each width prescription

All three prescriptions are scalar multiples of a template already carrying
the measured factor at its own width. The reciprocal coefficient prescription
has uniformly bounded scalar cost because the product tends to one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibration

/-- The scalar relating an arbitrary width reading to the slow-factor reading. -/
def widthFactor (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (k : ℕ) (c : Part) : Width → ℝ
  | .reference => (D.factor c (D.base c).val)⁻¹
  | .growing _ => 1
  | .calibrated R =>
      (D.coefficient c (template Δ B z (R k) (polarization c)) * D.factor c (R k).val)⁻¹

end Calibration

open Scaling Construction

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C M ρ : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part}
    {a : ℕ → Spacing} {p : ℕ → ℕ} {X : Observable}

local notation "U" => fun R => template Δ B z R (polarization c)
local notation "V" => template Δ B z (D.base c) (polarization c)
local notation "w" => D.factor c
local notation "L" => D.coefficient c

open Calibration

theorem widthFactor_bound (h : Calibrated ν Δ B z D) (c : Part) :
    ∃ F : ℝ, 0 < F ∧ ∀ k W, |widthFactor Δ B z D k c W| ≤ F := by
  obtain ⟨_, _, hcal⟩ := h
  have ht := (hcal c).2.2.2.2.2.1.inv₀ one_ne_zero
  rw [inv_one] at ht
  obtain ⟨F, _, hF⟩ := pnat_abs_bound ht
  refine ⟨max 1 (max |(D.factor c (D.base c).val)⁻¹| F),
    lt_max_of_lt_left one_pos, fun k W => ?_⟩
  cases W with
  | reference => exact (le_max_left _ _).trans (le_max_right _ _)
  | growing R => simpa only [widthFactor, abs_one] using
      (le_max_left (1 : ℝ) (max |(D.factor c (D.base c).val)⁻¹| F))
  | calibrated R => exact (hF (R k)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem readPart_factor (h : Calibrated ν Δ B z D) (b : Spacing) (k : ℕ) (W : Width) :
    let R := widthRadius D k c W
    readPart Δ B z D b k (polarization c) c W =
      multiplier D b c • widthFactor Δ B z D k c W • w R.val • U R := by
  obtain ⟨_, _, hcal⟩ := h
  have hw := (hcal c).1
  cases W with
  | growing R => simp only [widthRadius, readPart, component_polarization, widthFactor, one_smul]
  | reference =>
    simp only [widthRadius, readPart, component_polarization, widthFactor,
      inv_smul_smul₀ (hw (D.base c).val).ne']
  | calibrated R =>
    simp only [widthRadius, readPart, component_polarization, widthFactor, mul_inv,
      mul_smul, inv_smul_smul₀ (hw (R k).val).ne']

/-- This bound is uniform over all widths, including the finite part below
the cutoff. At an early zero coefficient Lean's inverse is zero. -/
theorem uniform_polarization (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M) :
    ∃ K : ℕ, 0 < K ∧ ∃ F : ℝ, 0 < F ∧ ∀ (b : Spacing) (k : ℕ) (W : Width) (n : ℕ),
      K * (widthRadius D k c W).val ≤ n →
      (n : ℝ) ^ 3 * prediction (readPart Δ B z D b k (polarization c) c W) n ≤
        |multiplier D b c| * (F * w n) := by
  obtain ⟨K, hK, A, hA, hu⟩ := h.uniform_template hε hf hs
  obtain ⟨F, hF, hv⟩ := h.widthFactor_bound c
  refine ⟨K, hK, F * A, by positivity, fun b k W n hn => ?_⟩
  have hw : 0 < w n := by
    obtain ⟨_, _, hcal⟩ := h
    exact (hcal c).1 n
  let R := widthRadius D k c W
  have hq := (div_le_iff₀ hw).mp (hu R n hn)
  rw [h.readPart_factor, prediction_smul, prediction_smul, mul_left_comm,
    mul_left_comm _ |widthFactor Δ B z D k c W|, mul_assoc F A]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hv k W) hq (mul_nonneg (by positivity) (prediction_nonneg _ _)) hF.le)
    (abs_nonneg _)

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
