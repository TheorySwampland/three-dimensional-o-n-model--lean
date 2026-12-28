module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit

/-!
# Fixed probes at positive macroscopic radius
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Scaling Construction

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C M ρ : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part}
    {a : ℕ → Spacing} {p : ℕ → ℕ} {X : Observable}

local notation "U" => fun R => template Δ B z R (polarization c)
local notation "V" => template Δ B z (D.base c) (polarization c)
local notation "w" => D.factor c
local notation "L" => D.coefficient c

/-- The subtraction error for each fixed probe in the original measured units. -/
theorem probe_error (h : Calibrated ν Δ B z D) (hX : Admissible c X) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ 3 * prediction (X - L X • V) n / w n) atTop (𝓝 0) := by
  obtain ⟨η, hη, hcal⟩ := h
  obtain ⟨hp, _, hs, _, _, _, _, he⟩ := hcal c
  obtain ⟨A, _, hA⟩ := (he X hX _).mp rfl
  have hu := (hs.tendsto_rpow_neg_div hp hη).const_mul A
  rw [mul_zero] at hu
  refine squeeze_zero' (.of_forall fun n =>
    div_nonneg (mul_nonneg (by positivity) (prediction_nonneg _ _)) (hp n).le) ?_ hu
  filter_upwards [hA] with n hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right (abs_nonneg _)).trans hn) (hp n).le

/-- Uniform bound for the reference, in the normalization of the calibration. -/
theorem reference_bound (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 * prediction V n / w n ≤ A := by
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨hp, he, hs, _⟩ := hcal c
  have hr := (D.base c).pos
  have hb := hf.prediction_bound hε hr (admissible_template Δ B z (D.base c) c)
    (template_dependsOn _ _ _ _ _) hp hs he
  refine ⟨1 + 2 * |C| * 2 ^ ε, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (D.base c).val] with n hn hn'
  exact (div_le_iff₀ (hp n)).2 (hn.last hn' (hr.trans_le hn'))

theorem reference_part_bound (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (ha : Vanishing a)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
      prediction (readPart Δ B z D (a k) k (polarization c) c .reference) (p k) ≤ A := by
  obtain ⟨A, hA, h₁⟩ := h.reference_bound hε hf
  have h₂ := (h.tendsto_multiplier_radius c ha hρ hp).eventually_lt_const
    (lt_add_one (1 / ρ ^ 3))
  have ht := tendsto_radius_steps ha hρ hp
  obtain ⟨_, _, hcal⟩ := h
  refine ⟨(1 / ρ ^ 3 + 1) * A, by positivity, ?_⟩
  filter_upwards [ht.eventually h₁, h₂, ht.eventually (eventually_gt_atTop 0)] with k hk hk' hk₀
  have hw := (hcal c).1 (p k)
  simp only [readPart, component_polarization, prediction_smul]
  have hn := div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (p k : ℝ) ^ 3)
    (prediction_nonneg V (p k))) hw.le
  refine le_trans ?_ (mul_le_mul hk'.le hk hn (by positivity))
  apply le_of_eq
  field_simp

/-- A fixed probe can be replaced by its signed multiple of the common reference. -/
theorem tendsto_probe_sub_readPart (h : Calibrated ν Δ B z D)
    (ha : Vanishing a) (hX : Admissible c X)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction (reading Δ B z D (a k) k (.probe c X) -
      L X • readPart Δ B z D (a k) k (polarization c) c .reference) (p k))
      atTop (𝓝 0) := by
  have he := (h.probe_error hX).comp (tendsto_radius_steps ha hρ hp)
  refine (h.tendsto_prediction_multiplier (X := fun _ => X - L X • V)
    ha hρ hp he).congr ?_
  intro k
  simp only [reading, readPart, component_polarization, smul_sub, smul_comm (L X)]

theorem tendsto_constant_width (h : Calibrated ν Δ B z D) (ha : Vanishing a)
    (R : ℕ+) (hR : D.cutoff ≤ R.val) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction
      (readPart Δ B z D (a k) k (polarization c) c (.calibrated (fun _ => R)) -
        readPart Δ B z D (a k) k (polarization c) c .reference) (p k))
      atTop (𝓝 0) := by
  have hpos : 0 < L (U R) := by
    obtain ⟨_, _, hcal⟩ := h
    exact (hcal c).2.2.2.2.1 R hR
  have hu := admissible_template Δ B z R c
  have ht := h.tendsto_probe_sub_readPart ha (hu.smul (L (U R))⁻¹) hρ hp
  rw [h.coefficient_smul hu, inv_mul_cancel₀ hpos.ne'] at ht
  simpa only [one_smul, reading, readPart, component_polarization] using ht

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
