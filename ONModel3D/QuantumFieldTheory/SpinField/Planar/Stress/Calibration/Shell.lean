module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Potter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Orbit

/-!
# The outer-shell prediction bound

The width can vary independently in the two components. At any distance
greater than a fixed multiple of the local support, the measured stress
obeys a power bound with exponent `3 + ζ` for every `ζ > 0`.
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

variable {ζ C₀ : ℝ}

/-- Uniform prediction for the selected polarization, simultaneously over
all widths compatible with the observation radius. -/
theorem prediction_polarization_shell (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) (hζ : 0 < ζ) (hC : 0 < C₀) :
    ∃ K : ℕ, 0 < K ∧ ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, ∀ (W : Width) (p : ℕ),
      K * (widthRadius D k c W).val ≤ p → (a k).val * p ≤ C₀ →
      prediction (readPart Δ B z D (a k) k (polarization c) c W) p ≤
        F * ((a k).val * p) ^ (-3 - ζ) := by
  obtain ⟨J, hJ, A, hA, hu⟩ := h.uniform_polarization hε hf hs
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨hw, _, hslow, _⟩ := hcal c
  obtain ⟨N, hN, F, hF, h₁⟩ := hslow.radius_power_bound hw ha hζ hC
  refine ⟨max J N, hJ.trans_le (le_max_left _ _), A * F, by positivity, ?_⟩
  filter_upwards [h₁] with k hk W p hp hpc
  have hNp := (le_max_right J N).trans
    ((Nat.le_mul_of_pos_right _ (widthRadius D k c W).pos).trans hp)
  have hJp := (Nat.mul_le_mul_right _ (le_max_left J N)).trans hp
  exact prediction_shell_arithmetic (a k).property (by exact_mod_cast hN.trans_le hNp)
    (hw _) hA (hu _ k W p hJp) (hk p hNp hpc)

theorem prediction_part_shell (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {A : Tensor} (hA : A.IsSymm) (hζ : 0 < ζ) (hC : 0 < C₀) :
    ∃ K : ℕ, 0 < K ∧ ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, ∀ (W : Width) (p : ℕ),
      K * (widthRadius D k c W).val ≤ p → (a k).val * p ≤ C₀ →
      prediction (readPart Δ B z D (a k) k A c W) p ≤
        F * ((a k).val * p) ^ (-3 - ζ) := by
  obtain ⟨K, hK, F, hF, hu⟩ := h.prediction_polarization_shell hε hf hs ha hζ hC
  let H := ∑ i, |orbitWeight A c i|
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K, hK, (H + 1) * F, by positivity, ?_⟩
  filter_upwards [hu] with k hk W p hp hpc
  rw [readPart_orbit Δ B z D _ _ A hA c W, mul_assoc (H + 1)]
  have hb := IsBoundedObservable.of_admissible
    (admissible_readPart_polarization Δ B z D (a k) k c W)
  exact (prediction_orbitSum_le hb A c p).trans
    (mul_le_mul (le_add_of_nonneg_right one_pos.le) (hk W p hp hpc)
      (prediction_nonneg _ _) (by positivity))

/-- Uniform over both width schedules, even before restricting to convergent ones. -/
theorem prediction_tensor_shell_uniform (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {A : Tensor} (hA : A.IsSymm) (hζ : 0 < ζ) (hC : 0 < C₀) :
    ∃ K : ℕ, 0 < K ∧ ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, ∀ (W : Part → Width) (p : ℕ),
      K * tensorRadius D k W ≤ p → (a k).val * p ≤ C₀ →
      prediction (readTensor Δ B z D (a k) k A W) p ≤ F * ((a k).val * p) ^ (-3 - ζ) := by
  have hb (c : Part) := h.prediction_part_shell hε (hf c) (hs c) ha hA hζ hC
  obtain ⟨J, hJ, F, hF, hu⟩ := hb .diagonal
  obtain ⟨K, _, G, hG, hv⟩ := hb .shear
  refine ⟨max J K, hJ.trans_le (le_max_left _ _), F + G, by positivity, ?_⟩
  filter_upwards [hu, hv] with k hk hk' W p hp hpc
  have h₁ := (Nat.mul_le_mul (le_max_left J K) (widthRadius_le_tensorRadius D k W .diagonal)).trans hp
  have h₂ := (Nat.mul_le_mul (le_max_right J K) (widthRadius_le_tensorRadius D k W .shear)).trans hp
  have hm (c : Part) := IsBoundedObservable.of_continuous
    (readPart_continuous Δ B z D (a k) k A c (W c))
  rw [add_mul]
  exact (prediction_add_le (hm .diagonal) (hm .shear) p).trans
    (add_le_add (hk _ p h₁ hpc) (hk' _ p h₂ hpc))

theorem prediction_tensor_shell (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {W : Part → Width} (_hW : ∀ c, Fits D a (W c))
    {A : Tensor} (hA : A.IsSymm) (hζ : 0 < ζ) (hC : 0 < C₀) :
    ∃ K : ℕ, 0 < K ∧ ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, ∀ p : ℕ,
      K * tensorRadius D k W ≤ p → (a k).val * p ≤ C₀ →
      prediction (readTensor Δ B z D (a k) k A W) p ≤ F * ((a k).val * p) ^ (-3 - ζ) := by
  obtain ⟨K, hK, F, hF, hu⟩ := h.prediction_tensor_shell_uniform hε hf hs ha hA hζ hC
  exact ⟨K, hK, F, hF, hu.mono fun _ hk => hk W⟩

/-- Support and prediction bound for an exterior test at fixed physical distance. -/
theorem tensorPrediction (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {W : Part → Width} (hW : ∀ c, Fits D a (W c)) :
    TensorPrediction Δ B z D a W := by
  intro A hA p ρ hρ hp
  obtain ⟨K, hK, F, hF, hu⟩ :=
    h.prediction_tensor_shell hε hf hs ha hW hA one_pos (by positivity : 0 < ρ + 1)
  have hfit := (tendsto_tensorRadius ha hW).const_mul (K : ℝ)
  rw [mul_zero] at hfit
  have hlarge := hfit.eventually_lt_const (half_pos hρ)
  have hsmall := hp.eventually_const_lt (half_lt_self hρ)
  have hpow := (hp.rpow_const (p := (-3 - 1 : ℝ)) (Or.inl hρ.ne')).const_mul F
  refine ⟨F * ρ ^ (-3 - 1 : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hu, hlarge, hsmall, hp.eventually_le_const (lt_add_one _),
    hpow.eventually_le_const (lt_add_one _)] with k hk h₁ h₂ h₃ h₄
  have hmul : (a k).val * ((K * tensorRadius D k W : ℕ) : ℝ) <
      (a k).val * (p k : ℝ) := by
    rw [Nat.cast_mul, mul_left_comm]
    exact h₁.trans h₂
  have hkp : K * tensorRadius D k W ≤ p k := by
    exact_mod_cast ((mul_lt_mul_iff_right₀ (a k).property).mp hmul).le
  exact ⟨dependsOn_box_mono ((Nat.le_mul_of_pos_left _ hK).trans hkp)
    (readTensor_dependsOn _ _ _ _ _ _ _ _), (hk _ hkp h₃).trans h₄⟩

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
