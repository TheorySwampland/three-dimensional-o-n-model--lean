module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Polarized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Antipodal

/-!
# Replacing a lattice insertion at positive physical distance

For any allowed width, the prediction of the difference from the appropriate
reference tends to zero. The statement includes arbitrary fixed probes of
either sign, even when the leading coefficient is zero.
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

theorem tendsto_readPart_sub_reference (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {A : Tensor} (hA : A.IsSymm) {W : Width} (hW : Fits D a W)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction
      (readPart Δ B z D (a k) k A c W - readPart Δ B z D (a k) k A c .reference) (p k))
      atTop (𝓝 0) := by
  have ht := (h.tendsto_polarization hε hf hs ha hW hρ hp).const_mul
    (∑ j, |orbitWeight A c j|)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => prediction_nonneg _ _) (fun k => ?_) ht
  rw [readPart_orbit Δ B z D _ _ A hA c W, readPart_orbit Δ B z D _ _ A hA c .reference,
    orbitSum_sub]
  exact prediction_orbitSum_le
    ((IsBoundedObservable.of_continuous (readPart_continuous _ _ _ _ _ _ _ _ _)).sub
      (.of_continuous (readPart_continuous _ _ _ _ _ _ _ _ _))) A c (p k)

theorem tendsto_readTensor_sub_reference (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {A : Tensor} (hA : A.IsSymm) {W : Part → Width} (hW : ∀ c, Fits D a (W c))
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction
      (readTensor Δ B z D (a k) k A W - readTensor Δ B z D (a k) k A (fun _ => .reference))
      (p k)) atTop (𝓝 0) := by
  have hc (c : Part) := h.tendsto_readPart_sub_reference hε (hf c) (hs c) ha hA (hW c) hρ hp
  have ht := (hc .diagonal).add (hc .shear)
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => prediction_nonneg _ _) (fun k => ?_) ht
  have hb (c : Part) : IsBoundedObservable
      (readPart Δ B z D (a k) k A c (W c) - readPart Δ B z D (a k) k A c .reference) :=
    (IsBoundedObservable.of_continuous (readPart_continuous _ _ _ _ _ _ _ _ _)).sub
      (.of_continuous (readPart_continuous _ _ _ _ _ _ _ _ _))
  rw [readTensor, readTensor, add_sub_add_comm]
  exact prediction_add_le (hb .diagonal) (hb .shear) _

/-- Replacement in every allowed separated slot, with the same labels and
coefficients used by the lattice word. -/
theorem tendsto_reading_sub_reference (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {s : Slot} (hal : Allowed D a s)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction (reading Δ B z D (a k) k s -
      coefficient D s • reading Δ B z D (a k) k (referenceSlot (continuumLabel (label s))))
      (p k)) atTop (𝓝 0) := by
  cases s with
  | spin i =>
    simp [label, continuumLabel, referenceSlot, coefficient, prediction, finiteExpectation]
  | tensor A W =>
    simp only [label, continuumLabel, referenceSlot, reading, coefficient, one_smul,
      symmetricPart_of_symm hal.1]
    exact h.tendsto_readTensor_sub_reference hε hf hs ha hal.1 hal.2 hρ hp
  | probe c X =>
    have he := h.tendsto_probe_sub_readPart ha (c := c) (X := X) hal hρ hp
    have eq (k : ℕ) : readTensor Δ B z D (a k) k (polarization c) (fun _ => .reference) =
        readPart Δ B z D (a k) k (polarization c) c .reference := by
      simpa only [component_polarization] using
        readTensor_component D Δ B z (a k) k (polarization c) (fun _ => .reference) c
    simp only [label, continuumLabel, referenceSlot, reading, coefficient,
      symmetricPart_of_symm (polarization_symm c), eq]
    exact he

theorem eventually_bounded_referencePart (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (ha : Vanishing a)
    {A : Tensor} (hA : A.IsSymm) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop,
      prediction (readPart Δ B z D (a k) k A c .reference) (p k) ≤ F := by
  obtain ⟨F, hF, h₁⟩ := h.reference_part_bound hε hf ha hρ hp
  let H := ∑ j, |orbitWeight A c j|
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨H * F + 1, by positivity, ?_⟩
  filter_upwards [h₁] with k hk
  rw [readPart_orbit Δ B z D _ _ A hA c .reference]
  exact (prediction_orbitSum_le
    (.of_continuous (readPart_continuous _ _ _ _ _ _ _ _ _)) A c (p k)).trans
      ((mul_le_mul_of_nonneg_left hk hH).trans (le_add_of_nonneg_right one_pos.le))

/-- The reference tensor remains bounded in the prediction seminorm at
every fixed positive physical radius, including nonsymmetric input labels. -/
theorem eventually_bounded_referenceTensor (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (ha : Vanishing a) (A : Tensor)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop,
      prediction (reading Δ B z D (a k) k (referenceSlot (.inr A))) (p k) ≤ F := by
  have hb (c : Part) := h.eventually_bounded_referencePart hε (hf c) ha
    (Splitting.symmetricPart_symm A) hρ hp
  obtain ⟨F, hF, h₁⟩ := hb .diagonal
  obtain ⟨G, hG, h₂⟩ := hb .shear
  refine ⟨F + G, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with k hk₁ hk₂
  have hm (c : Part) := IsBoundedObservable.of_continuous
    (readPart_continuous Δ B z D (a k) k (Splitting.symmetricPart A) c .reference)
  exact (prediction_add_le (hm .diagonal) (hm .shear) _).trans (add_le_add hk₁ hk₂)

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
