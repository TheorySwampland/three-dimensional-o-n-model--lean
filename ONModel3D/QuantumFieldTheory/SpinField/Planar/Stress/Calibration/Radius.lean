module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Template

/-!
# The support radius of physically shrinking tensor widths

The two cubic components may follow independent schedules. Their maximum
contains every site of the local reading.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Scaling

/-- Lattice radius in the selected cubic component. -/
def widthRadius (D : Calibration) (k : ℕ) (c : Part) : Width → ℕ+
  | .reference => D.base c
  | .growing R | .calibrated R => R k

/-- One box containing both components of the tensor reading. -/
def tensorRadius (D : Calibration) (k : ℕ) (W : Part → Width) : ℕ :=
  max (widthRadius D k .diagonal (W .diagonal)).val (widthRadius D k .shear (W .shear)).val

/-- Uniform control on an exterior comparison box at positive physical radius. -/
def TensorPrediction (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : ℕ → Spacing) (W : Part → Width) : Prop :=
  ∀ (A : Tensor), A.IsSymm → ∀ (p : ℕ → ℕ) (ρ : ℝ), 0 < ρ →
    Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) →
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ k in atTop,
      DependsOn (readTensor Δ B z D (a k) k A W) (box (p k) : Set Site) ∧
      prediction (readTensor Δ B z D (a k) k A W) (p k) ≤ U

variable {D : Calibration} {a : ℕ → Spacing}

theorem tensorRadius_pos (D : Calibration) (k : ℕ) (W : Part → Width) :
    0 < tensorRadius D k W :=
  (widthRadius D k .diagonal (W .diagonal)).pos.trans_le (le_max_left _ _)

theorem widthRadius_le_tensorRadius (D : Calibration) (k : ℕ) (W : Part → Width) (c : Part) :
    (widthRadius D k c (W c)).val ≤ tensorRadius D k W := by
  cases c
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem readPart_dependsOn (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (c : Part) (W : Width) :
    DependsOn (readPart Δ B z D a k A c W) (box (widthRadius D k c W).val : Set Site) := by
  intro σ τ h
  have ht := template_dependsOn Δ B z (widthRadius D k c W) (component A c) h
  cases W <;> simp only [readPart, widthRadius, Pi.smul_apply] at ht ⊢ <;> rw [ht]

theorem readTensor_dependsOn (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (a : Spacing) (k : ℕ) (A : Tensor) (W : Part → Width) :
    DependsOn (readTensor Δ B z D a k A W) (box (tensorRadius D k W) : Set Site) := by
  intro σ τ h
  have hc (c : Part) := dependsOn_box_mono (widthRadius_le_tensorRadius D k W c)
    (readPart_dependsOn Δ B z D a k A c (W c)) h
  exact congrArg₂ (· + ·) (hc .diagonal) (hc .shear)

theorem tendsto_widthRadius (ha : Vanishing a) (c : Part) {W : Width} (hW : Fits D a W) :
    Tendsto (fun k => (a k).val * ((widthRadius D k c W).val : ℝ)) atTop (𝓝 0) := by
  cases W with
  | reference => simpa only [widthRadius, zero_mul] using ha.mul_const ((D.base c).val : ℝ)
  | growing R | calibrated R => exact hW.2

theorem tendsto_tensorRadius (ha : Vanishing a) {W : Part → Width} (hW : ∀ c, Fits D a (W c)) :
    Tendsto (fun k => (a k).val * (tensorRadius D k W : ℝ)) atTop (𝓝 0) := by
  have hh := (tendsto_widthRadius ha .diagonal (hW .diagonal)).max
    (tendsto_widthRadius ha .shear (hW .shear))
  rw [max_self] at hh
  refine hh.congr fun k => ?_
  simp only [tensorRadius, Nat.cast_max, mul_max_of_nonneg _ _ (a k).property.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
