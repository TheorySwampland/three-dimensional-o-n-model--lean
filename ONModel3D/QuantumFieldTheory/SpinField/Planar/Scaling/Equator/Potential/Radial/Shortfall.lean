module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Variation
import Mathlib.Tactic.Linarith

/-! One-sided radial comparison and its stability in local L¹. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Radial

variable {a : ℕ} {f g p q : ℝ → ℝ}

/-- How much the second observation falls below the first. -/
def shortfall (a : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ∫ s in band a, max (f s - g s) 0

theorem nonneg (a : ℕ) (f g : ℝ → ℝ) : 0 ≤ shortfall a f g :=
  integral_nonneg fun _ => le_max_right _ _

theorem gap_integrable (hf : IntegrableOn f (band a)) (hg : IntegrableOn g (band a)) :
    IntegrableOn (fun s => max (f s - g s) 0) (band a) :=
  (hf.sub hg).sup (integrable_zero _ _ _)

theorem mono (hf : IntegrableOn f (band a)) (hg : IntegrableOn g (band a))
    (hp : IntegrableOn p (band a)) (hq : IntegrableOn q (band a))
    (hl : ∀ s ∈ band a, f s ≤ p s) (hr : ∀ s ∈ band a, q s ≤ g s) :
    shortfall a f g ≤ shortfall a p q :=
  setIntegral_mono_on (gap_integrable hf hg) (gap_integrable hp hq) measurableSet_Icc
    (fun s hs => max_le_max (sub_le_sub (hl s hs) (hr s hs)) le_rfl)

/-- Comparison through the continuum and lattice secants at a fixed arm. -/
theorem via (hf : IntegrableOn f (band a)) (hg : IntegrableOn g (band a))
    (hp : IntegrableOn p (band a)) (hq : IntegrableOn q (band a)) :
    shortfall a f g ≤ mass a (fun s => f s - p s) + mass a (fun s => p s - q s) +
      shortfall a q g := by
  have h₁ : IntegrableOn (fun s => |f s - p s|) (band a) := (hf.sub hp).abs
  have h₂ : IntegrableOn (fun s => |p s - q s|) (band a) := (hp.sub hq).abs
  have h₃ : IntegrableOn (fun s => |f s - p s| + |p s - q s|) (band a) := h₁.add h₂
  have h₄ := gap_integrable hq hg
  unfold mass shortfall
  rw [← integral_add h₁ h₂, ← integral_add h₃ h₄]
  apply setIntegral_mono_on (gap_integrable hf hg) (h₃.add h₄) measurableSet_Icc
  intro s _
  simp only [Pi.add_apply]
  apply max_le
  · linarith only [le_abs_self (f s - p s), le_abs_self (p s - q s),
      le_max_left (q s - g s) 0]
  · exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_right _ _)

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
