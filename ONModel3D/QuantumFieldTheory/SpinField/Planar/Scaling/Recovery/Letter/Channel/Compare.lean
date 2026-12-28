module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Scale

/-! Comparison at arbitrary observations of two local tables.
The two coefficients allow distinct choices of reference density
and a private random reconstruction of discrete observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Posterior Block
open Change (free factor)
local notation "Ω" => SpinConfiguration 2

variable (c : Site) (L : ℕ) (v : Site) {I J : Type} [Fintype I] [Fintype J]
    {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}
    (hS : ∀ i, Measurable (S i)) (hT : ∀ i, Measurable (T i))
    (hs : ∀ i, Local L (S i)) (ht : ∀ i, Local L (T i))
    (y : I × Fin 2 → ℝ) (z : J × Fin 2 → ℝ) {a b : ℝ}

include hs ht

private theorem capped (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    (∫ σ, a * likelihood S y σ * mark c L S hS y v σ ∂(free c L v).toMeasure) ≤
      (∫ σ, b * likelihood T z σ * mark c L T hT z v σ ∂(free c L v).toMeasure) +
        factor * ∫ σ, |a * likelihood S y σ - b * likelihood T z σ| ∂(free c L v).toMeasure := by
  let e := Equiv.refl (Option (I ⊕ J))
  let f := Equiv.optionCongr (Equiv.sumComm I J)
  have hx := measurable_lift e a hS y
  have hw := measurable_lift f b hT z
  have h := Change.mark_change c L v hx hw (local_lift e a hs y) (local_lift f b ht z)
  rw [mark_eq c L v hx hS 0 y ha (likelihood_lift e ha ha' S y),
    mark_eq c L v hw hT 0 z hb (likelihood_lift f hb hb' T z)] at h
  simp_rw [likelihood_lift e ha ha' S y,likelihood_lift f hb hb' T z] at h
  exact h

theorem compare (ha : 0 < a) (hb : 0 < b) :
    (∫ σ, a * likelihood S y σ * mark c L S hS y v σ ∂(free c L v).toMeasure) ≤
      (∫ σ, b * likelihood T z σ * mark c L T hT z v σ ∂(free c L v).toMeasure) +
        factor * ∫ σ, |a * likelihood S y σ - b * likelihood T z σ| ∂(free c L v).toMeasure := by
  let r := (a + b)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hu : r * a ≤ 1 := (inv_mul_le_iff₀ (add_pos ha hb)).mpr (by linarith)
  have hw : r * b ≤ 1 := (inv_mul_le_iff₀ (add_pos ha hb)).mpr (by linarith)
  have h := capped c L v hS hT hs ht y z (mul_pos hr ha) hu (mul_pos hr hb) hw
  simp_rw [mul_assoc r,← mul_sub,abs_mul,abs_of_pos hr,integral_const_mul] at h
  rw [mul_left_comm factor r,← mul_add] at h
  exact (mul_le_mul_iff_right₀ hr).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Channel
end
