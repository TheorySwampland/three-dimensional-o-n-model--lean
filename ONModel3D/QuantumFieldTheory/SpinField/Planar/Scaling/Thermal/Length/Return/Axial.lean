module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Power
import Mathlib.Tactic.FieldSimp

/-! Bounds for the two axial amplitudes in the same physical prefix.
The power margins do not depend on the extension factor of the prefix
when its mass tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter StatisticalMechanics.PhaseDiagram
open Critical (pointDecayConstant pointDecayConstant_pos)
open Critical.Drop (axial)
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open Ratio (value value_pos)
open scoped Topology

variable {D η C β c : ℝ} {r R : ℕ}

private theorem invert {x y p a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) :
    C⁻¹ * (a/b)^p ≤ x/y ↔ y/x ≤ C * (b/a)^p := by
  rw [show a/b = (b/a)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity), ← mul_inv,
    show x/y = (y/x)⁻¹ by rw [inv_div],inv_le_inv₀ (by positivity) (by positivity)]

theorem Powers.magnetic (h : Powers D η C) (hC : 0 < C) (hd : Density D c) (hc : 0 < c)
    (hβ : β ∈ Set.Icc (betaChi/2) betaChi) (hr : 1 ≤ r) (hrR : r ≤ R)
    (hw : (R:ℝ) * m β ≤ D) :
    (pointDecayConstant * C / c)⁻¹ * ((R:ℝ)/r)^(1+η) ≤
      axial (XY.freeState β) r / axial (XY.freeState β) R ∧
    axial (XY.freeState β) r / axial (XY.freeState β) R ≤
      pointDecayConstant * C / c * ((R:ℝ)/r)^(3/2-η) := by
  have hb := in_band hβ
  have hν := free_regular hb
  have hg := free_axial_pos hb.1
  have hP := pointDecayConstant_pos
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  obtain ⟨hl,hu,_⟩ := h β hβ r R hr hrR hw
  have hr' := hd β hβ r hr (window_mono hb hrR hw)
  have hR' := hd β hβ R (hr.trans hrR) hw
  constructor
  · rw [invert (hg _) (hg _) hy hx (by positivity),div_le_iff₀ (hg r)]
    have hh := Record.Axis.axial_of_ratio hν (hr.trans hrR) hr hC hc hr' hu
    rwa [show (3:ℝ) - (2-η) = 1+η by ring] at hh
  · rw [div_le_iff₀ (hg R)]
    have hh := Record.Axis.axial_of_ratio hν hr (hr.trans hrR) hC hc hR'
      ((invert (positive hb R) (positive hb r) hy hx hC).mp hl)
    rwa [show (3:ℝ) - (3/2+η) = 3/2-η by ring] at hh

theorem Powers.second (h : Powers D η C) (hC : 0 < C) (hd : Density D c) (hc : 0 < c)
    (hβ : β ∈ Set.Icc (betaChi/2) betaChi) (hr : 1 ≤ r) (hrR : r ≤ R)
    (hw : (R:ℝ) * m β ≤ D) :
    (C * (pointDecayConstant * C / c))⁻¹ * ((R:ℝ)/r)^(1+3*η) ≤
      amplitude (XY.freeState β) r / amplitude (XY.freeState β) R ∧
    amplitude (XY.freeState β) r / amplitude (XY.freeState β) R ≤
      C * (pointDecayConstant * C / c) * ((R:ℝ)/r)^(5/2-3*η) := by
  have hb := in_band hβ
  have hg := free_axial_pos hb.1
  have hP := pointDecayConstant_pos
  have hx : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have ht := div_pos hy hx
  have hf := value_pos hb.1
  obtain ⟨_,_,hl,hu⟩ := h β hβ r R hr hrR hw
  obtain ⟨h₁,h₂⟩ := h.magnetic hC hd hc hβ hr hrR hw
  have he : amplitude (XY.freeState β) r / amplitude (XY.freeState β) R =
      (value β r / value β R) * (axial (XY.freeState β) r / axial (XY.freeState β) R) := by
    have hgr := hg r
    have hgR := hg R
    unfold value
    field_simp
  rw [he]
  constructor
  · rw [show (1:ℝ)+3*η = 2*η+(1+η) by ring,Real.rpow_add ht,mul_inv,mul_mul_mul_comm]
    exact mul_le_mul ((invert (hf r) (hf R) hy hx hC).mpr hu) h₁
      (by positivity) (div_pos (hf _) (hf _)).le
  · rw [show (5:ℝ)/2-3*η = (1-2*η)+(3/2-η) by ring,Real.rpow_add ht,
      mul_mul_mul_comm C]
    exact mul_le_mul ((invert (hf R) (hf r) hx hy hC).mp hl) h₂
      (div_pos (hg _) (hg _)).le (by positivity)

theorem Powers.prefix (h : Powers D η C) (hD : 0 < D) {b : ℕ → Band} {u : ℕ → ℕ}
    (hm : Tendsto (fun i => (u i : ℝ) * m (b i)) atTop (𝓝 0)) (A : ℝ) :
    ∀ᶠ i in atTop, ∀ r R : ℕ, 1 ≤ r → r ≤ R → (R:ℝ) ≤ A * u i →
      C⁻¹ * ((R:ℝ)/r)^(3/2+η) ≤ X (b i) R / X (b i) r ∧
      X (b i) R / X (b i) r ≤ C * ((R:ℝ)/r)^(2-η) ∧
      C⁻¹ * ((r:ℝ)/R)^(1-2*η) ≤ value (b i) R / value (b i) r ∧
      value (b i) R / value (b i) r ≤ C * ((r:ℝ)/R)^(2*η) := by
  have ht := hm.const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hD] with i hi r R hr hrR hw
  exact h _ (b i).property r R hr hrR ((mul_le_mul_of_nonneg_right hw
    (m_nonneg (in_band (b i).property))).trans ((mul_assoc _ _ _).trans_le hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
