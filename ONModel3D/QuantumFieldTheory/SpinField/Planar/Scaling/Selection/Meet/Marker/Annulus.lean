module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Jensen
import Mathlib.Tactic.Ring

/-! One report leaves a bounded stopping term and a continuation term
carrying exactly one additional mismatch factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W X Z e : Ω → ℝ} {A C : ℝ}

/-- A single annulus, with a gap before the next one. X and Z are the
two outer readings before and after this step. Y lies at the inner side
of the report. The domination is the matched part of the conditional
product coupling, tested against the exterior weight W. -/
def Annulus (μ : Measure Ω) (W X Z e : Ω → ℝ) (A C : ℝ) : Prop :=
  ∃ (Y : Ω → ℝ) (m : MeasurableSpace Ω) (R G κ B : ℝ),
    m ≤ mΩ ∧ Floor (mΩ := mΩ) μ m κ ∧ 0 ≤ B ∧ (∫ x, Y x ^ 2 ∂μ) < κ * B ∧
    R ^ 2 * B ≤ C ∧ R ^ 2 * G ^ 2 ≤ A ∧
    Through (mΩ := mΩ) μ W X Y R ∧ Through (mΩ := mΩ) μ (W * e) Y Z G ∧
    Integrable (W * e * Y ^ 2) μ ∧
    (∫ x, W x * (1 - e x) * Y x ^ 2 ∂μ) ≤ ∫ x, W x * μ[Y ^ 2 | m] x ∂μ

theorem Annulus.bound [IsFiniteMeasure μ] (h : Annulus μ W X Z e A C)
    (hw : 0 ≤ᵐ[μ] W) (he : 0 ≤ᵐ[μ] e) (hi : Integrable W μ) :
    (∫ x, W x * X x ^ 2 ∂μ) ≤
      C * (∫ x, W x ∂μ) + A * ∫ x, W x * e x * Z x ^ 2 ∂μ := by
  obtain ⟨Y, m, R, G, κ, B, hm, hf, hb, hy, hc, ha, hr, hg, hei, hmatch⟩ := h
  have hwe : 0 ≤ᵐ[μ] W * e := by
    filter_upwards [hw, he] with x h₁ h₂ using mul_nonneg h₁ h₂
  have h₁ := Through.bound (mΩ := mΩ) hr hw
  have h₂ := Through.bound (mΩ := mΩ) hg hwe
  obtain ⟨_, _, _, hy₂, hiy, _⟩ := hr
  have hstop := hmatch.trans (Floor.weighted (mΩ := mΩ) hf hm hy₂ hb hy hw hi)
  have hsplit (x : Ω) : W x * (1 - e x) * Y x ^ 2 =
      W x * Y x ^ 2 - W x * e x * Y x ^ 2 := by ring
  simp_rw [hsplit] at hstop
  have hsub := integral_sub hiy hei
  simp only [Pi.mul_apply, Pi.pow_apply] at hsub
  rw [hsub] at hstop
  have hsum := (sub_le_iff_le_add.mp hstop).trans (add_le_add le_rfl h₂)
  refine h₁.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg R)).trans ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (integral_nonneg_of_ae hw))
    (mul_le_mul_of_nonneg_right ha (integral_nonneg_of_ae
      (hwe.mono fun _ hx => mul_nonneg hx (sq_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
