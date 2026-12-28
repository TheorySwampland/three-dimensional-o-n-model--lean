module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! A lower bound at aspect ratio 40 for two wired boxes. If the
first harmonic is small, the power bound on higher harmonics controls
the normalization of all the finite stars. Thus the conclusion holds
even without any input on the response to twists. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire

open Filter NonGaussian
open Stress.Fixed.Construction.WallGate (exteriorPin)

namespace Pole

variable {β C : ℝ} {s : ℕ}

theorem lower (hC : 0 < C) (hβ : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s)
    (hp : (∃ᶠ N in atTop, twoEnds hβ.1.le s N ≤ (2 * loss C)⁻¹) → Normalized β s C) :
    ∀ᶠ N in atTop, (2 * loss C)⁻¹ * Real.exp (-(40 * (s:ℝ)) * m β) ≤
      twoEnds hβ.1.le s N := by
  have hl := loss_pos hC
  set a := Real.exp (-(40 * (s:ℝ)) * m β)
  have ha : 0 < a := Real.exp_pos _
  have h₁ : a ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (m_nonneg hβ))
  by_contra! hbad
  have hn := hp (hbad.mono fun _ h =>
    h.le.trans (mul_le_of_le_one_right (by positivity) h₁))
  have hu := necessary hn hC hβ hs (show 0 < (2 * loss C)⁻¹ * a by positivity)
    (hbad.mono fun _ h => h.le)
  rw [show loss C * ((2 * loss C)⁻¹ * a) = a/2 by field_simp] at hu
  exact (not_le.mpr (half_lt_self ha)) hu

/-- Explicit form on the entire positive interval up to the threshold. -/
theorem lower_explicit (hβ : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) :
    ∀ᶠ N in atTop, (2 * loss 2)⁻¹ * Real.exp (-(40 * (s:ℝ)) * m β) ≤
      twoEnds hβ.1.le s N := by
  refine lower (by norm_num) hβ hs fun hu => normalized_of_small hβ.1.le hs ?_
  have hc : (2 * loss 2)⁻¹ ≤ 1/8 := by norm_num [loss, Ring.patches]
  exact hu.mono fun _ h => h.trans hc

end Pole

/-- A uniform constant in the temperature band of `Wire.Input`.
The estimate is eventual in the surrounding volume. -/
theorem pole_unconditional :
    ∃ c : ℝ, 0 < c ∧ ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s : ℕ, 1 ≤ s →
      ∀ᶠ N in atTop, c * Real.exp (-(40 * (s:ℝ)) * m β) ≤ twoEnds (in_band hb).1.le s N :=
  ⟨(2 * Pole.loss 2)⁻¹, inv_pos.mpr (mul_pos (by norm_num) (Pole.loss_pos (by norm_num))),
    fun _ hb _ hs => Pole.lower_explicit (in_band hb) hs⟩

/-- One can alternatively use the exterior pin constant at this step. -/
theorem pole (ht : Current.BoundedTwist) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s : ℕ, 1 ≤ s →
      ∀ᶠ N in atTop, c * Real.exp (-(40 * (s:ℝ)) * m β) ≤ twoEnds (in_band hb).1.le s N := by
  obtain ⟨C,hC,hpin⟩ := exteriorPin ht
  have hl := Pole.loss_pos hC
  exact ⟨(2 * Pole.loss C)⁻¹, by positivity, fun _ hb _ hs =>
    Pole.lower hC (in_band hb) hs fun _ => Pole.normalized_of_pin hpin (in_band hb) hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire
