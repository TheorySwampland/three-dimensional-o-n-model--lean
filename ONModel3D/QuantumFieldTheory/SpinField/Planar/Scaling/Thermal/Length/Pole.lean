module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! Lower bound at aspect ratio 40 for the original two-ended boxes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire

open Filter NonGaussian
open Stress.Fixed.Construction.WallGate (exteriorPin)

theorem pole (ht : Current.BoundedTwist) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ s : ℕ, 1 ≤ s →
      ∀ᶠ N in atTop, c * Real.exp (-(40 * (s:ℝ)) * m β) ≤ twoEnds (in_band hb).1.le s N := by
  obtain ⟨C,hC,hpin⟩ := exteriorPin ht
  have hl := Pole.loss_pos hC
  refine ⟨(2 * Pole.loss C)⁻¹, by positivity, fun β hb s hs => ?_⟩
  set a := Real.exp (-(40 * (s:ℝ)) * m β)
  have ha : 0 < a := Real.exp_pos _
  by_contra! hbad
  have hu := Pole.necessary hpin hC (in_band hb) hs
    (show 0 < (2 * Pole.loss C)⁻¹ * a by positivity) (hbad.mono fun _ h => h.le)
  rw [show Pole.loss C * ((2 * Pole.loss C)⁻¹ * a) = a/2 by field_simp] at hu
  exact (not_le.mpr (half_lt_self ha)) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire
