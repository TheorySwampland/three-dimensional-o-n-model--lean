module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Weighted

/-! A first-moment transfer with the actual radial envelope, starting
from a first moment alone. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Scaling.Thermal.Detect (Row prediction prediction_nonneg)

theorem first_weighted {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n : ℕ} {X : Observable} {M : ℝ} {w : ℕ → ℝ}, 1 ≤ s → s ≤ n →
      Continuous X → DependsOn X (box s : Set Site) →
      (∀ l : ℕ, s ≤ l → l ≤ n → w l ≤ M * ((n:ℝ)/l)^ζ * w n) →
      prediction β X s ≤ w s →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → mirror ν X h ≤ w h) →
      prediction β X n ≤ C*M*w n := by
  obtain ⟨C,hC,hc⟩ := first_exact hζ 0
  simp only [Nat.cast_zero,add_zero] at hc
  refine ⟨C,hC,?_⟩
  intro β ν hν s n X M w hs hn hX hx hw hi hm
  have hn' := hs.trans hn
  have ht := (rescale hs hn').mp (hi.trans (hw s le_rfl hn))
  have hA := (mul_nonneg (by positivity : 0 ≤ (s:ℝ)^ζ) (prediction_nonneg ..)).trans ht
  have h := hc hν hs le_rfl hn hA hX hx (I := []) rfl ht fun l hl hl' =>
    (rescale (by omega) hn').mp ((hm l hl hl').trans (hw l (by omega) hl'))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn') ζ)
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
