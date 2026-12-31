module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Zero
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Wall

/-! Envelopes need only have a one-sided relative power bound. The
initial high moment and the mirror estimates are paid for in their
own units. The output is measured in the unit of the final wall. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Scaling.Thermal
open Detect (Row)
open Heated.Rigid.Truncate (high high_nonneg)

variable {s n : ℕ} {ζ x M B : ℝ}

theorem rescale (hs : 1 ≤ s) (hn : 1 ≤ n) :
    x ≤ M * ((n:ℝ)/s)^ζ * B ↔ (s:ℝ)^ζ * x ≤ (n:ℝ)^ζ * (M*B) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast hs
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.div_rpow hq.le hp.le, ← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  rw [mul_comm x,mul_comm M,mul_assoc]

/-- In the absence of differences there is no loss in the order of
the moment. A smaller order follows by the probability norm inequality. -/
theorem zero_of_le (P p : ℕ) (hP : 128 ≤ P) (hp : 0 < p) (hle : p ≤ P)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n : ℕ} {X : Observable} {A : ℝ}, s₀ ≤ s → 1 ≤ s → s ≤ n → 0 ≤ A →
      Continuous X → DependsOn X (box s : Set Site) →
      (s:ℝ)^ζ * high β P X s ≤ A →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      (n:ℝ)^ζ * high β p X n ≤ C*A := by
  obtain ⟨s₀,C,hC,hc⟩ := zero P hP hζ hζ'
  refine ⟨s₀,C,hC,?_⟩
  intro β ν hν s n X A h₀ hs hn hA hX hx hi hm
  exact (mul_le_mul_of_nonneg_left (Smooth.high_mono hp hle hX)
    (by positivity : 0 ≤ (n:ℝ)^ζ)).trans (hc hν h₀ hs hn hA hX hx hi hm)

theorem weighted (P p : ℕ) (hP : 128 ≤ P) (hp : 0 < p) (hle : p ≤ P)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n : ℕ} {X : Observable} {M : ℝ} {w : ℕ → ℝ}, s₀ ≤ s → 1 ≤ s → s ≤ n →
      Continuous X → DependsOn X (box s : Set Site) →
      (∀ l : ℕ, s ≤ l → l ≤ n → w l ≤ M * ((n:ℝ)/l)^ζ * w n) →
      high β P X s ≤ w s →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → mirror ν X h ≤ w h) →
      high β p X n ≤ C*M*w n := by
  obtain ⟨s₀,C,hC,hc⟩ := zero_of_le P p hP hp hle hζ hζ'
  refine ⟨s₀,C,hC,?_⟩
  intro β ν hν s n X M w h₀ hs hn hX hx hw hi hm
  have hn' := hs.trans hn
  have ht := (rescale hs hn').mp (hi.trans (hw s le_rfl hn))
  have hA := (mul_nonneg (by positivity : 0 ≤ (s:ℝ)^ζ) (high_nonneg ..)).trans ht
  have h := hc hν h₀ hs hn hA hX hx ht fun l hl hl' => (rescale (by omega) hn').mp
    ((hm l hl hl').trans (hw l (by omega) hl'))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn') ζ)
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
