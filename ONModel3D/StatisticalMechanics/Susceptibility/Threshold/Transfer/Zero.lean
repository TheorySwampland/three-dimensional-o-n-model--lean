module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Shift
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Result

/-! A bound at one initial wall and the undifferentiated single-mirror
history give the same power at every larger wall, with all finite moment
orders from 128 onwards. No translation differences are needed here. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Scaling.Thermal
open Detect (Row prediction)
open Heated.Rigid.Truncate (high prediction_le_high)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveRead

theorem zero (P : ℕ) (hP : 128 ≤ P) {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n : ℕ} {X : Observable} {A : ℝ}, s₀ ≤ s → 1 ≤ s → s ≤ n → 0 ≤ A →
      Continuous X → DependsOn X (box s : Set Site) →
      (s:ℝ)^ζ * high β P X s ≤ A →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      (n:ℝ)^ζ * high β P X n ≤ C*A := by
  obtain ⟨s₀,C,hC,hc⟩ := Moment.transport P hP hζ hζ'
  obtain ⟨D,hD,hd⟩ := first_exact hζ 0
  simp only [Nat.cast_zero,add_zero] at hd
  refine ⟨s₀,C*max 1 D,mul_pos hC (zero_lt_one.trans_le (le_max_left ..)),?_⟩
  intro β ν hν s n X A h₀ hs hn hA hX hx hi hm
  rw [mul_assoc C]
  have h₁ := (mul_le_mul_of_nonneg_left (prediction_le_high β s (by omega : 0 < P) hX)
    (by positivity : 0 ≤ (s:ℝ)^ζ)).trans hi
  have h₂ : A ≤ max 1 D * A := le_mul_of_one_le_left hA (le_max_left ..)
  refine hc hν s n X _ h₀ hs hn hX hx (hA.trans h₂) (hi.trans h₂) ?_
  intro j hj hj'
  exact (hd hν hs le_rfl hj hA hX hx (I := []) rfl h₁
    (fun i h h' => hm i h (h'.trans hj'))).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hA)

theorem moved_zero (P : ℕ) (hP : 128 ≤ P) {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n : ℕ} {X : Observable} {A : ℝ}, s₀ ≤ s → 1 ≤ s → 2*s ≤ n → 0 ≤ A →
      Continuous X → DependsOn X (box s : Set Site) →
      (s:ℝ)^ζ * high β P X s ≤ A →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      ∀ u ∈ box (n/8), high β P (moveRead u X) n ≤ C*A / (n:ℝ)^ζ := by
  obtain ⟨s₀,C,hC,hc⟩ := zero P hP hζ hζ'
  obtain ⟨s₁,D,hD,hd⟩ := translated hζ 0
  refine ⟨max s₀ s₁,D*C,mul_pos hD hC,?_⟩
  intro β ν hν s n X A h₀ hs hn hA hX hx hi hm u hu
  have hh : s ≤ n/2 := by omega
  have h := hc hν (le_trans (le_max_left ..) h₀) hs hh hA hX hx hi
    (fun j hj hj' => hm j hj (by omega))
  have ht := hd hν (n := n) (A := C*A) (le_trans (le_max_right ..) (h₀.trans hh)) (by omega) le_rfl
    (by omega : 0 < P) hX (hx.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hh)))
  simp only [Nat.cast_zero,add_zero,pow_zero,div_one] at ht
  rw [mul_assoc D]
  exact ht h u hu

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
