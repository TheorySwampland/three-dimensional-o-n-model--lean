module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.First
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic

/-! Small spatial translations of the original observable, followed by
conditioning on the same wall. This order is needed for smoothing. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Stress.Fixed.Construction.Displacement (differences inBox_bounded)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Scaling.Thermal
open Detect (Row prediction)
open Heated.Rigid.Truncate (high high_one high_nonneg prediction_le_high)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveRead

variable {ζ : ℝ}

theorem translated (hζ : 0 ≤ ζ) (m : ℕ) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {n p k : ℕ} {Y : Observable} {A : ℝ}, s₀ ≤ n/2 → 2 ≤ n → k ≤ m → 0 < p →
      Continuous Y → DependsOn Y (box (n/2) : Set Site) →
      ((n/2:ℕ):ℝ)^(ζ+k) * high β p Y (n/2) ≤ A →
      ∀ u ∈ box (n/8), high β p (moveRead u Y) n ≤ C*A / (n:ℝ)^ζ / (n:ℝ)^k := by
  obtain ⟨s₀,D,hD,h⟩ := Moment.shifted
  refine ⟨s₀,3^(ζ+m)*D,by positivity,?_⟩
  intro β ν hν n p k Y A hs hn hk hp hY hy hA u hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx := h hν (n/2) n p Y u hs (by omega) (by omega)
    (Critical.Cut.box_subset (by omega : n/8 ≤ n-n/2) hu) hp hY hy
  have he : (n:ℝ) ≤ 3 * ((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n/2))
  have hq : (n:ℝ)^(ζ+k) ≤ 3^(ζ+m) * ((n/2:ℕ):ℝ)^(ζ+k) := by
    refine (Real.rpow_le_rpow hn'.le he (by positivity : 0 ≤ ζ+k)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (add_le_add le_rfl (Nat.cast_le.mpr hk))) (by positivity)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),mul_assoc,
    mul_comm ((n:ℝ)^k),← Real.rpow_natCast (n:ℝ) k, ← Real.rpow_add hn', mul_comm]
  refine (mul_le_mul hq hx (high_nonneg ..) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hA
    (by positivity : 0 ≤ (3:ℝ)^(ζ+m)*D))
  ring

theorem moved_first (hζ : 0 ≤ ζ) (m : ℕ) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n a P : ℕ} {X : Observable} {A : ℝ}, s₀ ≤ s → 1 ≤ s → a+m ≤ s →
      2*s ≤ n → 0 < P → 0 ≤ A → Continuous X → DependsOn X (box a : Set Site) →
      (∀ I : List (Fin 3), I.length ≤ m → (s:ℝ)^(ζ+I.length) * high β P (differences I X) s ≤ A) →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      ∀ I : List (Fin 3), I.length ≤ m → ∀ u ∈ box (n/8),
        prediction β (moveRead u (differences I X)) n ≤ C*A / (n:ℝ)^ζ / (n:ℝ)^I.length := by
  obtain ⟨D,hD,hd⟩ := first hζ m
  obtain ⟨s₀,C,hC,hc⟩ := translated hζ m
  refine ⟨s₀,C*D,by positivity,?_⟩
  intro β ν hν s n a P X A h₀ hs ha hn hP hA hX hx hi hm I hI u hu
  have hY := continuous_differences hX I
  have hy := differences_local hν (inBox_bounded ν (IsBoundedObservable.of_continuous hX) hx)
    I (by omega : a + I.length ≤ n/2)
  have h₁ := (mul_le_mul_of_nonneg_left (prediction_le_high β s hP hY)
    (by positivity : 0 ≤ (s:ℝ)^(ζ+I.length))).trans (hi I hI)
  have h₂ := hd hν hs ha (by omega : s ≤ n/2) hA hX hx hI h₁ fun h hh h' => hm h hh (by omega)
  rw [← high_one] at h₂
  rw [← high_one, mul_assoc C]
  exact hc hν (by omega : s₀ ≤ n/2) (by omega) hI one_pos hY hy.dependsOn h₂ u hu

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
