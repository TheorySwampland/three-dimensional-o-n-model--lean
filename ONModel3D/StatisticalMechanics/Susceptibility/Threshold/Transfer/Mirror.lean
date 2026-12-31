module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Difference

/-! Iterated translation differences in the reflected norm.
The mirror planes used for a word of length k are successive halvings
of the final distance. The initial exponent can be any nonnegative real. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Shell (mirror mirror_nonneg)
open Planar.Scaling.Thermal
open Detect (Row)

variable {β q ζ A : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X : Observable} {s n a : ℕ}

theorem continuous_differences (hX : Continuous X) (I : List (Fin 3)) :
    Continuous (differences I X) := by
  induction I with
  | nil => exact hX
  | cons i I ih => exact (Heated.Rigid.Truncate.Moment.shift_continuous (Planar.Stress.Fixed.Construction.Displacement.step i) ih).sub ih

theorem differences_local (hν : Row β ν) (hX : InBox ν a X) (I : List (Fin 3))
    (hi : a + I.length ≤ s) : InBox ν s (differences I X) := by
  induction I generalizing s with
  | nil => exact hX.enlarge (by simpa using hi)
  | cons i I ih =>
    rw [List.length_cons] at hi
    exact (Detect.Displacement.InBox.difference (ih (s := s-1) (by omega)) hν i).enlarge
      (by omega)

private theorem step_scaled {x Z : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hn : 2 ≤ n)
    (h : ((n/2:ℕ):ℝ)^q * x ≤ Z) :
    (n:ℝ)^(q+1) * (stepCost / ((n-n/2 : ℕ):ℝ) * x) ≤
      (stepCost * 2 * 3^q) * Z := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₁ : (n:ℝ) / ((n-n/2 : ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n-n/2))]
    exact_mod_cast (by omega : n ≤ 2 * (n-n/2))
  have h₂ : (n:ℝ)^q * x ≤ 3^q * Z := by
    have he : (n:ℝ) ≤ 3 * ((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n/2))
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn'.le he hq) hx).trans ?_
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hk := stepCost_pos
  rw [Real.rpow_add hn',Real.rpow_one,mul_assoc (stepCost * 2)]
  refine (le_of_eq ?_).trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hk.le)
    h₂ (by positivity) (by positivity))
  ring

/-- The exponent gains the length of the difference word. The order of the
directions is immaterial to the constant. -/
theorem mirror_order (hζ : 0 ≤ ζ) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n a : ℕ} {X : Observable} {A : ℝ} {I : List (Fin 3)}, 1 ≤ s → a + k ≤ s →
      2^(k+1)*s ≤ n → InBox ν a X → I.length = k →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      (n:ℝ)^(ζ+k) * mirror ν (differences I X) n ≤ C * A := by
  induction k with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro β ν hν s n a X A I hs ha hn hx hi hm
    rw [List.length_eq_zero_iff.mp hi,differences,Nat.cast_zero,add_zero,one_mul]
    exact hm n (by simpa using hn) le_rfl
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    have hk := stepCost_pos
    refine ⟨stepCost * 2 * 3^(ζ+k) * C,by positivity,?_⟩
    intro β ν hν s n a X A I hs ha hn hx hi hm
    cases I with
    | nil => simp at hi
    | cons i I =>
      have hI : I.length = k := Nat.succ.inj hi
      rw [pow_succ' 2 (k+1),mul_assoc] at hn
      have hhalf : 2^(k+1)*s ≤ n/2 := by omega
      have hsl : s ≤ n/2 := (Nat.le_mul_of_pos_left _ (by positivity)).trans hhalf
      have hu := h hν hs (by omega : a+k ≤ s) hhalf hx hI
        (fun r hr hl => hm r hr (by omega))
      have hg := Detect.Displacement.gradient hν
        (differences_local hν hx I (by omega : a + I.length ≤ s)) hsl
        (by omega : n/2 < n) i
      rw [differences,Nat.cast_succ,← add_assoc,mul_assoc _ C]
      exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (n:ℝ)^(ζ+k+1))).trans
        (step_scaled (mirror_nonneg ..) (by positivity) (by omega) hu)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
