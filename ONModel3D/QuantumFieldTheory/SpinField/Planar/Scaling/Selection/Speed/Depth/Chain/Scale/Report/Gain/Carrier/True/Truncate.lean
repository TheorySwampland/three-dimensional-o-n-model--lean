module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.World
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the means of an unbounded function by cutting it at one
height. A small first moment and a bounded high moment give a small
moment of every lower order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)

variable {X : Type} [MeasurableSpace X]
local notation "Ω" => SpinConfiguration 2

theorem mean_distance {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {φ Z : X → ℝ} {B C : ℝ} (hφ : Test φ B) (hZ : Test Z C)
    (h : ∀ x y, |φ x - φ y| ≤ Z x + Z y) :
    |(∫ x, φ x ∂α) - ∫ x, φ x ∂β| ≤ (∫ x, Z x ∂α) + ∫ x, Z x ∂β := by
  have h₁ (y : X) : |(∫ x, φ x ∂α) - φ y| ≤ (∫ x, Z x ∂α) + Z y := by
    have he : (∫ x, φ x ∂α) - φ y = ∫ x, (φ x - φ y) ∂α := by
      rw [integral_sub (hφ.integrable α) (integrable_const _),integral_const,probReal_univ,one_smul]
    have hz : (∫ x, Z x ∂α) + Z y = ∫ x, (Z x + Z y) ∂α := by
      rw [integral_add (hZ.integrable α) (integrable_const _),integral_const,probReal_univ,one_smul]
    rw [he,hz]
    exact (abs_integral_le_integral_abs).trans (integral_mono
      ((hφ.integrable α).sub (integrable_const _)).abs
      ((hZ.integrable α).add (integrable_const _)) fun x => h x y)
  have he : (∫ x, φ x ∂α) - (∫ x, φ x ∂β) = ∫ y, ((∫ x, φ x ∂α) - φ y) ∂β := by
    rw [integral_sub (integrable_const _) (hφ.integrable β),integral_const,probReal_univ,one_smul]
  have hz : (∫ x, Z x ∂α) + (∫ x, Z x ∂β) = ∫ y, ((∫ x, Z x ∂α) + Z y) ∂β := by
    rw [integral_add (integrable_const _) (hZ.integrable β),integral_const,probReal_univ,one_smul]
  rw [he,hz]
  exact (abs_integral_le_integral_abs).trans (integral_mono
    ((integrable_const _).sub (hφ.integrable β)).abs
    ((integrable_const _).add (hZ.integrable β)) h₁)

/-- A comparison for all local tests bounds the change of any local mean. -/
theorem truncate {S : Set Site} {α β : Measure Ω}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] {g : Ω → ℝ} {B z T : ℝ}
    (hg : Test g B) (hs : DependsOn g S) (hT : 0 < T)
    (h : ∀ f : Ω → ℝ, Test f 1 → DependsOn f S →
      |(∫ x, f x ∂α) - ∫ x, f x ∂β| ≤ z) :
    |(∫ x, g x ∂α) - ∫ x, g x ∂β| ≤ T*z + ((∫ x, g x^2 ∂α) + ∫ x, g x^2 ∂β)/T := by
  let u (x : Ω) := max (-T) (min T (g x))
  have hu (x : Ω) : |u x| ≤ T :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hT]) (min_le_left _ _)⟩
  have hum : Measurable u := measurable_const.max (measurable_const.min hg.1)
  have hut : Test u T := ⟨hum,hu⟩
  have hd (x : Ω) : |g x - u x| ≤ g x^2/T := by
    rw [le_div_iff₀ hT]
    rcases lt_or_ge T (g x) with h₁ | h₁
    · have : u x = T := by
        unfold u
        rw [min_eq_left h₁.le,max_eq_right (by linarith only [hT])]
      rw [this,abs_of_pos (by linarith only [h₁])]
      nlinarith only [h₁,hT]
    · rcases lt_or_ge (g x) (-T) with h₂ | h₂
      · have : u x = -T := by
          unfold u
          rw [min_eq_right h₁,max_eq_left h₂.le]
        rw [this,abs_of_neg (by linarith only [h₂])]
        nlinarith only [h₂,hT]
      · have : u x = g x := by
          unfold u
          rw [min_eq_right h₁,max_eq_right h₂]
        rw [this,sub_self,abs_zero,zero_mul]
        exact sq_nonneg _
  have hsq : Test (fun x => g x^2) (B^2) := by
    refine ⟨hg.1.pow_const 2,fun x => ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg.2 x) 2
  have hrest (μ : Measure Ω) [IsProbabilityMeasure μ] :
      |(∫ x, g x ∂μ) - ∫ x, u x ∂μ| ≤ (∫ x, g x^2 ∂μ)/T := by
    rw [← integral_sub (hg.integrable μ) (hut.integrable μ),← integral_div]
    exact (abs_integral_le_integral_abs).trans (integral_mono
      ((hg.integrable μ).sub (hut.integrable μ)).abs ((hsq.integrable μ).div_const T) hd)
  have hcut : |(∫ x, u x ∂α) - ∫ x, u x ∂β| ≤ T*z := by
    have hh := h (fun x => u x/T) ⟨hum.div_const T,fun x => by
      rw [abs_div,abs_of_pos hT,div_le_one hT]
      exact hu x⟩ fun x y hxy => by
        dsimp only [u]
        rw [hs hxy]
    rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos hT,div_le_iff₀ hT] at hh
    exact hh.trans_eq (mul_comm _ _)
  have he : (∫ x, g x ∂α) - (∫ x, g x ∂β) = ((∫ x, u x ∂α) - ∫ x, u x ∂β) +
      (((∫ x, g x ∂α) - ∫ x, u x ∂α) - ((∫ x, g x ∂β) - ∫ x, u x ∂β)) := by ring
  rw [he,add_div]
  exact (abs_add_le _ _).trans (add_le_add hcut ((abs_sub _ _).trans (add_le_add (hrest α) (hrest β))))

/-- A small first moment and one bounded high moment. -/
theorem interpolate {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {k : ℕ} (hk : 0 < k) {M s : ℝ} (hM : 1 ≤ M) (hs : 0 ≤ s) (hi : Integrable f μ)
    (h₁ : (∫ x, |f x| ∂μ) ≤ 6*M*s^(4*k))
    (hj : Integrable (fun x => (1+|f x|)^(4*k)) μ)
    (h₂ : (∫ x, (1+|f x|)^(4*k) ∂μ) ≤ 3^(4*k)*(3*M)) :
    (∫ x, |f x|^(2*k) ∂μ) ≤ (5*9^k*M*s)^(2*k) := by
  have hj' : Integrable (fun x => (1+|f x|)^(2*(2*k))) μ := by
    rwa [show 2*(2*k) = 4*k by ring]
  have h := (moment_small hf (show 0 < 2*k by omega) hj').2
  rw [show 2*(2*k) = 4*k by ring] at h
  have hm : (∫ x, min 1 |f x| ∂μ) ≤ 6*M*s^(4*k) := by
    refine (integral_mono_of_nonneg (.of_forall fun x => le_min zero_le_one (abs_nonneg _)) hi.abs
      (.of_forall fun x => min_le_right _ _)).trans h₁
  refine h.trans ?_
  rw [← Real.sqrt_mul (integral_nonneg fun x => le_min zero_le_one (abs_nonneg _))]
  have h₃ : (∫ x, min 1 |f x| ∂μ)*(∫ x, (1+|f x|)^(4*k) ∂μ) ≤ (5*9^k*M*s^(2*k))^2 := by
    refine (mul_le_mul hm h₂ (integral_nonneg fun x => by positivity) (by positivity)).trans ?_
    have h₄ : (3:ℝ)^(4*k) = (9^k)^2 := by
      rw [← pow_mul,show (9:ℝ) = 3^2 by norm_num,← pow_mul]
      congr 1
      ring
    have h₅ : s^(4*k) = (s^(2*k))^2 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [h₄,h₅]
    calc
      _ = 18*((9^k)^2*M^2*(s^(2*k))^2) := by ring
      _ ≤ 25*((9^k)^2*M^2*(s^(2*k))^2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  refine (Real.sqrt_le_sqrt h₃).trans ?_
  rw [Real.sqrt_sq (by positivity),mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₆ : (1:ℝ) ≤ 5*9^k*M := by
    have : (1:ℝ) ≤ 9^k := one_le_pow₀ (by norm_num)
    nlinarith only [this,hM]
  exact le_self_pow₀ h₆ (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
