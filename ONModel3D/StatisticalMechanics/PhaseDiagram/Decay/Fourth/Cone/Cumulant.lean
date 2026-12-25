module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Cumulant

/-! The sixth cumulant along a causal direction, summable/average.md, (2), before
the separation of the mixed terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric rotate spinSymmetric_of_isotropic)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F f g : Site →₀ ℝ}

theorem cumulant_six {m : ℕ → ℝ} (hm : HasSplitApproximation m) :
    cumulant m 6 = m 6 - 15 * m 4 * m 2 + 30 * m 2 ^ 3 := by
  have h3 : powerSum (momentCoeff m) 3 = -(m 4 - 3 * m 2 ^ 2) / 6 := by
    have := hm.cumulant_four
    rw [cumulant] at this
    norm_num [Nat.factorial] at this
    linarith
  rw [cumulant,powerSum_eq]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hm.powerSum_odd_order 0,
    hm.powerSum_odd_order 1,hm.powerSum_odd_order 2,hm.powerSum_one,h3]
  norm_num [momentCoeff,Nat.factorial]
  ring

/-- The moments of the complex window `f + I g` in two components. -/
def moment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f g : Site →₀ ℝ)
    (n : ℕ) : ℝ := ∫ σ, (((field i f σ : ℂ) + Complex.I * (field j g σ : ℂ)) ^ n).re ∂ν.toMeasure

theorem line_eq (f g : Site →₀ ℝ) (σ : SpinConfiguration N) :
    line i j f g σ = -Complex.I * ((field i f σ : ℂ) + Complex.I * (field j g σ : ℂ)) := by
  rw [line]
  linear_combination (field j g σ : ℂ) * Complex.I_sq

theorem moment_split (h : BoundaryState β ν) (hij : i ≠ j) (hg : ∀ x, |g x| ≤ f x) :
    HasSplitApproximation (moment i j ν f g) := by
  have hs : IsSpinSymmetric ν := spinSymmetric_of_isotropic h.isotropic
  have hodd (k : ℕ) : moment i j ν f g (2*k+1) = 0 := by
    have hc : Continuous fun σ : SpinConfiguration N =>
        (((field i f σ : ℂ) + Complex.I * (field j g σ : ℂ)) ^ (2*k+1)).re :=
      Complex.continuous_re.comp (((Complex.continuous_ofReal.comp (continuous_field i f)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_field j g)))).pow _)
    refine odd_zero hs hc fun σ => ?_
    have he : ((field i f (rotate (LinearIsometryEquiv.neg ℝ) σ) : ℂ) +
        Complex.I * (field j g (rotate (LinearIsometryEquiv.neg ℝ) σ) : ℂ)) =
        -((field i f σ : ℂ) + Complex.I * (field j g σ : ℂ)) := by
      have := line_neg i j f g σ
      rw [line_eq,line_eq,← mul_neg] at this
      exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) this
    rw [he,Odd.neg_pow ⟨k,rfl⟩,Complex.neg_re]
  refine ⟨hodd,?_⟩
  convert line_mem h hij hg using 1
  funext n
  rw [charCoeff,momentCoeff,← mul_div_assoc]
  congr 1
  simp only [line_eq,mul_pow]
  rcases Nat.even_or_odd' n with ⟨k,rfl | rfl⟩
  · have hp : (-Complex.I)^(2*k) = (((-1)^k : ℝ) : ℂ) := by
      rw [pow_mul,neg_sq,Complex.I_sq]
      push_cast
      rfl
    simp only [hp,Complex.ofReal_re,Complex.re_ofReal_mul,integral_const_mul,moment]
  · rw [hodd,mul_zero]
    have hc : Continuous fun σ : SpinConfiguration N => (line i j f g σ ^ (2*k+1)).re :=
      Complex.continuous_re.comp ((continuous_line i j f g).pow _)
    simp only [← mul_pow,← line_eq]
    exact (odd_zero hs hc fun σ => by rw [line_neg,Odd.neg_pow ⟨k,rfl⟩,Complex.neg_re]).symm

/-- The mixed moment of two components. -/
def mixed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (f g : Site →₀ ℝ)
    (a b : ℕ) : ℝ := average ν (leg i f ^ a * leg j g ^ b)

theorem moment_two (f g : Site →₀ ℝ) :
    moment i j ν f g 2 = mixed i j ν f g 2 0 - mixed i j ν f g 0 2 := by
  rw [mixed,mixed,← map_sub,average_apply,moment]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [pow_succ]

theorem moment_four (f g : Site →₀ ℝ) : moment i j ν f g 4 =
    mixed i j ν f g 4 0 - 6 * mixed i j ν f g 2 2 + mixed i j ν f g 0 4 := by
  simp only [mixed]
  rw [← smul_eq_mul (6:ℝ),← map_smul,← map_sub,← map_add,average_apply,moment]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [pow_succ]
  ring

theorem moment_six (f g : Site →₀ ℝ) : moment i j ν f g 6 =
    mixed i j ν f g 6 0 - 15 * mixed i j ν f g 4 2 + 15 * mixed i j ν f g 2 4 -
      mixed i j ν f g 0 6 := by
  simp only [mixed]
  rw [← smul_eq_mul (15:ℝ),← smul_eq_mul (15:ℝ),← map_smul,← map_smul,← map_sub,← map_add,
    ← map_sub,average_apply,moment]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [pow_succ]
  ring

theorem mixed_two (f g : Site →₀ ℝ) : mixed i j ν f g 2 0 = green i ν f f := by
  rw [mixed,pow_zero,mul_one,sq,green_average]

section
variable (h : BoundaryState β ν) (hij : i ≠ j)
include h hij

theorem mixed_other (f g : Site →₀ ℝ) : mixed i j ν f g 0 2 = green i ν g g := by
  rw [mixed,pow_zero,one_mul,sq,two_eq (spinSymmetric_of_isotropic h.isotropic) hij]

/-- The fourth cumulant is controlled by the deficit. -/
theorem fourth_abs (hg : ∀ x, |g x| ≤ f x) (hf : ∀ x, f x ≤ F x) :
    -cumulant (moment i j ν f g) 4 ≤ 24 * form i j ν F F F F := by
  have hs : IsSpinSymmetric ν := spinSymmetric_of_isotropic h.isotropic
  have h1 : Below F f := fun x => by rw [abs_of_nonneg ((abs_nonneg _).trans (hg x))]; exact hf x
  have h2 : Below F g := fun x => (hg x).trans (hf x)
  rw [(moment_split h hij hg).cumulant_four,moment_two,moment_four,mixed_two,mixed_other h hij]
  have e1 : mixed i j ν f g 4 0 = 3 * (green i ν f f ^ 2 - form i j ν f f f f) := by
    rw [form_same hij hs,mixed,show leg i f ^ 4 * leg j g ^ 0 =
      leg i f * leg i f * (leg i f * leg i f) by ring]
    ring
  have e2 : mixed i j ν f g 0 4 = 3 * (green i ν g g ^ 2 - form i j ν g g g g) := by
    rw [form_same hij hs,mixed,show leg i f ^ 0 * leg j g ^ 4 =
      leg j g * leg j g * (leg j g * leg j g) by ring,four_other hs hij]
    ring
  have e3 : mixed i j ν f g 2 2 = green i ν f f * green i ν g g - cross i j ν f f g g := by
    rw [cross_average,mixed,show leg i f ^ 2 * leg j g ^ 2 =
      leg i f * leg i f * (leg j g * leg j g) by ring]
    ring
  rw [e1,e2,e3]
  have b1 := abs_le.mp (form_abs h hij h1 h1 h1 h1)
  have b2 := abs_le.mp (form_abs h hij h2 h2 h2 h2)
  have b3 := abs_le.mp (cross_abs h hij h1 h1 h2 h2)
  nlinarith [b1.2,b2.2,b3.1]

/-- The sixth cumulant along a causal direction. -/
theorem sixth_abs (hg : ∀ x, |g x| ≤ f x) (hf : ∀ x, f x ≤ F x) :
    |moment i j ν f g 6 - 15 * moment i j ν f g 4 * moment i j ν f g 2 +
      30 * moment i j ν f g 2 ^ 3| ≤ 960 * (green i ν F F * form i j ν F F F F) := by
  have hm := moment_split h hij hg
  have hF : 0 ≤ F := fun x => ((abs_nonneg _).trans (hg x)).trans (hf x)
  have h4 := fourth_abs h hij hg hf
  have hb := hm.cumulant_bound (k := 3) (by norm_num)
  have hn : 0 ≤ -cumulant (moment i j ν f g) 4 / 12 :=
    div_nonneg (neg_nonneg.mpr hm.cumulant_four_nonpos) (by norm_num)
  have hG := green_nonneg h hij hF hF
  have hD := form_nonneg h hij F hF hF
  have hq := form_le_square h hij F
  rw [← cumulant_six hm]
  refine hb.trans ?_
  rw [Real.rpow_div_two_eq_sqrt _ hn,Real.rpow_natCast,pow_succ,Real.sq_sqrt hn]
  have h5 : √(-cumulant (moment i j ν f g) 4 / 12) ≤ 2 * green i ν F F :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h6 : -cumulant (moment i j ν f g) 4 / 12 ≤ 2 * form i j ν F F F F := by linarith
  calc _ ≤ ((2*3).factorial : ℝ) / (3:ℕ) * ((2 * form i j ν F F F F) * (2 * green i ν F F)) := by
        gcongr
    _ = _ := by
        norm_num [Nat.factorial]
        ring

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
