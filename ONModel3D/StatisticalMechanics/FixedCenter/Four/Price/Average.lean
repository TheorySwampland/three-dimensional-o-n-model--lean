module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Functional
import Mathlib.Tactic

/-! Jensen's inequality applied before normalizing the record density. The
supporting form at each noisy record handles zero denominators as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

variable [Fintype T]

theorem mix_add (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν)
    (hG : Integrable G ν) (x : S → ℝ) :
    mix S ν Y (fun ω => F ω + G ω) x = mix S ν Y F x + mix S ν Y G x := by
  simp only [mix,mul_add]
  exact integral_add (integrable_weight S hY hF x) (integrable_weight S hY hG x)

theorem mix_sub (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν)
    (hG : Integrable G ν) (x : S → ℝ) :
    mix S ν Y (fun ω => F ω - G ω) x = mix S ν Y F x - mix S ν Y G x := by
  simp only [mix,mul_sub]
  exact integral_sub (integrable_weight S hY hF x) (integrable_weight S hY hG x)

omit [Fintype T] in
theorem mix_const_mul (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ)
    (F : Ω → ℝ) (c : ℝ) (x : S → ℝ) :
    mix S ν Y (fun ω => c * F ω) x = c * mix S ν Y F x := by
  simp only [mix,mul_left_comm _ c,integral_const_mul]

theorem integrable_J {X : Type*} [MeasurableSpace X] {μ : Measure X} {b y : X → ℝ}
    (ht : 0 < t) (hb : Measurable b) (hy : Measurable y) (hi : Integrable y μ)
    (h₀ : ∀ x, 0 ≤ b x) (h₁ : ∀ x, 0 ≤ y x) : Integrable (fun x => J t (b x) (y x)) μ := by
  refine (hi.div_const t).mono'
    (((hy.pow_const 2).div (hb.add (hy.const_mul t))).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (J_nonneg ht (h₀ x) (h₁ x))]
  exact J_le ht (h₀ x) (h₁ x)

theorem J_mix_le (S : Finset T) (hY : Measurable Y) (ht : 0 < t)
    (hB : Integrable B ν) (hF : Integrable F ν) (h₀ : ∀ σ, 0 ≤ B σ)
    (h₁ : ∀ σ, 0 ≤ F σ) (x : S → ℝ) (hi : Integrable (fun σ => J t (B σ) (F σ)) ν) :
    J t (mix S ν Y B x) (mix S ν Y F x) ≤ mix S ν Y (fun σ => J t (B σ) (F σ)) x := by
  let w := mix S ν Y F x / (mix S ν Y B x + t*mix S ν Y F x)
  let U (σ) := 2*w*F σ - w^2*(B σ + t*F σ)
  have ha := hF.const_mul (2*w)
  have hb := hB.add (hF.const_mul t)
  have he : J t (mix S ν Y B x) (mix S ν Y F x) = mix S ν Y U x := by
    rw [support_eq]
    unfold U
    erw [mix_sub _ hY ha (hb.const_mul _), mix_const_mul, mix_const_mul,
      mix_add _ hY hB (hF.const_mul _), mix_const_mul]
  rw [he]
  exact integral_mono (integrable_weight S hY (ha.sub (hb.const_mul _)) x)
    (integrable_weight S hY hi x) (fun σ =>
      mul_le_mul_of_nonneg_left (support_le ht (h₀ σ) (h₁ σ) w) (phi_nonneg _ _ _))

variable [SFinite ν]

theorem integrable_J_mix (S : Finset T) (hY : Measurable Y) (ht : 0 < t)
    (hB : Integrable B ν) (hF : Integrable F ν) (h₀ : ∀ σ, 0 ≤ B σ)
    (h₁ : ∀ x, 0 ≤ mix S ν Y F x) :
    Integrable (fun x => J t (mix S ν Y B x) (mix S ν Y F x)) :=
  integrable_J ht (continuous_mix S hY hB).measurable (continuous_mix S hY hF).measurable
    (integrable_mix S hY hF) (mix_nonneg _ _ _ h₀) h₁

theorem integral_J_mix_le (S : Finset T) (hY : Measurable Y) (ht : 0 < t)
    (hB : Integrable B ν) (hF : Integrable F ν) (h₀ : ∀ σ, 0 ≤ B σ)
    (h₁ : ∀ σ, 0 ≤ F σ) (hi : Integrable (fun σ => J t (B σ) (F σ)) ν) :
    (∫ x, J t (mix S ν Y B x) (mix S ν Y F x)) ≤ ∫ σ, J t (B σ) (F σ) ∂ν :=
  (integral_mono (integrable_J_mix S hY ht hB hF h₀ (mix_nonneg _ _ _ h₁))
    (integrable_mix S hY hi) fun x => J_mix_le S hY ht hB hF h₀ h₁ x hi).trans_eq
      (integral_mix S hY hi)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
