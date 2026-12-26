module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Mixture
import Mathlib.Tactic

/-! Fubini for an unbounded record weight with bounded channel integral.
Weights and signed observations need no common exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {F G : Ω → ℝ} {B C D L p h t : ℝ}

/-- A nonnegative weight with a uniform first moment in the conditional channel. -/
structure Test (S : Finset T) (Y : Ω → T → ℝ) (C : ℝ) (f : (S → ℝ) → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integrable : ∀ σ, Integrable (fun x => phi S (Y σ) x * f x)
  bound : ∀ σ, (∫ x, phi S (Y σ) x * f x) ≤ C

variable {f : (S → ℝ) → ℝ}

omit [MeasurableSpace Ω] in
theorem Test.project (hf : Test S Y C f) (h : S ⊆ R) :
    Test R Y C (fun x => f (Noise.project h x)) := by
  have hp (σ : Ω) := projected h (Y σ) (hf.integrable σ)
  exact ⟨hf.measurable.comp (preserving_project h (0 : T → ℝ)).measurable,
    fun _ => hf.nonneg _, fun σ => (hp σ).1, fun σ => (hp σ).2.trans_le (hf.bound σ)⟩

omit [MeasurableSpace Ω] in
theorem Test.of_le (hf : Test S Y C f) {g : (S → ℝ) → ℝ} (hg : Measurable g)
    (h₀ : ∀ x, 0 ≤ g x) (h₁ : ∀ x, g x ≤ f x) : Test S Y C g := by
  have hi (σ : Ω) : Integrable (fun x => phi S (Y σ) x * g x) := by
    refine (hf.integrable σ).mono' (((continuous_phi_right _ _).measurable.mul hg).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg _ _ _) (h₀ x))]
    exact mul_le_mul_of_nonneg_left (h₁ x) (phi_nonneg _ _ _)
  exact ⟨hg,h₀,hi,fun σ => (integral_mono (hi σ) (hf.integrable σ) (fun x =>
    mul_le_mul_of_nonneg_left (h₁ x) (phi_nonneg _ _ _))).trans (hf.bound σ)⟩

variable [Fintype T]

theorem Test.joint (hf : Test S Y C f) (hY : Measurable Y) (hF : Integrable F ν) :
    Integrable (fun u : Ω × (S → ℝ) => phi S (Y u.1) u.2 * f u.2 * F u.1) (ν.prod volume) := by
  have hy : Measurable (fun u : Ω × (S → ℝ) => (Y u.1,u.2)) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  have hm := ((continuous_phi S).measurable.comp hy).mul (hf.measurable.comp measurable_snd)
  simp only [Function.comp_def, Function.uncurry] at hm
  have h₁ : AEStronglyMeasurable
      (fun u : Ω × (S → ℝ) => phi S (Y u.1) u.2 * f u.2 * F u.1) (ν.prod volume) :=
    hm.aestronglyMeasurable.mul hF.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff h₁).mpr
    ⟨ae_of_all _ fun σ => (hf.integrable σ).mul_const (F σ), ?_⟩
  refine (hF.norm.const_mul C).mono' h₁.norm.integral_prod_right' (ae_of_all _ fun σ => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul,Real.norm_of_nonneg (phi_nonneg _ _ _),
    Real.norm_of_nonneg (hf.nonneg _),integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hf.bound σ) (norm_nonneg _)

variable [SFinite ν]

theorem Test.integrable_mix (hf : Test S Y C f) (hY : Measurable Y) (hF : Integrable F ν) :
    Integrable (fun x => f x * mix S ν Y F x) := by
  have hj := (hf.joint hY hF).integral_prod_right
  refine hj.congr (ae_of_all _ fun x => ?_)
  dsimp only [mix]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

theorem Test.integral_mix (hf : Test S Y C f) (hY : Measurable Y) (hF : Integrable F ν) :
    (∫ x, f x * mix S ν Y F x) =
      ∫ ω, (∫ x, phi S (Y ω) x * f x) * F ω ∂ν := by
  simp only [mix, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (f := fun ω x => phi S (Y ω) x * f x * F ω) (hf.joint hY hF)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    integral_congr_ae (ae_of_all _ fun ω => by ring))

theorem Test.integral_mix_le (hf : Test S Y C f) (hY : Measurable Y)
    (hF : Integrable F ν) (h₀ : ∀ ω, 0 ≤ F ω) :
    (∫ x, f x * mix S ν Y F x) ≤ C * ∫ ω, F ω ∂ν := by
  rw [hf.integral_mix hY hF, ← integral_const_mul]
  have hu := (hf.joint hY hF).integral_prod_left
  simp only [integral_mul_const] at hu
  exact integral_mono hu (hF.const_mul _) fun ω => mul_le_mul_of_nonneg_right (hf.bound ω) (h₀ ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
