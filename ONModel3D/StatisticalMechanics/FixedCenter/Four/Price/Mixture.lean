module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Project
import Mathlib.Tactic

/-! The unnormalized density of a signed observable on a finite Gaussian record.
The formulas include the empty record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {F G : Ω → ℝ} {B C D L p h t : ℝ}

def mix (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) (F : Ω → ℝ) (x : S → ℝ) :=
  ∫ ω, phi S (Y ω) x * F ω ∂ν

theorem mix_nonneg (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) (hF : ∀ ω, 0 ≤ F ω)
    (x : S → ℝ) : 0 ≤ mix S ν Y F x :=
  integral_nonneg (fun ω => mul_nonneg (phi_nonneg _ _ _) (hF ω))

theorem mix_density (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) :
    mix S ν Y (fun _ => 1) = density S ν Y := by
  ext x
  simp only [mix, mul_one, density]

variable [Fintype T]

theorem continuous_mix (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν) :
    Continuous (mix S ν Y F) := by
  let d := Five.Heat.pdf (ι := S) 1 0 0
  refine continuous_of_dominated (bound := fun ω => d * ‖F ω‖)
    (fun x => (((continuous_phi S).measurable.comp
      (hY.prodMk (measurable_const (a := x)))).aestronglyMeasurable.mul hF.aestronglyMeasurable))
    (fun x => ae_of_all _ fun ω => ?_) (hF.norm.const_mul d)
    (ae_of_all _ fun ω => (continuous_phi_right S (Y ω)).mul continuous_const)
  rw [norm_mul, Real.norm_of_nonneg (phi_nonneg _ _ _), phi_pdf]
  exact mul_le_mul_of_nonneg_right (Five.Heat.pdf_le _ _ _) (norm_nonneg _)

theorem integrable_weight (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν)
    (x : S → ℝ) : Integrable (fun ω => phi S (Y ω) x * F ω) ν := by
  refine hF.bdd_mul (c := Five.Heat.pdf (ι := S) 1 0 0)
    (((continuous_phi S).measurable.comp
      (hY.prodMk (measurable_const (a := x)))).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (phi_nonneg _ _ _), phi_pdf]
  exact Five.Heat.pdf_le _ _ _

theorem joint (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν) :
    Integrable (fun u : Ω × (S → ℝ) => phi S (Y u.1) u.2 * F u.1) (ν.prod volume) := by
  have hy : Measurable (fun u : Ω × (S → ℝ) => (Y u.1, u.2)) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  have hm := (continuous_phi S).measurable.comp hy
  simp only [Function.comp_def, Function.uncurry] at hm
  have hf : AEStronglyMeasurable (fun u : Ω × (S → ℝ) => F u.1) (ν.prod volume) :=
    hF.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff (hm.aestronglyMeasurable.mul hf)).mpr
    ⟨ae_of_all _ fun ω => (integrable_phi S (Y ω)).mul_const (F ω), ?_⟩
  simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (phi_nonneg _ _ _), integral_mul_const,
    integral_phi, one_mul]
  exact hF.norm

variable [SFinite ν]

theorem integrable_mix (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν) :
    Integrable (mix S ν Y F) :=
  (joint S hY hF).integral_prod_right

theorem integral_mix (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν) :
    ∫ x, mix S ν Y F x = ∫ ω, F ω ∂ν := by
  unfold mix
  rw [← integral_integral_swap (f := fun ω x => phi S (Y ω) x * F ω) (joint S hY hF)]
  simp only [integral_mul_const, integral_phi, one_mul]

theorem integral_mix_mul (S : Finset T) (hY : Measurable Y) (hF : Integrable F ν)
    {f : (S → ℝ) → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, mix S ν Y F x * f x) = ∫ ω, (∫ x, phi S (Y ω) x * f x) * F ω ∂ν := by
  have hu := (joint S hY hF).mul_bdd (c := B)
    (hf.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun u => by simpa only [Function.comp_apply, Real.norm_eq_abs] using hb u.2)
  simp only [mix, ← integral_mul_const]
  rw [← integral_integral_swap (f := fun ω x => phi S (Y ω) x * F ω * f x) hu]
  simp only [mul_right_comm _ (F _)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
