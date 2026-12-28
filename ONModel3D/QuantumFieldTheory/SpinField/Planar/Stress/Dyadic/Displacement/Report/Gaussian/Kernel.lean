module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Rotation
public import Mathlib.MeasureTheory.Integral.Prod
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-!
# Integrating against correlated white tables
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

variable {f g : Table I → ℝ} {A B : ℝ}

omit [Fintype I] in
theorem measurable_mix (a b : ℝ) :
    Measurable (fun p : Table I × Table I => mix a b p.1 p.2) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))

omit [Fintype I] in
theorem measurable_right (a b : ℝ) (x : Table I) :
    Measurable (mix a b x) :=
  (measurable_mix a b).comp (measurable_const.prodMk measurable_id)

theorem rotate (hb : 0 ≤ b) (h : a^2+b^2 = 1) (hf : Test f A) :
    (∫ x, ∫ y, f (mix a b x y) ∂law I ∂law I) = ∫ x, f x ∂law I := by
  have hp := mix_preserving I hb h
  have hi := (hf.comp hp.measurable).integrable ((law I).prod (law I))
  have he := integral_map hp.aemeasurable hf.1.aestronglyMeasurable
  rw [hp.map_eq] at he
  exact (integral_prod _ hi).symm.trans he.symm

def kernel (a b : ℝ) (f : Table I → ℝ) (x : Table I) : ℝ :=
  ∫ y, f (mix a b x y) ∂law I

theorem kernel_test (a b : ℝ) (hf : Test f A) : Test (kernel a b f) A := by
  have hm := hf.comp (measurable_mix a b)
  exact ⟨(hm.1.stronglyMeasurable.integral_prod_right' (ν := law I)).measurable,
    fun x => (hf.comp (measurable_right a b x)).mean (law I)⟩

theorem symmetric (hb : 0 ≤ b) (h : a^2+b^2 = 1) (hf : Test f A) (hg : Test g B) :
    (∫ x, f x * kernel a b g x ∂law I) = ∫ x, kernel a b f x * g x ∂law I := by
  let p := (law I).prod (law I)
  let F (z : Table I × Table I) := f z.1 * g (mix a b z.1 z.2)
  have hF : Test F (A*B) := (hf.comp measurable_fst).mul (hg.comp (measurable_mix a b))
  have hp := preserving I hb h
  have he := integral_map hp.aemeasurable hF.1.aestronglyMeasurable
  rw [hp.map_eq] at he
  have hpair := (integral_prod _ (hF.integrable p)).symm.trans
    (he.trans (integral_prod _ ((hF.comp hp.measurable).integrable p)))
  simp only [F, mix_twice h] at hpair
  change (∫ x, ∫ y, f x * g (mix a b x y) ∂law I ∂law I) =
    ∫ x, ∫ y, f (mix a b x y) * g x ∂law I ∂law I at hpair
  simpa only [kernel,integral_const_mul,integral_mul_const] using hpair

theorem contract (hb : 0 ≤ b) (h : a^2+b^2 = 1) (hf : Test f A) :
    Flow.energy (law I) (kernel a b f) ≤ Flow.energy (law I) f := by
  have hg := Flow.square hf
  refine (integral_mono ((Flow.square (kernel_test a b hf)).integrable (law I))
    ((kernel_test a b hg).integrable (law I)) ?_).trans_eq (rotate hb h hg)
  intro x
  have hq := hf.comp (measurable_right a b x)
  exact StatisticalMechanics.Stiffness.Stem.sq_integral_le (MemLp.of_bound
    hq.1.aestronglyMeasurable A (.of_forall fun y => (Real.norm_eq_abs _).le.trans (hq.2 y)))

theorem kernel_sub (a b : ℝ) (hf : Test f A) (hg : Test g B) :
    kernel a b (f-g) = kernel a b f - kernel a b g := by
  funext x
  exact integral_sub ((hf.comp (measurable_right a b x)).integrable (law I))
    ((hg.comp (measurable_right a b x)).integrable (law I))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
