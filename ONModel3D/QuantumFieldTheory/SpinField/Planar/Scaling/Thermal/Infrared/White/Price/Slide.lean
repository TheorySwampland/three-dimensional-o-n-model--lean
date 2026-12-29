module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Slide
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Slide

/-! A single reflected panel in a free row. Reflection positivity
controls the paired likelihood even when the row varies with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price

open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
open Stress.Fixed.Construction.Displacement.Report.White.Price
open Length.Return (Active)
open MeasureTheory NonGaussian Critical Matrix Gaussian
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection sq_le_of_quadratic)
open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Construction Stress.Fixed.Construction.Displacement

variable {I : Type} [Fintype I] {P U : SpinConfiguration 2 → Table I}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℤ} {A B : Finset Site}
    {M : ℝ} {q : Table I → ℝ}

private theorem panel_pair_bound (hν : Active ν)
    {G : Observable} (hg : IsBoundedObservable G) (a : ℤ) :
    Slide.pair ν 0 a G G ≤ ∫ σ, (G σ)^2 ∂ν.toMeasure := by
  let J := Slide.flip 0 a G
  have hj : IsBoundedObservable J := Slide.bounded_flip hg 0 a
  have he : (∫ σ, J σ * J σ ∂ν.toMeasure) = ∫ σ, G σ * G σ ∂ν.toMeasure :=
    Transfer.invariant ((Normal.axis 0).mirror_preserving hν.regular.reflection (2*a))
      (hg.mul hg).1
  have hi := integral_mono (((hg.mul hj).integrable ν).const_mul 2)
    (((hg.mul hg).integrable ν).add ((hj.mul hj).integrable ν))
    (fun σ => by
      change 2*(G σ * J σ) ≤ G σ * G σ + J σ * J σ
      nlinarith only [sq_nonneg (G σ - J σ)])
  change (∫ σ, 2*(G σ * J σ) ∂ν.toMeasure) ≤
    ∫ σ, G σ * G σ + J σ * J σ ∂ν.toMeasure at hi
  erw [integral_const_mul, integral_add ((hg.mul hg).integrable ν) ((hj.mul hj).integrable ν), he] at hi
  change (∫ σ, G σ * J σ ∂ν.toMeasure) ≤ _
  simp only [sq]
  linarith only [hi]

private theorem panel_point (hν : Active ν)
    (hp : ∀ x ∈ A, x 0 ≤ a) (hu : ∀ x ∈ B, a ≤ x 0)
    (hP : Continuous P) (hU : Continuous U) (hp' : DependsOn P (A : Set Site))
    (hu' : DependsOn U (B : Set Site)) (hq : Gap.Report.Test q M) (z : Table I) :
    (∫ σ, q (z + P σ) * likelihood (U σ) z ∂ν.toMeasure)^2 ≤
      (∫ σ, likelihood (U σ) z * likelihood (U (σ ∘ axisReflection 0 (2*a))) z ∂ν.toMeasure) *
      (∫ σ, q (z + P σ)^2 ∂ν.toMeasure) := by
  let G : Observable := fun σ => q (z + P σ)
  let F : Observable := fun σ => likelihood (U σ) z
  have hg : Slide.Local (Slide.lower 0 a) G := by
    refine ⟨⟨hq.1.comp (measurable_const.add hP.measurable), M, fun σ => hq.2 _⟩,
      (A : Set Site), A.finite_toSet, fun x hx => hp x hx, ?_⟩
    intro σ τ h
    exact congrArg (fun v => q (z + v)) (hp' h)
  have hf : Slide.Local (Slide.upper 0 a) F := by
    have hc : Continuous F := likelihood_continuous.comp (hU.prodMk continuous_const)
    refine ⟨.of_continuous hc, (B : Set Site), B.finite_toSet, fun x hx => hu x hx, ?_⟩
    intro σ τ h
    exact congrArg (fun v => likelihood v z) (hu' h)
  have hr := hν.regular.reflection
  have hv := (Slide.pair_sq_le hr le_rfl hg hf).trans
    (mul_le_mul_of_nonneg_right (panel_pair_bound hν hg.1 a) (hf.nonneg hr le_rfl))
  rw [mul_comm] at hv
  unfold Slide.pair Slide.raw Slide.flip Normal.reflect at hv
  rw [Normal.axis_mirror] at hv
  exact hv

theorem panel_slide (hν : Active ν)
    (hp : ∀ x ∈ A, x 0 ≤ a) (hu : ∀ x ∈ B, a ≤ x 0)
    (hP : Continuous P) (hU : Continuous U) (hp' : DependsOn P (A : Set Site))
    (hu' : DependsOn U (B : Set Site)) (hq : Gap.Report.Test q M) :
    (∫ σ, smooth q (P σ + U σ) ∂ν.toMeasure)^2 ≤
      (∫ σ, Real.exp (U σ ⬝ᵥ U (σ ∘ axisReflection 0 (2*a))) ∂ν.toMeasure) *
      (∫ σ, smooth (fun z => (q z)^2) (P σ) ∂ν.toMeasure) := by
  let f (σ : SpinConfiguration 2) (z : Table I) := q (z + P σ) * likelihood (U σ) z
  let g (σ : SpinConfiguration 2) (z : Table I) :=
    likelihood (U σ) z * likelihood (U (σ ∘ axisReflection 0 (2*a))) z
  let h (σ : SpinConfiguration 2) (z : Table I) := q (z + P σ)^2
  have hq' : Gap.Report.Test (fun p : SpinConfiguration 2 × Table I => q (p.2 + P p.1)) M :=
    hq.comp (measurable_snd.add (hP.measurable.comp measurable_fst))
  have hf : Integrable (Function.uncurry f) (ν.toMeasure.prod (Gaussian.law I)) :=
    (integral_observation ν.toMeasure hU.measurable).bdd_mul hq'.1.aestronglyMeasurable
      (c := M) (.of_forall fun p => (Real.norm_eq_abs _).le.trans (hq'.2 p))
  have hg : Integrable (Function.uncurry g) (ν.toMeasure.prod (Gaussian.law I)) := mirrored ν a hU
  have hh : Integrable (Function.uncurry h) (ν.toMeasure.prod (Gaussian.law I)) :=
    (Flow.square hq').integrable _
  have hcs := integrate_square hf.integral_prod_right hg.integral_prod_right hh.integral_prod_right
    (fun _ => integral_nonneg fun _ => (mul_pos (likelihood_pos _ _) (likelihood_pos _ _)).le)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (panel_point hν hp hu hP hU hp' hu' hq)
  change (∫ z, ∫ σ, f σ z ∂ν.toMeasure ∂Gaussian.law I)^2 ≤
    (∫ z, ∫ σ, g σ z ∂ν.toMeasure ∂Gaussian.law I) *
    (∫ z, ∫ σ, h σ z ∂ν.toMeasure ∂Gaussian.law I) at hcs
  rw [← integral_integral_swap hf, ← integral_integral_swap hg, ← integral_integral_swap hh] at hcs
  have hf' (σ : SpinConfiguration 2) :
      (∫ z, f σ z ∂Gaussian.law I) = smooth q (P σ + U σ) := weighted_read hq _ _
  have hg' (σ : SpinConfiguration 2) :
      (∫ z, g σ z ∂Gaussian.law I) = Real.exp (U σ ⬝ᵥ U (σ ∘ axisReflection 0 (2*a))) :=
    likelihood_overlap _ _
  simp only [hf',hg'] at hcs
  exact hcs


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price
end
