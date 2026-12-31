module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Quadratic
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Mixed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrate out one replica before estimating the remote insertion.
Its mean disappears by antisymmetry. In particular, no estimate on the
uncentered far variable divided by the calibration is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

abbrev SampleSpace := SpinConfiguration 2 × SpinConfiguration 2

variable {J : Type} [Fintype J] (ν : Law) (X Y : Reading) (q : J → XY.Charge Site) (a : J → ℝ)

def pull (K : Double) : C(SampleSpace,ℝ) :=
  K.comp ⟨Prod.map (XY.points Site) (XY.points Site),
    (XY.points Site).continuous.prodMap (XY.points Site).continuous⟩

theorem pull_apply (K : Double) (z : SampleSpace) :
    pull K z = K (XY.points Site z.1, XY.points Site z.2) := rfl

def integrand : C(SampleSpace,ℝ) :=
  pull (difference X * (Replica.plus q a * Replica.minus q a))

theorem integrand_apply (z : SampleSpace) :
    integrand X q a z = (X z.1 - X z.2) *
      (pull (Replica.plus q a) z * pull (Replica.minus q a) z) := by
  simp only [integrand,pull_apply,ContinuousMap.mul_apply,difference_apply]

theorem integrand_swap (z : SampleSpace) :
    integrand X q a z.swap = - integrand X q a z := by
  let ξ := XY.points Site z.1
  let η := XY.points Site z.2
  have hp : Replica.plus q a (η,ξ) = Replica.plus q a (ξ,η) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (q j η)]
  have hn : Replica.minus q a (η,ξ) = Replica.minus q a (ξ,η) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [XY.real_div,XY.real_div,mul_comm (XY.re (q j ξ)),mul_comm (XY.im (q j ξ))]
  rw [integrand_apply,integrand_apply]
  change (X z.2 - X z.1) * (Replica.plus q a (η,ξ) * Replica.minus q a (η,ξ)) =
    - ((X z.1 - X z.2) * (Replica.plus q a (ξ,η) * Replica.minus q a (ξ,η)))
  rw [hp,hn,← neg_sub,neg_mul]

/-- The whole product, with its two independent slot sums, is averaged
over the second copy of the full free state. -/
def contraction : Reading :=
  ⟨fun σ => ∫ τ, integrand X q a (σ,τ) ∂ν.toMeasure, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ν.toMeasure)
        (f := fun σ τ => integrand X q a (σ,τ)) (integrand X q a).continuous isCompact_univ⟩

theorem contraction_apply (σ : SpinConfiguration 2) :
    contraction ν X q a σ = ∫ τ, integrand X q a (σ,τ) ∂ν.toMeasure := rfl

theorem contraction_zero : E ν (contraction ν X q a) = 0 := by
  have hi : Integrable (integrand X q a) (ν.toMeasure.prod ν.toMeasure) :=
    (integrand X q a).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs := integral_prod_swap (μ := ν.toMeasure) (ν := ν.toMeasure) (integrand X q a)
  simp_rw [integrand_swap,integral_neg] at hs
  rw [E_apply]
  simp_rw [contraction_apply]
  rw [← integral_prod _ hi]
  linarith only [hs]

theorem second_eq_cov :
    second ν X Y q a = 2 * cov ν (contraction ν X q a) Y := by
  let f (z : SampleSpace) := integrand X q a z * Y z.1
  have hi : Integrable f (ν.toMeasure.prod ν.toMeasure) :=
    ((integrand X q a).continuous.mul (Y.continuous.comp continuous_fst)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he : second ν X Y q a =
      ∫ z, f z + f z.swap ∂ν.toMeasure.prod ν.toMeasure := by
    rw [second,pair_apply]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [f]
    rw [integrand_swap]
    simp only [ContinuousMap.mul_apply,difference_apply,Prod.fst_swap,integrand_apply,pull_apply]
    ring
  have hs : Integrable (fun z => f z.swap) (ν.toMeasure.prod ν.toMeasure) := hi.swap
  rw [he,integral_add hi hs,integral_prod_swap,← two_mul,cov,
    contraction_zero,zero_mul,sub_zero,integral_prod f hi,E_apply]
  simp only [f,integral_mul_const,ContinuousMap.mul_apply,contraction_apply]

theorem second_comm : second ν X Y q a = second ν Y X q a := by
  rw [second,second,mul_comm (difference X)]

theorem contraction_depends {A : Set Site} (hX : DependsOn X A)
    (hq : ∀ j, DependsOn (q j) A) : DependsOn (contraction ν X q a) A := by
  intro σ σ' he
  have h (j : J) : q j (XY.points Site σ) = q j (XY.points Site σ') :=
    hq j fun i hi => congrArg XY.point (he i hi)
  rw [contraction_apply,contraction_apply]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [integrand_apply,pull_apply,hX he,Replica.plus,Replica.minus,
    ContinuousMap.coe_mk,h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous
end
