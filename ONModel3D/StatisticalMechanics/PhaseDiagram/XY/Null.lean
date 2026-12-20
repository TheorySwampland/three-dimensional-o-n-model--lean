module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
import Mathlib.MeasureTheory.Group.Measure

/-! Nondegeneracy of planar angles under every Gibbs law. A single
resampling excludes any prescribed square of a spin depending only on
the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem uniform_ne (a : Circle) : ∀ᵐ z ∂uniform, z ≠ a := by
  have : Nontrivial Circle := ⟨1,-1,fun he => by
    have h := congrArg (fun z : Circle => (z:ℂ).re) he
    norm_num [Circle.coe_neg] at h⟩
  apply ae_iff.mpr
  simp only [ne_eq,not_not,Set.ofPred_eq_eq_singleton]
  exact measure_singleton _

theorem uniform_square_ne (a : Circle) : ∀ᵐ z ∂uniform, z^2 ≠ a := by
  obtain ⟨w,rfl⟩ := exists_square_root a
  filter_upwards [uniform_ne w,uniform_ne (-w)] with z hz hn
  intro he
  have h := congrArg (fun b : Circle => (b:ℂ)) he
  simp only [Circle.coe_pow,← sq] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact hz (Circle.ext h)
  · exact hn (Circle.ext (h.trans (Circle.coe_neg w).symm))

theorem ae_square_ne (hg : IsGibbsState β μ) (x : Site) (F : SpinConfiguration 2 → Circle)
    (hf : Continuous F)
    (he : ∀ σ (η : Pattern 2 {x}), F (fillRegion {x} σ η) = F σ) :
    ∀ᵐ σ ∂μ.toMeasure, point (σ x) ^ 2 ≠ F σ := by
  have hm : MeasurableSet {σ : SpinConfiguration 2 | point (σ x) ^ 2 ≠ F σ} :=
    (isClosed_eq ((point.continuous.comp (continuous_apply x)).pow 2) hf).isOpen_compl.measurableSet
  rw [← (gibbs_iff_specification β μ).mp hg {x},Measure.ae_comp_iff hm]
  apply Eventually.of_forall
  intro σ
  let b := fun y => (σ y).val
  change ∀ᵐ τ ∂(volumeLaw β {x} b σ).toMeasure, point (τ x) ^ 2 ≠ F τ
  rw [volumeLaw,ProbabilityMeasure.toMeasure_map,
    ae_map_iff (continuous_fill {x} σ).measurable.aemeasurable hm]
  have hac : (patternLaw β {x} b).toMeasure ≪ reference 2 {x} :=
    withDensity_absolutelyContinuous _ _
  let i : ↥({x} : Finset Site) := ⟨x,Finset.mem_singleton_self x⟩
  have hp := point_preserving.comp (measurePreserving_eval (fun _ : ↥({x} : Finset Site) =>
    sphereLaw 2) i)
  apply hac.ae_le
  filter_upwards [hp.quasiMeasurePreserving.ae (uniform_square_ne (F σ))] with η hη
  rw [he,fillRegion,dite_eq_left (Finset.mem_singleton_self x)]
  exact hη

theorem re_eq_iff (a b : Circle) : re a = re b ↔ a = b ∨ a = b⁻¹ := by
  constructor
  · intro h
    have hn (z : Circle) : re z ^ 2 + im z ^ 2 = 1 := by
      simpa only [re,im,sq,Complex.normSq_apply,Circle.norm_coe,mul_one] using
        Complex.normSq_eq_norm_sq (z:ℂ)
    have hh := hn a
    rw [h] at hh
    have he : im a ^ 2 = im b ^ 2 := add_left_cancel (hh.trans (hn b).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi | hi
    · exact .inl (Circle.ext (Complex.ext h hi))
    · right
      apply Circle.ext
      rw [Circle.coe_inv_eq_conj]
      exact Complex.ext h hi
  · rintro (rfl | rfl)
    · rfl
    · simp [re]

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
