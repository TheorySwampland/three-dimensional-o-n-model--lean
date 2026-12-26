module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The free state gives the full internal orthogonal symmetry in any
positive unit. Swapping the two components cancels the imaginary cross
terms and identifies the two diagonal terms of the magnetic covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}

/-- The adjoint internal rotation of a test acts by the same change
of spin coordinates at every lattice site. -/
theorem orthogonal_law (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) : OrthogonalLaw (law ν S z a) := by
  intro U
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  let T (σ : SpinConfiguration 2) := (z a).val • S a σ
  have hF := (lattice_scaled hS z) a
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hU := (Mesh.input_of_free hν).symmetric U.symm
  have he : (fun ω : Field 2 => ω.comp R) ∘ T = T ∘ rotate U.symm := by
    funext σ
    apply ContinuousLinearMap.ext
    intro f
    apply ((hF.2 σ (R f)).congr_fun _).unique (hF.2 (rotate U.symm σ) f)
    intro x
    have hr (p) : R f p = U (f p) := rfl
    rw [hr, U.inner_map_eq_flip]
    rfl
  change (ν.map T).map (fun ω => ω.comp R) = ν.map T
  apply ProbabilityMeasure.toMeasure_injective
  have hm : Measurable T := hF.1
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hR.measurable hm, he, ← Measure.map_map hm hU.measurable, hU.map_eq]

/-- Internal symmetry passes to a weak limit independently of moment convergence. -/
theorem orthogonal_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → FieldLaw 2}
    (hl : Tendsto ρ l (𝓝 μ)) (hρ : ∀ i, OrthogonalLaw (ρ i)) : OrthogonalLaw μ := by
  have := OrderedPhase.fieldLaw_t2Space 2
  intro U
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  exact tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hR) hl
    (Eventually.of_forall fun i => hρ i U)

theorem orthogonal_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (law ν S z) atBot (𝓝 μ)) : OrthogonalLaw μ :=
  orthogonal_of_tendsto hl (orthogonal_law hν hS z)

private theorem permuted_pair (hμ : OrthogonalLaw μ) (e : Equiv.Perm (Fin 2))
    (i j : Fin 2) (f g : RealTest) :
    (∫ ω, ω (componentTest (e i) f) * ω (componentTest (e j) g) ∂μ.toMeasure) =
      ∫ ω, ω (componentTest i f) * ω (componentTest j g) ∂μ.toMeasure := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have he (k : Fin 2) (p : RealTest) : R (componentTest k p) = componentTest (N := 2) (e k) p := by
    apply SchwartzMap.ext
    intro x
    change U (p x • EuclideanSpace.single k 1) = p x • EuclideanSpace.single (e k) 1
    rw [map_smul, EuclideanSpace.piLpCongrLeft_single]
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hmap : μ.map (fun ω => ω.comp R) = μ := hμ U
  have hc : Continuous (fun ω : Field 2 => ω (componentTest i f) * ω (componentTest j g)) :=
    (continuous_eval_const _).mul (continuous_eval_const _)
  conv_rhs => rw [← hmap, ProbabilityMeasure.toMeasure_map,
    integral_map hR.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [ContinuousLinearMap.comp_apply, he]

theorem magnetic_pair_of_orthogonal (hμ : OrthogonalLaw μ) (hi : HasProducts μ)
    (f g : RealTest) :
    (∫ ω, magnetic ω f * starRingEnd ℂ (magnetic ω g) ∂μ.toMeasure) = (pair μ f g : ℂ) := by
  let X (i j : Fin 2) (ω : Field 2) := ω (componentTest i f) * ω (componentTest j g)
  have hx (i j : Fin 2) : Integrable (X i j) μ.toMeasure := by
    simpa only [X, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hi 2 ![componentTest i f, componentTest j g]
  have he (ω : Field 2) : magnetic ω f * starRingEnd ℂ (magnetic ω g) =
      ((X 0 0 ω + X 1 1 ω : ℝ) : ℂ) + Complex.I * ((X 1 0 ω - X 0 1 ω : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [magnetic, X] <;> ring!
  have hdiag : (∫ ω, X 1 1 ω ∂μ.toMeasure) = ∫ ω, X 0 0 ω ∂μ.toMeasure := by
    simpa only [X, Equiv.swap_apply_left] using permuted_pair hμ (Equiv.swap 0 1) 0 0 f g
  have hcross : (∫ ω, X 1 0 ω ∂μ.toMeasure) = ∫ ω, X 0 1 ω ∂μ.toMeasure := by
    simpa only [X, Equiv.swap_apply_left, Equiv.swap_apply_right] using
      permuted_pair hμ (Equiv.swap 0 1) 0 1 f g
  have h₁ : Integrable (fun ω => ((X 0 0 ω + X 1 1 ω : ℝ) : ℂ)) μ.toMeasure :=
    ((hx 0 0).add (hx 1 1)).ofReal
  have h₂ : Integrable (fun ω => ((X 1 0 ω - X 0 1 ω : ℝ) : ℂ)) μ.toMeasure :=
    ((hx 1 0).sub (hx 0 1)).ofReal
  simp_rw [he]
  rw [integral_add h₁ (h₂.const_mul Complex.I), integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, integral_add (hx 0 0) (hx 1 1), integral_sub (hx 1 0) (hx 0 1),
    hdiag, hcross, sub_self, Complex.ofReal_zero, mul_zero, add_zero, ← two_mul]
  rfl

theorem magnetic_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (f g : RealTest) :
    (∫ ω, magnetic ω f * starRingEnd ℂ (magnetic ω g) ∂μ.toMeasure) = (pair μ f g : ℂ) :=
  magnetic_pair_of_orthogonal (orthogonal_limit hν hS hl.1) (fun n w => (hl.2 n w).1) f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
