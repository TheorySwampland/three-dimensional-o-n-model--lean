module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Magnetic.Annihilate
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Normed.Operator.Extend

/-! A vector of a commutative algebra of operators turns its closed
orbit into square-integrable functions. Pairings that vanish against
the whole algebra vanish pointwise. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic

open MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace

universe u

variable {A : Type u} {K : Type*} [CommCStarAlgebra A] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (R : K)

private abbrev Points (A : Type u) [CommCStarAlgebra A] : Type u := ↥(characterSpace ℂ A)

private instance : MeasurableSpace (Points A) := borel _

private instance : BorelSpace (Points A) := ⟨rfl⟩

private def act (f : C(Points A,ℂ)) : K →L[ℂ] K := π ((gelfandStarTransform A).symm f)

private theorem act_mul (f g : C(Points A,ℂ)) : act π (f*g) = act π f * act π g := by
  simp only [act, map_mul]

private theorem act_star (f : C(Points A,ℂ)) : act π (star f) = star (act π f) := by
  simp only [act, map_star]

private theorem act_square (f : C(Points A,ℂ)) :
    ⟪R, act π (star f * f) R⟫_ℂ = ⟪act π f R, act π f R⟫_ℂ := by
  rw [act_mul, act_star, ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

private def lift (f : C(Points A,ℝ)) : C(Points A,ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private def state : CompactlySupportedContinuousMap (Points A) ℝ →ₗ[ℝ] ℝ where
  toFun f := (⟪R, act π (lift f.toContinuousMap) R⟫_ℂ).re
  map_add' f g := by
    have h : lift (f+g).toContinuousMap = lift f.toContinuousMap + lift g.toContinuousMap := by
      ext x
      exact Complex.ofReal_add _ _
    simp only [h, act, map_add, add_apply, inner_add_right, Complex.add_re]
  map_smul' c f := by
    have h : lift (c • f).toContinuousMap = (c : ℂ) • lift f.toContinuousMap := by
      ext x
      exact Complex.ofReal_mul _ _
    simp only [h, act, map_smul, smul_apply, inner_smul_right, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_eq_mul]

private theorem state_nonneg (f : CompactlySupportedContinuousMap (Points A) ℝ) (hf : 0 ≤ f) :
    0 ≤ state π R f := by
  let s : C(Points A,ℂ) := ⟨fun x => (Real.sqrt (f x) : ℂ), by fun_prop⟩
  have h : lift f.toContinuousMap = star s * s := by
    ext x
    change ((f x : ℝ) : ℂ) = conj (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf x)]
  change 0 ≤ (⟪R, act π (lift f.toContinuousMap) R⟫_ℂ).re
  rw [h, act_square]
  exact inner_self_nonneg (𝕜 := ℂ)

private def law : Measure (Points A) :=
  RealRMK.rieszMeasure (PositiveLinearMap.mk₀ (state π R) (state_nonneg π R))

private instance : IsFiniteMeasure (law π R) := by unfold law; infer_instance

private instance : (law π R).Regular := by unfold law; infer_instance

private theorem orbit_norm (f : C(Points A,ℂ)) :
    ‖act π f R‖ = ‖ContinuousMap.toLp 2 (law π R) ℂ f‖ := by
  let q : C(Points A,ℝ) := ⟨fun x => ‖f x‖^2, by fun_prop⟩
  let q' : CompactlySupportedContinuousMap (Points A) ℝ := ⟨q, HasCompactSupport.of_compactSpace _⟩
  have hq : lift q = star f * f := by
    ext x
    change ((‖f x‖^2 : ℝ) : ℂ) = conj (f x) * f x
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hm : ∫ x, ‖f x‖^2 ∂law π R = (⟪R, act π (lift q) R⟫_ℂ).re :=
    RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ (state π R) (state_nonneg π R)) q'
  rw [hq, act_square] at hm
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousMap.inner_toLp]
  change (⟪act π f R, act π f R⟫_ℂ).re = _
  rw [← hm]
  have hi : (∫ x, f x * conj (f x) ∂law π R) = ((∫ x, ‖f x‖^2 ∂law π R : ℝ) : ℂ) := by
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) integral_complex_ofReal
    change f x * conj (f x) = ((‖f x‖^2 : ℝ) : ℂ)
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [hi]
  exact (Complex.ofReal_re _).symm

private def orbitMap : C(Points A,ℂ) →ₗ[ℂ] K where
  toFun f := act π f R
  map_add' f g := by simp only [act, map_add, add_apply]
  map_smul' c f := by simp only [act, map_smul, smul_apply, RingHom.id_apply]

private theorem dense_lp : DenseRange (ContinuousMap.toLp 2 (law π R) ℂ :
    C(Points A,ℂ) →L[ℂ] Lp ℂ 2 (law π R)).toLinearMap :=
  ContinuousMap.toLp_denseRange ℂ (law π R) ℂ (by norm_num)

private def model : Lp ℂ 2 (law π R) →ₗᵢ[ℂ] K :=
  (orbitMap π R).extendOfIsometry (dense_lp π R) (orbit_norm π R)

private theorem model_apply (f : C(Points A,ℂ)) :
    model π R (ContinuousMap.toLp 2 (law π R) ℂ f) = act π f R :=
  LinearMap.extendOfIsometry_eq (orbitMap π R) (dense_lp π R) (orbit_norm π R) f

private theorem bounded (f : C(Points A,ℂ)) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := ⟨‖f‖, f.norm_coe_le_norm⟩

private theorem intertwine (f : C(Points A,ℂ)) (h : Lp ℂ 2 (law π R)) :
    act π f (model π R h) =
      model π R (Product.multiplier (law π R) f f.continuous.measurable (bounded f) h) := by
  refine (dense_lp π R).induction_on (p := fun h => act π f (model π R h) =
    model π R (Product.multiplier (law π R) f f.continuous.measurable (bounded f) h)) h
    (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  change act π f (model π R (ContinuousMap.toLp 2 (law π R) ℂ g)) =
    model π R (Product.multiplier (law π R) f f.continuous.measurable (bounded f)
      (ContinuousMap.toLp 2 (law π R) ℂ g))
  have he : Product.multiplier (law π R) f f.continuous.measurable (bounded f)
      (ContinuousMap.toLp 2 (law π R) ℂ g) = ContinuousMap.toLp 2 (law π R) ℂ (f*g) := by
    apply Lp.ext
    filter_upwards [Product.multiplier_ae (law π R) f f.continuous.measurable (bounded f)
      (ContinuousMap.toLp 2 (law π R) ℂ g), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (law π R) g,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (law π R) (f*g)] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [he, model_apply, model_apply, act_mul]
  rfl

theorem spectrum : ∃ (X : Type u) (_ : MeasurableSpace X) (m : Measure X) (_ : IsFiniteMeasure m)
    (ι : Lp ℂ 2 m →ₗᵢ[ℂ] K), (∀ a, π a R ∈ Set.range ι) ∧
      ∀ g h : Lp ℂ 2 m, (∀ a, ⟪ι g, π a (ι h)⟫_ℂ = 0) → ∀ᵐ x ∂m, conj (g x) * h x = 0 := by
  refine ⟨Points A, inferInstance, law π R, inferInstance, model π R, fun a => ?_, fun g h hz => ?_⟩
  · refine ⟨ContinuousMap.toLp 2 (law π R) ℂ (gelfandStarTransform A a), ?_⟩
    rw [model_apply, act, StarAlgEquiv.symm_apply_apply]
  · have hi : Integrable (fun x => conj (g x) * h x) (law π R) := by
      simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) g h
    refine zero_of_continuous hi fun φ => ?_
    have he := hz ((gelfandStarTransform A).symm (lift φ))
    change ⟪model π R g, act π (lift φ) (model π R h)⟫_ℂ = 0 at he
    rw [intertwine, LinearIsometry.inner_map_map, L2.inner_def] at he
    rw [← he]
    apply integral_congr_ae
    filter_upwards [Product.multiplier_ae (law π R) (lift φ) (lift φ).continuous.measurable
      (bounded (lift φ)) h] with x hx
    rw [hx, RCLike.inner_apply']
    change (φ x : ℂ) * (conj (g x) * h x) = conj (g x) * ((φ x : ℂ) * h x)
    exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Magnetic
