module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Orthogonal invariance eliminates cross components. Multiplying
the complex unit field by √2 gives the required unit coefficient
for each real component with no diagonal correction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision
open Scaling.FirstZero Scaling.FirstZero.Ball MeasureTheory

variable {ν : State} {S : LatticeFamily}

theorem off_component {μ : FieldLaw 2} (ho : OrthogonalLaw μ)
    {i j : Fin 2} (hij : i ≠ j) (f g : RealTest) :
    (∫ ω, ω (componentTest (N := 2) i f) * ω (componentTest (N := 2) j g) ∂μ.toMeasure) = 0 := by
  let V (k : Fin 2) : ℝ ≃ₗᵢ[ℝ] ℝ :=
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.piLpCongrRight 2 V
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have hi : R (componentTest (N := 2) i f) = -componentTest (N := 2) i f := by
    apply SchwartzMap.ext
    intro x
    ext k
    change Fin 2 at k
    change V k ((f x • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) k) =
      -((f x • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))) k)
    by_cases hki : k = i
    · simp [V, hki]
    · rw [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_of_ne _ hki,
        smul_zero, map_zero, neg_zero]
  have hj : R (componentTest (N := 2) j g) = componentTest (N := 2) j g := by
    apply SchwartzMap.ext
    intro x
    ext k
    change Fin 2 at k
    change V k ((g x • (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))) k) =
      ((g x • (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))) k)
    by_cases hki : k = i
    · subst k
      rw [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_eq_of_ne _ hij,
        smul_zero, map_zero]
    · simp [V, hki]
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hmap : μ.map (fun ω => ω.comp R) = μ := ho U
  have hc : Continuous (fun ω : Field 2 => ω (componentTest (N := 2) i f) * ω (componentTest (N := 2) j g)) :=
    (continuous_eval_const _).mul (continuous_eval_const _)
  have he := congrArg (fun ρ : FieldLaw 2 =>
      ∫ ω, ω (componentTest (N := 2) i f) * ω (componentTest (N := 2) j g) ∂ρ.toMeasure) hmap
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hR.measurable.aemeasurable hc.aestronglyMeasurable] at he
  simp only [ContinuousLinearMap.comp_apply, hi, hj, map_neg, neg_mul, integral_neg] at he
  exact neg_eq_self.mp he

theorem real_covariance {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    (h : Input ν S z μ Δ) (hu : Collision.UnitCovariance μ Δ)
    {c : Spacing} (hc : c.val ^ 2 = 2) :
    Stress.UnitCovariance (Orbit.change c μ) Δ := by
  intro i j f g
  have hm := h.adjust c
  have ho := orthogonal_limit h.free h.raw h.limit.1
  have ht : RealWord (Orbit.change c μ) ![i,j] ![f,g] =
      if i = j then (moment μ [f] [g]).re else 0 := by
    rw [RealWord, Orbit.change, mixedMoment_map_smul, hc]
    simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hij : i = j
    · subst j
      have he := Collision.permuted_pair ho (Equiv.swap 0 i) 0 0 f g
      rw [Equiv.swap_apply_left] at he
      rw [he, ite_eq_left rfl, moment_singleton, magnetic_pair h.free h.raw h.limit,
        Complex.ofReal_re]
      rfl
    rw [ite_eq_right hij,off_component ho hij,mul_zero]
  obtain ⟨hint,he⟩ := hu f g
  rw [moment_singleton, he, Complex.ofReal_re] at ht
  simp only [RealWord, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ht
  refine ⟨?_, (regular hm).products.pair _ _, ?_⟩
  · by_cases hij : i = j
    · simpa only [ite_eq_left hij,powerKernel] using hint
    · simp [hij]
  · by_cases hij : i = j
    · simpa only [ite_eq_left hij,powerKernel] using ht
    · simpa only [ite_eq_right hij,integral_zero] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
