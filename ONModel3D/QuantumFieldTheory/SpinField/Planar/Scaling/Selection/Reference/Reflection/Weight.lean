module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tilt
import Mathlib.Tactic.Ring

/-! A product tilt with reflected pairs of cells preserves reflection
positivity on the visible side. Only the base experiment is required to
be reflection positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection

open MeasureTheory Finset OrderedPhase.Longitudinal
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {Ω I : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {T : Tilt Ω}

/-- `agree` records which base samples agree on the positive half.
The reflection permutes the positive and negative cells. -/
structure Split (T : Tilt Ω) where
  flip : Ω → Ω
  agree : Ω → Ω → Prop
  side : Finset (Fin T.size)
  pair : Equiv.Perm (Fin T.size)
  image : side.image pair = sideᶜ
  weight : ∀ i ∈ side, ∀ x, T.weight i (flip x) = T.weight (pair i) x
  local_weight : ∀ i ∈ side, ∀ x y, agree x y → T.weight i x = T.weight i y
  base : ∀ F : Ω → ℂ, Continuous F → (∀ x y, agree x y → F x = F y) →
    (∫ x, conj (F (flip x)) * F x ∂T.base.toMeasure) ∈ positive

namespace Split

variable (R : Split T)

/-- Positive-side part of the zero-source weight. -/
def half (x : Ω) := ∏ i ∈ R.side, T.weight i x

theorem continuous_half : Continuous R.half :=
  continuous_finsetProd _ fun i _ => T.continuous_weight i

theorem half_eq {x y : Ω} (h : R.agree x y) : R.half x = R.half y :=
  prod_congr rfl fun i hi => R.local_weight i hi x y h

theorem factor (x : Ω) : T.density x = R.half (R.flip x) * R.half x := by
  change ∏ i, T.weight i x = _
  rw [← prod_mul_prod_compl R.side, ← R.image, prod_image R.pair.injective.injOn, mul_comm]
  exact congrArg (fun z => z * R.half x) (prod_congr rfl fun i hi => (R.weight i hi x).symm)

/-- A reflected pair of readings. Only the positive member is required
to depend on the positive half of the base sample. -/
def Visible (f g : SpinTest 2) : Prop :=
  (∀ x y, R.agree x y → T.observable x f = T.observable y f) ∧
    ∀ x, T.observable (R.flip x) f = T.observable x g

theorem weighted {u v : I → SpinTest 2} (s : Finset I) (F : (↥s → ℝ) →ᵇ ℂ)
    (h : ∀ i ∈ s, R.Visible (u i) (v i)) :
    (∫ x, T.density x • form u v s F (T.observable x) ∂T.base.toMeasure) ∈ positive := by
  let A (x : Ω) := (R.half x : ℂ) * F (block u s (T.observable x))
  have hc : Continuous A := (Complex.continuous_ofReal.comp R.continuous_half).mul
    (F.continuous.comp ((block u s).continuous.comp T.continuous_observable))
  have ha : ∀ x y, R.agree x y → A x = A y := by
    intro x y hxy
    have he : block u s (T.observable x) = block u s (T.observable y) :=
      funext fun i => (h i i.property).1 x y hxy
    simp only [A, he, R.half_eq hxy]
  have he (x : Ω) : T.density x • form u v s F (T.observable x) =
      conj (A (R.flip x)) * A x := by
    have hr : block u s (T.observable (R.flip x)) = block v s (T.observable x) :=
      funext fun i => (h i i.property).2 x
    unfold A
    rw [form_apply, hr, map_mul, Complex.conj_ofReal, Complex.real_smul,
      R.factor, Complex.ofReal_mul]
    ring
  simp_rw [he]
  exact R.base A hc ha

variable [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem at_depth {u v : I → SpinTest 2} (s : Finset I) (F : (↥s → ℝ) →ᵇ ℂ)
    (h : ∀ i ∈ s, R.Visible (u i) (v i)) :
    (∫ ω, form u v s F ω ∂T.law.toMeasure) ∈ positive := by
  have he : (∫ ω, form u v s F ω ∂T.law.toMeasure) =
      (T.partition 0)⁻¹ • ∫ x, T.density x • form u v s F (T.observable x) ∂T.base.toMeasure := by
    rw [Tilt.law, ProbabilityMeasure.toMeasure_map, integral_map
      T.continuous_observable.measurable.aemeasurable (form u v s F).continuous.aestronglyMeasurable,
      Tilt.sample, reweight, ProbabilityMeasure.coe_mk, integral_tilted, T.partition_zero,
      ← integral_smul]
    simp only [Real.exp_log (T.density_pos _), div_eq_inv_mul, mul_smul]
  rw [he]
  obtain ⟨hi, hr⟩ := R.weighted s F h
  exact ⟨by rw [Complex.smul_im, hi, smul_zero],
    by rw [Complex.smul_re, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr T.partition_pos.le) hr⟩

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection
