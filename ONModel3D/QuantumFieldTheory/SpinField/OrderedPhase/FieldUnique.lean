module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Projective

/-! One-dimensional projections along vector tests determine the joint
law. A linear combination of observations is an observation at a single
test. Characteristic functions therefore identify every finite projection
of the joint Hermite coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {μ ν : FieldLaw N}

/-- The law of every finite family is fixed by the laws at individual
tests, including the laws at their arbitrary real linear combinations. -/
theorem map_eval_family_eq {ι : Type*} [Fintype ι]
    (h : ∀ f : SpinTest N, μ.toMeasure.map (fun ω => ω f) = ν.toMeasure.map (fun ω => ω f))
    (f : ι → SpinTest N) :
    μ.toMeasure.map (fun ω i => ω (f i)) = ν.toMeasure.map (fun ω i => ω (f i)) := by
  classical
  let X (ω : Field N) (i : ι) := ω (f i)
  have hx : Measurable X := Measurable.of_eval fun i => (continuous_eval_const (f i)).measurable
  apply Measure.ext_of_charFunDual
  funext L
  let a (i : ι) := L (Pi.single i 1)
  have he : L ∘ X = fun ω : Field N => ω (∑ i, a i • f i) := by
    funext ω
    rw [Function.comp_apply,← Finset.univ_sum_single (X ω),map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Pi.single i (X ω i) = (X ω i) • (Pi.single i 1 : ι → ℝ) := by
      rw [← Pi.single_smul,smul_eq_mul,mul_one]
    rw [hs,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  change charFunDual (μ.toMeasure.map X) L = charFunDual (ν.toMeasure.map X) L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hx,Measure.map_map L.continuous.measurable hx,he,h]

theorem fieldLaw_ext_of_map_eval
    (h : ∀ f : SpinTest N, μ.toMeasure.map (fun ω => ω f) = ν.toMeasure.map (fun ω => ω f)) :
    μ = ν := by
  apply fieldLaw_ext_of_coordinates
  let P (S : Finset (Fin N × ℕ)) :=
    (ν.toMeasure.map fieldCoordinates).map (S.restrict (π := fun _ => ℝ))
  have hν : IsProjectiveLimit (α := fun _ : Fin N × ℕ => ℝ)
      (ν.toMeasure.map fieldCoordinates) P := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hν
  intro S
  have hm := S.measurable_restrict (X := fun _ => ℝ)
  have hc := (continuous_fieldCoordinates (N := N)).measurable
  unfold P
  rw [Measure.map_map hm hc,Measure.map_map hm hc]
  exact map_eval_family_eq h (fun i : ↥S => fieldProbe i.val)

open ProbabilityTheory

variable {e : Spin N} {α : ℝ}

theorem IsTransverseFreeField.map_eval_eq_gaussianReal (hμ : IsTransverseFreeField e α μ)
    (f : SpinTest N) :
    μ.toMeasure.map (fun ω => ω f) =
      gaussianReal 0 (α * ∫ p, transverseKernel e f f p).toNNReal := by
  have hx : Measurable (fun ω : Field N => ω f) := (continuous_eval_const f).measurable
  rw [IsGaussian.eq_gaussianReal _ (hμ.1 f).1,
    integral_map hx.aemeasurable measurable_id.aestronglyMeasurable,
    variance_map measurable_id.aemeasurable hx.aemeasurable,Function.id_comp,
    variance_eq_integral hx.aemeasurable]
  simp only [id_eq,(hμ.1 f).2,sub_zero,sq,(hμ.2 f f).2]

/-- Uniqueness includes degenerate Gaussian projections. -/
theorem IsTransverseFreeField.unique (hμ : IsTransverseFreeField e α μ)
    (hν : IsTransverseFreeField e α ν) : μ = ν :=
  fieldLaw_ext_of_map_eval fun f => (hμ.map_eval_eq_gaussianReal f).trans
    (hν.map_eval_eq_gaussianReal f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
