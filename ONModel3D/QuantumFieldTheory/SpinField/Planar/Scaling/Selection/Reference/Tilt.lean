module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Source
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Reweight
import Mathlib.Tactic.Linarith

/-! Positive microscopic weights and linear responses. The hidden compact
space can be the cube of bounded readings of the base magnetic sample.
No independence across hidden cells is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Real OrderedPhase.Longitudinal
open scoped Topology

/-- One experiment of finite depth. The positive zero-source factor
and the linear response at each cell may depend on the entire sample. -/
structure Tilt (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω] where
  size : ℕ
  base : ProbabilityMeasure Ω
  weight : Fin size → Ω → ℝ
  positive : ∀ i x, 0 < weight i x
  continuous_weight : ∀ i, Continuous (weight i)
  response : Fin size → Ω → Field 2
  continuous_response : ∀ i, Continuous (response i)

namespace Tilt

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] (T : Tilt Ω)

def density (x : Ω) := ∏ i, T.weight i x

theorem density_pos (x : Ω) : 0 < T.density x :=
  Finset.prod_pos fun i _ => T.positive i x

theorem continuous_density : Continuous T.density :=
  continuous_finsetProd _ fun i _ => T.continuous_weight i

/-- Division by the same zero-source factor used in the tilt. -/
def increment (x : Ω) (f : SpinTest 2) (i : Fin T.size) : ℝ :=
  (T.weight i x)⁻¹ * T.response i x f

/-- One tempered field for every source simultaneously. -/
def observable (x : Ω) : Field 2 := ∑ i, (T.weight i x)⁻¹ • T.response i x

theorem observable_apply (x : Ω) (f : SpinTest 2) :
    T.observable x f = ∑ i, T.increment x f i := by
  rw [observable, sum_apply]
  rfl

theorem continuous_observable : Continuous T.observable :=
  continuous_finsetSum _ fun i _ =>
    ((T.continuous_weight i).inv₀ fun x => (T.positive i x).ne').smul (T.continuous_response i)

/-- The polynomial partition evaluated at a real source. -/
def product (f : SpinTest 2) (x : Ω) := ∏ i, (T.weight i x + T.response i x f)

theorem continuous_product (f : SpinTest 2) : Continuous (T.product f) :=
  continuous_finsetProd _ fun i _ =>
    (T.continuous_weight i).add ((continuous_eval_const f).comp (T.continuous_response i))

theorem product_eq (f : SpinTest 2) (x : Ω) :
    T.product f x = (∏ i, (1 + T.increment x f i)) * T.density x := by
  rw [product, density, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [increment, add_mul, one_mul, mul_comm _ (T.weight i x),
    mul_inv_cancel_left₀ (T.positive i x).ne']

def partition (f : SpinTest 2) : ℝ := ∫ x, T.product f x ∂T.base.toMeasure

theorem partition_zero : T.partition 0 = ∫ x, T.density x ∂T.base.toMeasure := by
  simp [partition, product, density]

def ratio (f : SpinTest 2) := T.partition f / T.partition 0

variable [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem partition_pos : 0 < T.partition 0 := by
  rw [T.partition_zero]
  exact integral_weight_pos T.base T.continuous_density T.density_pos

/-- This probability is independent of the later choice of window. -/
def sample : ProbabilityMeasure Ω := reweight T.base T.continuous_density T.density_pos

def law : FieldLaw 2 := T.sample.map T.observable

theorem integrable_exp (f : SpinTest 2) :
    Integrable (fun ω => exp (ω f)) T.law.toMeasure := by
  have hc : Continuous (fun ω : Field 2 => exp (ω f)) := (continuous_eval_const f).rexp
  rw [law, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hc.aestronglyMeasurable T.continuous_observable.measurable.aemeasurable]
  exact (hc.comp T.continuous_observable).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_exp (f : SpinTest 2) :
    (∫ ω, exp (ω f) ∂T.law.toMeasure) =
      (∫ x, exp (T.observable x f) * T.density x ∂T.base.toMeasure) / T.partition 0 := by
  have hc : Continuous (fun ω : Field 2 => exp (ω f)) := (continuous_eval_const f).rexp
  rw [law, ProbabilityMeasure.toMeasure_map,
    integral_map T.continuous_observable.measurable.aemeasurable hc.aestronglyMeasurable,
    T.partition_zero]
  exact integral_reweight T.base T.continuous_density T.density_pos _

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
