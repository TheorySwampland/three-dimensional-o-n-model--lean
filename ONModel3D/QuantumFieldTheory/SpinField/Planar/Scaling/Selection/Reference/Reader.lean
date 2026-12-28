module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Channel

/-! Realization of the initial report by the translates of one measurable
reading of the two-color field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory ProbabilityTheory UniqueCFT.Report Filter
open scoped Topology

variable {G : Source} {μ : FieldLaw 2}

/-- An identity of source germs gives the actual symmetry of the field,
including the joint distribution of both colors. -/
theorem Generates.preserving (h : Generates G μ) (T : SpinTest 2 →L[ℝ] SpinTest 2)
    (he : ∀ f, G (T f) =ᶠ[𝓝 0] G f) :
    MeasurePreserving (fun ω : Field 2 => ω.comp T) μ.toMeasure μ.toMeasure := by
  let D := fun ω : Field 2 => ω.comp T
  have hm : Measurable D := (T.precomp ℝ).continuous.measurable
  suffices hg : Generates G (μ.map D) from
    ⟨hm, congrArg ProbabilityMeasure.toMeasure (hg.unique h)⟩
  intro f
  filter_upwards [h (T f), he f] with t ht he'
  let g (ω : Field 2) := Real.exp (t * ω f)
  have hc : Continuous g := (continuous_const.mul (continuous_eval_const f)).rexp
  refine ⟨?_, ?_⟩
  · change Integrable g (μ.toMeasure.map D)
    exact (integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable).mpr ht.1
  · change (∫ ω, g ω ∂μ.toMeasure.map D) = _
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    exact ht.2.trans he'

/-- Translate a window to the cell with index `i`. -/
def translate (i : Site) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.compSubConstCLM ℝ (fun j => (i j : ℝ))

theorem translate_add (i j : Site) : translate (i+j) = (translate i).comp (translate j) := by
  apply ContinuousLinearMap.ext
  intro f
  apply SchwartzMap.ext
  intro x
  simp only [translate, ContinuousLinearMap.comp_apply, SchwartzMap.compSubConstCLM_apply,
    ← sub_add_eq_sub_sub, Pi.add_apply, Int.cast_add]
  rfl

def Translation (G : Source) : Prop := ∀ i f, G (translate i f) =ᶠ[𝓝 0] G f

/-- The origin rule may vary with the magnetic unit, but not with the
box being read. -/
structure Reader (A : Type*) [Fintype A] where
  law : Field 2 → Law A
  measurable : ∀ a, Measurable fun ω => (law ω).mass a

namespace Reader

variable {A : Type*} [Fintype A] (U : Reader A)

def sensor : Sensor (Field 2) A where
  read ω i := U.law (ω.comp (translate i))
  measurable i a := (U.measurable a).comp ((translate i).precomp ℝ).continuous.measurable

theorem homogeneous [MeasurableSpace A] [MeasurableSingletonClass A]
    (h : Generates G μ) (ht : Translation G) : Homogeneous (U.sensor.draw μ) := by
  refine U.sensor.homogeneous μ (fun i ω => ω.comp (translate i))
    (fun i => h.preserving _ (ht i)) ?_
  intro i ω j
  simp only [sensor, translate_add]
  rfl

end Reader

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
