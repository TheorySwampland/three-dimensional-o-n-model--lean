module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Predict
public import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read either a discrete atom or an exact raw block by retaining
a representative of its class. The same half-variation controls all
unit tests and provides a witness when it exceeds the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report (Test measurable_variation)
open Frontier (Reads Bounded Compare)
open scoped Classical ProbabilityTheory

structure Reading (Ω : Type) [MeasurableSpace Ω] where
  view : Ω → Ω
  measurable : Measurable view
  repeat_eq : ∀ x, view (view x) = view x

namespace Reading

variable {Ω : Type} [MeasurableSpace Ω] (u : Reading Ω)
    {μ ν : Measure Ω} {P Q : Kernel Ω Ω} {θ : ℝ}

def distance (μ ν : Measure Ω) := tvDist (μ.map u.view) (ν.map u.view) / 2

def hit (P Q : Kernel Ω Ω) (θ : ℝ) (x : Ω) : ℝ :=
  if θ/4 ≤ u.distance (P x) (Q x) then 1 else 0

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem compare : Compare μ ν u.view (u.distance μ ν) := by
  intro f hf he
  let g := fun x => 2*f x - 1
  have hg : Test g 1 := by
    refine ⟨(hf.measurable.const_mul _).sub measurable_const,fun x => ?_⟩
    unfold g
    rw [abs_le]
    constructor <;> linarith only [hf.lower x,hf.upper x]
  have hm (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ x, g x ∂ρ.map u.view) = 2*(∫ y, f y ∂ρ)-1 := by
    rw [integral_map u.measurable.aemeasurable hg.1.aestronglyMeasurable]
    have hw : (fun x => g (u.view x)) = g := funext fun x => by
      unfold g
      rw [he _ _ (u.repeat_eq x)]
    rw [hw]
    unfold g
    rw [integral_sub ((hf.integrable ρ).const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
  have hv := (le_abs_self _).trans (hg.variation (μ := μ.map u.view) (ν := ν.map u.view))
  rw [hm,hm] at hv
  unfold distance
  linarith only [hv]

theorem witness :
    ∃ f, Bounded f ∧ Reads u.view f ∧
      u.distance μ ν = (∫ y, f y ∂μ) - ∫ y, f y ∂ν := by
  have : IsProbabilityMeasure (μ.map u.view) :=
    (Measure.isProbabilityMeasure_map_iff u.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map u.view) :=
    (Measure.isProbabilityMeasure_map_iff u.measurable.aemeasurable).mpr inferInstance
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition (μ.map u.view) (ν.map u.view)
  let f := sᶜ.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hs.measurableSet.compl
  refine ⟨f ∘ u.view,⟨hf.comp u.measurable,?_,?_⟩,fun x y h => congrArg f h,?_⟩
  · intro x
    by_cases h : u.view x ∈ s <;> simp [f,h]
  · intro x
    by_cases h : u.view x ∈ s <;> simp [f,h]
  have hm (ρ : Measure Ω) :
      (∫ x, (f ∘ u.view) x ∂ρ) = (ρ.map u.view).real sᶜ :=
    (integral_map u.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
      (integral_indicator_one hs.measurableSet.compl)
  rw [hm,hm,distance,hs.tvDist_eq,probReal_compl_eq_one_sub hs.measurableSet,
    probReal_compl_eq_one_sub hs.measurableSet]
  ring

variable [IsMarkovKernel P] [IsMarkovKernel Q]

theorem marked (x : Ω) (h : u.hit P Q θ x ≠ 0) :
    ∃ f, Bounded f ∧ Reads u.view f ∧ θ/4 ≤ (∫ y, f y ∂P x) - ∫ y, f y ∂Q x := by
  obtain ⟨f,hf,hr,he⟩ := u.witness (μ := P x) (ν := Q x)
  exact ⟨f,hf,hr,he ▸ (by simpa [hit] using h : θ/4 ≤ u.distance (P x) (Q x))⟩

theorem detected (x : Ω) :
    u.hit P Q θ x = 1 ∨ Compare (P x) (Q x) u.view (θ/4) := by
  by_cases h : θ/4 ≤ u.distance (P x) (Q x)
  · exact .inl (ite_eq_left h)
  exact .inr fun f hf he => (u.compare f hf he).trans
    (add_le_add le_rfl (le_of_not_ge h))

variable [MeasurableSpace.CountableOrCountablyGenerated Ω Ω]

theorem bounded_distance : Bounded (fun x => u.distance (P x) (Q x)) := by
  have ht := measurable_variation (P.map u.view) (Q.map u.view)
  simp only [Kernel.map_apply _ u.measurable] at ht
  refine ⟨ht.div_const _,fun _ => div_nonneg tvDist_nonneg (by norm_num),fun x => ?_⟩
  have : IsProbabilityMeasure ((P x).map u.view) :=
    (Measure.isProbabilityMeasure_map_iff u.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((Q x).map u.view) :=
    (Measure.isProbabilityMeasure_map_iff u.measurable.aemeasurable).mpr inferInstance
  unfold distance
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
  simpa only [probReal_univ,one_add_one_eq_two] using
    (tvDist_le_add (μ := (P x).map u.view) (ν := (Q x).map u.view))

theorem bounded_hit : Bounded (u.hit P Q θ) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const
    (u.bounded_distance (P := P) (Q := Q)).measurable) measurable_const measurable_const,
    fun _ => ?_,fun _ => ?_⟩ <;> unfold hit <;> split <;> norm_num

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
