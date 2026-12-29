module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Piece

/-! Match the cells of two finite records and use the unmatched
right mass independently of the left observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open MeasureTheory Set
open scoped ENNReal

variable {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    {μ : Measure A} {ν : Measure B} {f : A → I} {g : B → I} {t : ℝ}

theorem partition (μ : Measure A) (hf : Measurable f) :
    Measure.sum (fun i => μ.restrict {x | f x = i}) = μ := by
  have hu : (⋃ i, {x | f x = i}) = Set.univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨f x,rfl⟩
  rw [← Measure.restrict_iUnion (s := fun i => {x | f x = i}) _ (fun i => hf (measurableSet_singleton i)),hu,
    Measure.restrict_univ]
  exact fun i j hij => Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)

def matching (μ : Measure A) (ν : Measure B) (f : A → I) (g : B → I) (t : ℝ) :=
  Measure.sum fun i => piece μ ν {x | f x = i} {y | g y = i} t

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Measurable f) (hg : Measurable g) (ht : 0 ≤ t)
    (hm : ∀ i, t * μ.real {x | f x = i} ≤ ν.real {y | g y = i})

include ht hm hf in
theorem left : (matching μ ν f g t).fst = ENNReal.ofReal t • μ := by
  rw [matching,Measure.fst_sum]
  simp_rw [fun i => piece_fst ht (hm i)]
  ext S hS
  have hp := congrArg (fun p : Measure A => p S) (partition μ hf)
  simp only [Measure.sum_apply _ hS] at hp
  rw [Measure.sum_apply _ hS,smul_apply,smul_eq_mul,← hp,← ENNReal.tsum_mul_left]
  simp only [smul_apply,smul_eq_mul]

include ht hm hg in
theorem right : (matching μ ν f g t).snd ≤ ν := by
  rw [matching,Measure.snd_sum]
  refine le_trans ?_ (partition ν hg).le
  intro S
  rw [Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  exact tsum_le_tsum fun i => piece_snd ht (hm i) S

include hf hg in
theorem agreement (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    matching μ ν f g t {p | f p.1 ≠ g p.2} = 0 := by
  have hs : MeasurableSet {p : A × B | f p.1 ≠ g p.2} :=
    (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)).compl
  rw [matching,Measure.sum_apply _ hs]
  refine tsum_eq_zero_iff.mpr fun i => piece_support hs ?_ _
  exact Set.disjoint_left.mpr fun _ h hi => h (hi.1.trans hi.2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
end
