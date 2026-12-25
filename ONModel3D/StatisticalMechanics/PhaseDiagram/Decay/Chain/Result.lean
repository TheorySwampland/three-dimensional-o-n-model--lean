module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Regular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Bounded
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Expansion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Exclude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Star
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Exclude

/-! The properties of the words of labels which hold in every boundary state with a free
ordinary label, collected from decay-vanish.md, section four. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem IsFree.regular (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Regular i j ν := Chain.regular (by
  have h1 := Fin.val_ne_of_ne hij
  omega) h hij hf

theorem IsFree.bounded (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Bounded i j ν := Chain.bounded h hij (hf.regular h hij) hf

theorem IsFree.slab (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Slab i j ν := Chain.slab h (hf.bounded h hij)

theorem IsFree.null (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Null i j ν := Chain.null h hij (hf.bounded h hij) hf

theorem IsFree.mean (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Mean i j ν := collar_mean h hij (hf.bounded h hij) hf

theorem IsFree.expansion (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Expansion i j ν :=
  Chain.expansion h hij hf (hf.regular h hij) (hf.null h hij) (hf.mean h hij)

theorem IsFree.positive (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Positive i j ν := Chain.positive h hij (hf.regular h hij) (hf.bounded h hij) (hf.null h hij)
  (hf.expansion h hij)

theorem IsFree.constant (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Constant i j ν := Chain.constant h hij hf (hf.regular h hij) (hf.bounded h hij)
  (hf.null h hij) (hf.positive h hij) (hf.slab h hij)

theorem IsFree.exclude_pair (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ExcludePair i j ν := Chain.exclude_pair h hij (hf.expansion h hij) (hf.null h hij)
  (hf.constant h hij) (hf.positive h hij) (hf.bounded h hij)

theorem IsFree.exclude (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Exclude i j ν := Chain.exclude (hf.bounded h hij) (slab_word (hf.bounded h hij) (hf.slab h hij))
  (hf.exclude_pair h hij)

theorem IsFree.star (hf : IsFree i j ν) (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    Star i j ν := star_le h hij (hf.expansion h hij) (hf.null h hij) (hf.constant h hij)
  (hf.positive h hij) (hf.bounded h hij)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
