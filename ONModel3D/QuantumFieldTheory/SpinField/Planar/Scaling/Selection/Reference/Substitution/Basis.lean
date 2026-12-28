module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Formal
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Conjugate the formal step by a real basis before scalar substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution

open Module MvPowerSeries FormalMultilinearSeries
open UniqueCFT.Rigidity.Approx (taylor)

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Basis ι ℝ X) (p : FormalMultilinearSeries ℝ X ℝ)
    {g : FormalMultilinearSeries ℝ X X}

def scalar := taylor (p.compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap)

def conjugate (g : FormalMultilinearSeries ℝ X X) :=
  (b.equivFunL.toContinuousLinearMap.compFormalMultilinearSeries g).compContinuousLinearMap
    b.equivFunL.symm.toContinuousLinearMap

def components (g : FormalMultilinearSeries ℝ X X) := coordinate (conjugate b g)

omit [DecidableEq ι] in
theorem conjugate_zero (hz : g 0 = 0) : conjugate b g 0 = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  change b.equivFunL (g 0 _) = 0
  rw [hz,_root_.zero_apply,map_zero]

theorem components_zero (hz : g 0 = 0) (i : ι) :
    constantCoeff (components b g i) = 0 :=
  coordinate_zero (conjugate_zero b hz) i

omit [DecidableEq ι] in
theorem conjugate_comp (g : FormalMultilinearSeries ℝ X X) :
    (p.comp g).compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap =
    (p.compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap).comp (conjugate b g) := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  let B := b.equivFunL.symm.toContinuousLinearMap
  change (p.comp g) k (B ∘ v) = _
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  change p c.length (g.applyComposition c (B ∘ v)) =
    p c.length (B ∘ (conjugate b g).applyComposition c v)
  apply congrArg
  funext j
  exact (b.equivFunL.symm_apply_apply _).symm

theorem scalar_comp (hz : g 0 = 0) :
    scalar b (p.comp g) = subst (components b g) (scalar b p) := by
  unfold scalar components
  rw [conjugate_comp]
  exact formal _ (conjugate_zero b hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end
