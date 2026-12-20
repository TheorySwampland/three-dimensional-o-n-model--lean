module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.SplitMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Insertion

/-! The Wick remainder subtracts the product of a pair moment and
the complementary moment, once for every partner of the chosen slot.
All tests can be varied independently before or after insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

variable {N : ℕ+} {n : ℕ} {μ : FieldLaw N}

def MomentData.remainder (h : MomentData μ) (i : Fin n) :
    (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ :=
  h.vectorMoment n - ∑ j ∈ Finset.univ.erase i, h.splitMoment {i,j}

theorem MomentData.remainder_apply (h : MomentData μ) (i : Fin n) (f : Fin n → SpinTest N) :
    h.remainder i f = mixedMoment μ f -
      ∑ j ∈ Finset.univ.erase i, h.splitMoment {i,j} f := by
  simp only [remainder,sub_apply,sum_apply,h.vectorMoment_apply]

theorem MomentData.continuous_remainder (h : MomentData μ) (i : Fin n) :
    Continuous (h.remainder i) := by
  exact ((h.continuous n).sub (continuous_finsetSum _ fun j _ =>
    h.continuous_splitMoment {i,j})).congr fun f => (h.remainder_apply i f).symm

def directional (F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ) (a : Fin n → SpinSpace N) :
    (Fin n → RealTest) →ₘₗ[ℝ] ℝ :=
  F.compLinearMap fun j => (directionTest (a j)).toLinearMap

theorem directional_apply (F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ) (a : Fin n → SpinSpace N)
    (f : Fin n → RealTest) : directional F a f = F (readings a f) := rfl

theorem continuous_directional {F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ} (hc : Continuous F)
    (a : Fin n → SpinSpace N) : Continuous (directional F a) :=
  hc.comp (continuous_pi fun i => (directionTest (a i)).continuous.comp (continuous_apply i))

def inserted (F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ) (a : Fin n → SpinSpace N) (i : Fin n) :
    (Fin n → RealTest) →ₘₗ[ℝ] ℝ :=
  (directional F a).compLinearMap fun j =>
    if j = i then negativeLaplaceCLM.toLinearMap else LinearMap.id

theorem inserted_apply (F : (Fin n → SpinTest N) →ₘₗ[ℝ] ℝ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) :
    inserted F a i f = F (readings a (laplaceTests i f)) := by
  rw [inserted,MultilinearMap.compLinearMap_apply,directional_apply]
  apply congrArg (fun g => F (readings a g))
  funext j
  by_cases hj : j = i
  · subst j
    simp only [ite_true,ContinuousLinearMap.coe_coe,negativeLaplaceCLM_apply,laplaceTests_self]
  · simp only [hj,ite_false,LinearMap.id_apply,laplaceTests_other hj]

theorem MomentData.inserted_remainder (h : MomentData μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) :
    inserted (h.remainder i) a i f = h.insertion a i f -
      ∑ j ∈ Finset.univ.erase i, h.splitMoment {i,j} (readings a (laplaceTests i f)) := by
  rw [inserted_apply,h.remainder_apply,h.insertion_apply,h.moment_apply]

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
