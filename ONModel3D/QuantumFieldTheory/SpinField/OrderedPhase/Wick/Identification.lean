module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.VectorExtend
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Far
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gaussian

/-! All mixed Wick recursions and Gaussianity of centered field limits.
After the inserted identity has been proved, moving only the first
slot gives a harmonic function tending to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

open Function (update update_self update_of_ne)
open ProbabilityTheory

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

theorem Realized.remainder_zero (h : Realized μ) (i : Fin n) (v : Fin n → SpinTest N) :
    h.data.remainder i v = 0 := by
  refine eq_zero_of_readings _ (h.data.continuous_remainder i) ?_ v
  intro a f hf
  refine eq_zero_of_harmonic_slot (continuous_directional (h.data.continuous_remainder i) a)
    i f hf ?_ (h.tendsto_remainder a i f hf)
  intro g hg
  have hc (j : Fin n) : HasCompactSupport (⇑(update f i g j)) := by
    by_cases hj : j = i
    · subst j
      rwa [update_self]
    rw [update_of_ne hj]
    exact hf j
  have hz := h.inserted_remainder_zero a i (update f i g) hc
  rwa [inserted_apply,laplaceTests_update_self] at hz

theorem Realized.recursion (h : Realized μ) (i : Fin n) (v : Fin n → SpinTest N) :
    mixedMoment μ v = ∑ j ∈ Finset.univ.erase i,
      (∫ ω, ω (v i) * ω (v j) ∂μ.toMeasure) * blockMoment μ ({i,j}ᶜ) v := by
  have hz := h.remainder_zero i v
  rw [h.data.remainder_apply,sub_eq_zero] at hz
  rw [hz]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.data.splitMoment_apply,blockMoment_pair μ v (Finset.mem_erase.mp hj).1.symm]

theorem Realized.isGaussian (h : Realized μ) (v : SpinTest N) :
    IsGaussian (μ.toMeasure.map (fun ω => ω v)) :=
  h.data.isGaussian_of_remainder_eq_zero (fun _ i f => h.remainder_zero i f) v

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
