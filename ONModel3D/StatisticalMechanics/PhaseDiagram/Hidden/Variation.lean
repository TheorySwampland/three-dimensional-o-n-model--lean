module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutWard

/-! The single-site coordinate pair in the radial integration by parts
of continuity/resample.md, lines 124–134. Differentiate the product of
two coordinates at the same site under the local rotation of CutWard. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory Infrared
open QuantumFieldTheory.SpinField.Critical.Cut

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The other endpoint of a bond incident to x. -/
def far (x : Site) (e : Site × Fin 3) : Site := if e.1 = x then target e else e.1

private theorem hasDerivAt_pair (hij : i ≠ j) (x : Site) (t : ℝ) (σ : SpinConfiguration N) :
    HasDerivAt (fun r => cross i j x x (flow (generator i j) (speed {x}) r σ))
      (realPart j i x x (flow (generator i j) (speed {x}) t σ)) t := by
  let B := generator i j
  let v := (flow B (speed {x}) t σ x).val
  have hd (k : Fin N) :
      HasDerivAt (fun r => (flow B (speed {x}) r σ x).val k) (B.op v k) t := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_flow B (speed {x}) t σ x)).congr_deriv ?_
    rw [speed_apply,ite_eq_left (Finset.mem_singleton_self x),one_smul]
    rfl
  have hj : B.op v j = -v i := by
    simp [B,generator,planeGenerator_apply,EuclideanSpace.inner_single_left,hij.symm]
  refine ((hd i).mul (hd j)).congr_deriv ?_
  change B.op v i * v j + v i * B.op v j = v j * v j - v i * v i
  rw [hj,show B.op v i = v j from generator_first hij _,mul_neg,sub_eq_add_neg]

theorem pair_variation (hg : IsGibbsState β ν) (hij : i ≠ j) (x : Site) :
    (∫ σ, ((σ x).val j ^ 2 - (σ x).val i ^ 2) ∂ν.toMeasure) =
      β * ∫ σ, ∑ e ∈ incidentBonds {x},
        (((σ x).val i)^2 * ((σ x).val j * (σ (far x e)).val j) -
        ((σ x).val j)^2 * ((σ x).val i * (σ (far x e)).val i)) ∂ν.toMeasure := by
  have hw := gibbs_variation hg (generator i j) (speed {x})
    (continuous_cross i j x x) (continuous_realPart j i x x) (hasDerivAt_pair hij x)
  simp only [QuantumFieldTheory.SpinField.Critical.Cut.realPart,cross,← sq] at hw
  rw [hw]
  apply congrArg (β * ·)
  apply integral_congr_ae
  filter_upwards with σ
  rw [score,speed_support,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [generator_current]
  simp only [mem_incident,Finset.mem_singleton] at he
  by_cases h₁ : e.1 = x
  · by_cases h₂ : target e = x <;>
      simp [difference,speed_apply,current,cross,far,h₁,h₂] <;> ring
  · have h₂ := he.resolve_left h₁
    simp [difference,speed_apply,current,cross,far,h₁,h₂]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
