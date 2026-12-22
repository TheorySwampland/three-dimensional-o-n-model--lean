module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold

/-! The same-component fourth cumulant is nonpositive in the infinite
free XY law at every nonnegative coupling. Each of the three deficits
comes from one orthogonal-component covariance (`switch/identity.md`,
(3)). No hypothesis on the separation of the four sites is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Critical Critical.Cut MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {β : ℝ}

theorem mixed_pair_le (hs : IsSpinSymmetric ν) (ho : OppositeAxes ν i j)
    (k : Fin N) (a b c d : Site) :
    (∫ σ, cross i i a b σ * cross j j c d σ ∂ν.toMeasure) ≤
      (∫ σ, (σ a).val k * (σ b).val k ∂ν.toMeasure) *
      (∫ σ, (σ c).val k * (σ d).val k ∂ν.toMeasure) := by
  have h := ho 2 2 ![a,b] ![c,d]
  rw [spinMoment_append,spinMoment,spinMoment] at h
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  rw [axis_pair_exchange hs i k a b,axis_pair_exchange hs j k c d] at h
  exact h

theorem axis_four_le (hs : IsSpinSymmetric ν) (ho : OppositeAxes ν i j) (hij : i ≠ j)
    (k : Fin N) (a b c d : Site) :
    (∫ σ, (σ a).val k * (σ b).val k * (σ c).val k * (σ d).val k ∂ν.toMeasure) ≤
      (∫ σ, (σ a).val k * (σ b).val k ∂ν.toMeasure) *
        (∫ σ, (σ c).val k * (σ d).val k ∂ν.toMeasure) +
      (∫ σ, (σ a).val k * (σ c).val k ∂ν.toMeasure) *
        (∫ σ, (σ b).val k * (σ d).val k ∂ν.toMeasure) +
      (∫ σ, (σ a).val k * (σ d).val k ∂ν.toMeasure) *
        (∫ σ, (σ b).val k * (σ c).val k ∂ν.toMeasure) := by
  have he := axis_four_identity hs hij a b c d
  rw [axis_four_exchange hs k i]
  refine le_trans (le_of_eq ?_) (add_le_add
    (add_le_add (mixed_pair_le hs ho k a b c d) (mixed_pair_le hs ho k a c b d))
    (mixed_pair_le hs ho k a d b c))
  refine Eq.trans ?_ he
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_assoc _ _ _)

/-- The four positions are independent labels, including when they coincide. -/
theorem freeState_four_le (hβ : 0 ≤ β) (i : Fin 2) (a b c d : Site) :
    (∫ σ, (σ a).val i * (σ b).val i * (σ c).val i * (σ d).val i ∂(XY.freeState β).toMeasure) ≤
      (∫ σ, (σ a).val i * (σ b).val i ∂(XY.freeState β).toMeasure) *
        (∫ σ, (σ c).val i * (σ d).val i ∂(XY.freeState β).toMeasure) +
      (∫ σ, (σ a).val i * (σ c).val i ∂(XY.freeState β).toMeasure) *
        (∫ σ, (σ b).val i * (σ d).val i ∂(XY.freeState β).toMeasure) +
      (∫ σ, (σ a).val i * (σ d).val i ∂(XY.freeState β).toMeasure) *
        (∫ σ, (σ b).val i * (σ c).val i ∂(XY.freeState β).toMeasure) :=
  axis_four_le (spinSymmetric_of_isotropic (XY.freeState_isotropic hβ))
    (freeState_opposite hβ) (by decide) i a b c d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
