module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion

/-!
# Positivity of folded words in the infinite free state
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open StatisticalMechanics

theorem Positive.finite (h : Positive X) (n : ℕ) :
    0 ≤ ∫ ω, X ω ∂(volumeLaw betaChi (box n) 0 (exterior 0)).toMeasure := by
  let F : C(SpinConfiguration 2, ℝ) := ⟨X, h.continuous⟩
  change 0 ≤ ∫ ω, F ω ∂(volumeLaw betaChi (box n) 0 (exterior 0)).toMeasure
  rw [integral_volumeLaw, finiteExpectation]
  refine div_nonneg ?_ (partition_pos (N := 2) betaChi (box n) 0).le
  simp_rw [weight_exp]
  have hc : Continuous (fill n) := continuous_fill _ _
  refine integral_mul_exp_nonneg (h.continuous.comp hc)
    ((exponent_positive n).continuous.comp hc) fun k => ?_
  exact (h.mul ((exponent_positive n).pow k)).nonneg n

theorem Positive.integral (h : Positive X) (hν : IsFreeBoundaryState betaChi ν) :
    0 ≤ ∫ ω, X ω ∂ν.toMeasure := by
  have ht := (isFreeBoundaryState_iff_tendsto betaChi ν (fun _ => exterior 0)).mp hν
  let F : C(SpinConfiguration 2, ℝ) := ⟨X, h.continuous⟩
  exact ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp ht)
    (.of_forall (fun n => h.finite n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
