module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project

/-!
# Projection bounds in the free prediction seminorm

The total absolute weight of a cubic matrix element is independent of
both the support radius and the observation scale. This gives one constant
for all probes in a chosen polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {ι : Type}

theorem IsBoundedObservable.finsetSum (F : ι → Observable)
    (h : ∀ i, IsBoundedObservable (F i)) (s : Finset ι) : IsBoundedObservable (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .of_continuous continuous_const
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem prediction_finsetSum_le (n : ℕ) (F : ι → Observable)
    (h : ∀ i, IsBoundedObservable (F i)) (s : Finset ι) :
    prediction (∑ i ∈ s, F i) n ≤ ∑ i ∈ s, prediction (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prediction, finiteExpectation]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (prediction_add_le (h i) (.finsetSum F h s) n).trans (add_le_add le_rfl ih)

/-- Total absolute matrix-element weight for the two fixed polarizations. -/
def projectionCost (c : Part) (A : Tensor) : ℝ :=
  |projectCoefficient c| * ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
    |contraction (polarization c) (cubeMatrix π s * A * (cubeMatrix π s).transpose)|

theorem projectionCost_nonneg (c : Part) (A : Tensor) : 0 ≤ projectionCost c A := by
  unfold projectionCost
  positivity

theorem prediction_projectAlong_le {X : Observable} (hX : IsBoundedObservable X)
    (c : Part) (A : Tensor) (n : ℕ) :
    prediction (projectAlong c A X) n ≤ projectionCost c A * prediction X n := by
  let F (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Observable :=
    contraction (polarization c) (cubeMatrix π s * A * (cubeMatrix π s).transpose) •
      (fun σ => X (σ ∘ signedPermutation π (direction ∘ s)))
  have hf (π s) : IsBoundedObservable (F π s) :=
    (hX.reindex (signedPermutation π (direction ∘ s))).smul _
  have hsum (π) : IsBoundedObservable (∑ s, F π s) := .finsetSum _ (hf π) _
  have he : projectAlong c A X = projectCoefficient c • ∑ π, ∑ s, F π s := by
    funext σ
    simp only [projectAlong_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, F]
  rw [he, prediction_smul, projectionCost, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (prediction_finsetSum_le n _ hsum Finset.univ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun π _ => (prediction_finsetSum_le n _ (hf π) Finset.univ).trans_eq ?_
  simp only [F, prediction_smul, prediction_signedPermutation, Finset.sum_mul]

theorem prediction_project_le {X : Observable} (hX : IsBoundedObservable X)
    (c : Part) (n : ℕ) :
    prediction (project c X) n ≤ projectionCost c (polarization c) * prediction X n := by
  rw [← projectAlong_polarization]
  exact prediction_projectAlong_le hX _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
