module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound

/-! # Transfer of prediction errors under cubic rotations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

theorem orbitSum_sub (A : Tensor) (c : Part) (X Y : Observable) :
    orbitSum A c X - orbitSum A c Y = orbitSum A c (X - Y) := by
  funext σ
  simp only [Pi.sub_apply, orbitSum, mul_sub, Finset.sum_sub_distrib]

/-- The price for reconstructing the whole tensor is independent of scale and width. -/
theorem prediction_orbitSum_le {X : Observable} (hX : IsBoundedObservable X)
    (A : Tensor) (c : Part) (n : ℕ) :
    prediction (orbitSum A c X) n ≤ (∑ k, |orbitWeight A c k|) * prediction X n := by
  let F (k : Fin 3) : Observable := orbitWeight A c k • (fun σ => X (σ ∘
    signedPermutation (facePermutation k) (direction ∘ fun _ => true)))
  have hf (k : Fin 3) : IsBoundedObservable (F k) :=
    (hX.reindex _).smul _
  have he : orbitSum A c X = ∑ k, F k := by
    funext σ
    simp only [orbitSum, Finset.sum_apply, F, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine (prediction_finsetSum_le n F hf Finset.univ).trans_eq ?_
  simp only [F, prediction_smul, prediction_signedPermutation, Finset.sum_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
