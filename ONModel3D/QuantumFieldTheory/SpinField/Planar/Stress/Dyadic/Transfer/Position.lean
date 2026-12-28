module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cancellation

/-! The first-order part of the affine table is a finite sum of
posterior scores. Noise integration is performed with the original
law and no pointwise bounds on the Gaussian reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior

variable {I : Type} [Fintype I] {x : I → Point 2}
    {ν : Grid.Law} {S : I × Fin 2 → Observable}
    {V : I → Label → Fin 2 → Observable}

def positionAverage (x : I → Point 2) (ν : Grid.Law)
    (S : I × Fin 2 → Observable) (V : I → Label → Fin 2 → Observable)
    (J : Jet) : Observable :=
  fun σ => ∫ ξ, (ofPosterior x ν S V (fun u => S u σ + ξ u)).positionSum J ∂Grid.noise I

/-- One row of the position sum. -/
def row (x : Point 2) (J : Jet) (X : Label → Observable) : Observable :=
  ∑ b, value (globalProbe x b) (J x) • X b

theorem row_sub (x : Point 2) (J : Jet) (X Y : Label → Observable) :
    row x J (fun b => X b - Y b) = row x J X - row x J Y := by
  simp only [row, smul_sub, Finset.sum_sub_distrib]

theorem positionAverage_eq (x : I → Point 2) (J : Jet) (σ : SpinConfiguration 2)
    (hi : ∀ i b, Integrable (fun ξ => sampledScore ν S V i b (σ, ξ)) (Grid.noise I)) :
    positionAverage x ν S V J σ =
      (∑ i, row (x i) J (noiseScore ν S V i)) σ := by
  let u := fun i b => value (globalProbe (x i) b) (J (x i))
  have hh (i : I) (b : Label) : Integrable (fun ξ =>
      u i b * sampledScore ν S V i b (σ, ξ)) (Grid.noise I) := (hi i b).const_mul _
  change (∫ ξ, ∑ i, ∑ b, u i b * sampledScore ν S V i b (σ, ξ) ∂Grid.noise I) = _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ => hh i b]
  simp only [row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun b _ => hh i b]
  simp only [integral_const_mul]
  rfl

theorem positionAverage_ae (x : I → Point 2) (J : Jet)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure) :
    positionAverage x ν S V J =ᵐ[ν.toMeasure] ∑ i, row (x i) J (noiseScore ν S V i) := by
  have he : ∀ᵐ σ ∂ν.toMeasure, ∀ i b,
      Integrable (fun ξ => sampledScore ν S V i b (σ, ξ)) (Grid.noise I) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun b =>
      (sampledScore_zero hS hV (hi i b)).1.prod_right_ae
  filter_upwards [he] with σ hσ using positionAverage_eq x J σ hσ

variable {K : Type} [Fintype K] {y : K → Point 2}
    {T : K × Fin 2 → Observable} {W : K → Label → Fin 2 → Observable}

/-- `none` denotes the inserted position, whose smaller-table score is zero. -/
def scoreChange (e : Option K ≃ I) (ν : Grid.Law)
    (S : I × Fin 2 → Observable) (V : I → Label → Fin 2 → Observable)
    (T : K × Fin 2 → Observable) (W : K → Label → Fin 2 → Observable) :
    Option K → Label → Observable
  | none => noiseScore ν S V (e none)
  | some j => fun b => noiseScore ν S V (e (some j)) b - noiseScore ν T W j b

theorem positionAverage_change_ae (e : Option K ≃ I) (J : Jet)
    (hy : ∀ j, y j = x (e (some j)))
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure)
    (hj : ∀ i b j, Integrable (W i b j) ν.toMeasure) :
    positionAverage x ν S V J - positionAverage y ν T W J =ᵐ[ν.toMeasure]
      ∑ i, row (x (e i)) J (scoreChange e ν S V T W i) := by
  refine ((positionAverage_ae x J hS hV hi).sub
    (positionAverage_ae y J hT hW hj)).trans ?_
  apply Filter.EventuallyEq.of_eq
  rw [← e.sum_comp (fun i => row (x i) J (noiseScore ν S V i)), Fintype.sum_option,
    Fintype.sum_option, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rw [hy, scoreChange, row_sub]

theorem scoreChange_integrable (e : Option K ≃ I)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ i b j, Measurable (W i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure)
    (hj : ∀ i b j, Integrable (W i b j) ν.toMeasure)
    (i : Option K) (b : Label) : Integrable (scoreChange e ν S V T W i b) ν.toMeasure := by
  cases i with
  | none => exact (noiseScore_zero hS hV (hi (e none) b)).1
  | some j =>
    exact (noiseScore_zero hS hV (hi (e (some j)) b)).1.sub (noiseScore_zero hT hW (hj j b)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table
end
