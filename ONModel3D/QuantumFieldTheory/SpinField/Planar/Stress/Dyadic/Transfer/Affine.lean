module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Variation

/-! A single truncation level suffices on the whole table. The count
and lengths of the rows are retained inside the estimates, allowing
an average over random plans before the level is optimized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior Matrix

variable {I K : Type} [Fintype I] [Fintype K]
    {ν : Grid.Law} {x : I → Point 2} {y : K → Point 2}
    {S : I × Fin 2 → Observable} {T : K × Fin 2 → Observable}
    {V : I → Label → Fin 2 → Observable} {W : K → Label → Fin 2 → Observable}
    {r : ℕ} {E L : ℝ} {X : Observable}

def affineCost (y : K → Point 2) (A : Tensor) (d : K → Label → ℝ) : ℝ :=
  ∑ j, ∑ b : Fin 3, |(A *ᵥ y j) b| * d j (0,b)

def speedCost (ν : Grid.Law) (e : Option K ≃ I) (V : I → Label → Fin 2 → Observable)
    (W : K → Label → Fin 2 → Observable) (j : K) (b : Label) : ℝ :=
  2 * (speedSq ν V (e (some j)) b + speedSq ν W j b)

theorem affineCost_combine (y : K → Point 2) (A : Tensor)
    (d g : K → Label → ℝ) (L : ℝ) :
    affineCost y A (fun j b => L * d j b + g j b / L) =
      L * affineCost y A d + affineCost y A g / L := by
  simp only [affineCost, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

theorem change_affine (e : Option K ≃ I) (A : Tensor) (hν : IsFreeBoundaryState betaChi ν)
    (hz : x (e none) = 0) (hy : ∀ j, y j = x (e (some j)))
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ i b j, IsBoundedObservable (V i b j))
    (hT : ∀ u, IsBoundedObservable (T u)) (hW : ∀ i b j, IsBoundedObservable (W i b j))
    (hX : Integrable X ν.toMeasure)
    (he : (∫ σ, |X σ - (positionAverage x ν S V (affineJet A) σ -
      positionAverage y ν T W (affineJet A) σ)| ∂ν.toMeasure) ≤ E)
    (r : ℕ) (hL : 0 < L) :
    wallReading ν X r ≤ E +
      (L * affineCost y A (changeDistance ν r e S V T W) + affineCost y A (speedCost ν e V W) / L) := by
  rw [← affineCost_combine]
  exact position_change_centered e A hν hz hy
    (fun u => (hS u).1) (fun i b j => (hV i b j).1)
    (fun u => (hT u).1) (fun i b j => (hW i b j).1)
    (fun i b j => (hV i b j).integrable ν) (fun i b j => (hW i b j).integrable ν)
    hX he (fun j b => change_cost hν hS hV hT hW r e j (0,b) hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table
end
