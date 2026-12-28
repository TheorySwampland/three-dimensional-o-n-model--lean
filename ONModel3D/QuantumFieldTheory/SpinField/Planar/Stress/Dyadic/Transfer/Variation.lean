module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Boundary

/-! For each old sensor use either direct deletion or both changes of
prior. The cutoff can be chosen after summing the weighted variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior Matrix ProbabilityTheory

variable {I K : Type} [Fintype I] [Fintype K]
    {ν : Grid.Law} {S : I × Fin 2 → Observable} {T : K × Fin 2 → Observable}
    {V : I → Label → Fin 2 → Observable} {W : K → Label → Fin 2 → Observable}
    {r : ℕ} {L : ℝ}

/-- Total variation cost of switching to the actual Gibbs prior. -/
def boundaryDistance (ν : Grid.Law) (r : ℕ) (S : I × Fin 2 → Observable)
    (V : I → Label → Fin 2 → Observable) (i : I) (b : Label) : ℝ :=
  ∫ p, tvDist (scoreLaw ν S V i b p) (wallLaw (box (r - 1)) S V i b p)
    ∂ν.toMeasure.prod (Grid.noise I)

theorem wallScore_cost (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ i b j, IsBoundedObservable (V i b j))
    (r : ℕ) (i : I) (b : Label) (hL : 0 < L) :
    wallReading ν (noiseScore ν S V i b) r ≤
      L * boundaryDistance ν r S V i b + 2 * speedSq ν V i b / L := by
  have hS' := fun u => (hS u).1
  have hV' := fun i b j => (hV i b j).1
  have hi := fun j => (hV i b j).integrable ν
  have hd := (noiseScore_zero hS' hV' hi).1.sub
    (wallScore_integrable hν (box (r - 1)) hS hV i b)
  exact (noiseScore_wall_le hν hS' hV' hi hd).trans
    (wallScore_gap hν (box (r - 1)) hS hV i b hL)

/-- No deterministic classification by near or far is required. -/
def changeDistance (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (S : I × Fin 2 → Observable) (V : I → Label → Fin 2 → Observable)
    (T : K × Fin 2 → Observable) (W : K → Label → Fin 2 → Observable)
    (j : K) (b : Label) : ℝ :=
  min (eraseDistance ν e S V T W j b)
    (boundaryDistance ν r S V (e (some j)) b + boundaryDistance ν r T W j b)

omit [Fintype I] in
private theorem speed_nonneg (ν : Grid.Law)
    (V : I → Label → Fin 2 → Observable) (i : I) (b : Label) : 0 ≤ speedSq ν V i b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem change_cost (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ i b j, IsBoundedObservable (V i b j))
    (hT : ∀ u, IsBoundedObservable (T u)) (hW : ∀ i b j, IsBoundedObservable (W i b j))
    (r : ℕ) (e : Option K ≃ I) (j : K) (b : Label) (hL : 0 < L) :
    wallReading ν (scoreChange e ν S V T W (some j) b) r ≤
      L * changeDistance ν r e S V T W j b +
      2 * (speedSq ν V (e (some j)) b + speedSq ν W j b) / L := by
  have hS' := fun u => (hS u).1
  have hV' := fun i b j => (hV i b j).1
  have hT' := fun u => (hT u).1
  have hW' := fun i b j => (hW i b j).1
  have hi := fun k => (hV (e (some j)) b k).integrable ν
  have hj := fun k => (hW j b k).integrable ν
  rw [scoreChange, changeDistance, mul_min_of_nonneg _ _ hL.le, ← min_add_add_right]
  refine le_min ?_ ?_
  · refine (far_change hν r hS' hV' hT' hW' hi hj).trans
      ((noiseScore_erase e hS hV hT hW j b hL).trans (add_le_add le_rfl ?_))
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (add_nonneg (speed_nonneg ..) (speed_nonneg ..)) one_le_two) hL.le
  · refine ((preservesWall_state hν r).sub_le (noiseScore_zero hS' hV' hi).1
      (noiseScore_zero hT' hW' hj).1).trans ?_
    refine (add_le_add (wallScore_cost hν hS hV r (e (some j)) b hL)
      (wallScore_cost hν hT hW r j b hL)).trans_eq ?_
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table
end
