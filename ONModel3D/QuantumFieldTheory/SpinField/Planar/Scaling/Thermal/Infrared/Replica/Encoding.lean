module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Transfer

/-! Relabel a finite collection of charge assignments by a
single ordinal. All sums keep the original assignment at every
occurrence of that label in the two copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (Charge)
open NonGaussian.Dipole (corr corr_inv)
open scoped Topology

variable {J I : Type} [Fintype J] [Fintype I]

def toTable (q : J → Word) (u : J → ℝ) : Table where
  size := Fintype.card J
  word := q ∘ (Fintype.equivFin J).symm
  weight := u ∘ (Fintype.equivFin J).symm

theorem toTable_positive (q : J → Word) {u : J → ℝ} (h : ∀ j, 0 ≤ u j) :
    (toTable q u).Positive := fun _ => h _

theorem toTable_read (q : J → Word) (u : J → ℝ) (v : Word → ℝ) :
    (toTable q u).read v = ∑ j, u j * v (q j) :=
  (Fintype.equivFin J).symm.sum_comp (fun j => u j * v (q j))

variable (q : J → Word) (u : J → ℝ) (p : I → Word) (a : I → ℝ)
    (ν : Collision.State) (v : Word → ℝ)

theorem toTable_first :
    (toTable q u).first (toTable p a) ν v =
      ∑ j, u j * ∑ i, a i *
        (Compute.pair v (q j) (p i) * corr ν (p i) -
          v (p i) * pair ν (q j) (p i)) := by
  simp only [Table.first,toTable,Compute.first,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Compute.diagonal]
  rw [← (Fintype.equivFin J).symm.sum_comp (fun j => u j * ∑ i, a i *
    (Compute.pair v (q j) (p i) * corr ν (p i) - v (p i) * pair ν (q j) (p i)))]
  refine Finset.sum_congr rfl fun j _ => congrArg (u ((Fintype.equivFin J).symm j) * ·) ?_
  exact (Fintype.equivFin I).symm.sum_comp fun i => a i *
    (Compute.pair v (q ((Fintype.equivFin J).symm j)) (p i) * corr ν (p i) -
      v (p i) * pair ν (q ((Fintype.equivFin J).symm j)) (p i))

theorem toTable_second :
    (toTable q u).second (toTable p a) ν v =
      ∑ j, u j * ∑ i, ∑ k, a i * a k *
        Compute.response (corr ν) (q j) (p i*p k) (p i/p k) v := by
  let Y (j : J) (i k : I) := a i * a k *
    Compute.response (corr ν) (q j) (p i*p k) (p i/p k) v
  simp only [Table.second,toTable,Compute.second,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul]
  rw [← (Fintype.equivFin J).symm.sum_comp (fun j => u j * ∑ i, ∑ k, Y j i k)]
  refine Finset.sum_congr rfl fun j _ => congrArg (u ((Fintype.equivFin J).symm j) * ·) ?_
  rw [← (Fintype.equivFin I).symm.sum_comp (fun i => ∑ k, Y ((Fintype.equivFin J).symm j) i k)]
  exact Finset.sum_congr rfl fun i _ =>
    (Fintype.equivFin I).symm.sum_comp (Y ((Fintype.equivFin J).symm j)
      ((Fintype.equivFin I).symm i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
