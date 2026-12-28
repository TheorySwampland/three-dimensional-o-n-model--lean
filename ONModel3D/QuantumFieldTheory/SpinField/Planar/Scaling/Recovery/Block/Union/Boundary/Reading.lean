module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Reading

/-! On the chosen board the magnetic observation is exactly the sum of its
two coordinate readings, including the prescribed magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open Recovery.Smooth (board board_row)
open Block.Smooth (fine fine_le on_board)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : Spacing} {k : ℕ} {A : ℝ}
variable {f : SpinTest 2}

def Supported (k : ℕ) (f : SpinTest 2) : Prop :=
  ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (k:ℝ)+1

def weights (z : Spacing → Spacing) (a : Spacing) (f : SpinTest 2)
    (i : Fin (2:ℕ+).val) (x : Site) :=
  (a.val^3 * (z a).val) * f (location a x) i

theorem vanished (hf : Supported k f) (a : Spacing) {x : Site}
    (hx : x ∉ board (fine k a)) : f (location a x) = 0 := by
  by_contra h
  exact hx (on_board (hf _ (subset_tsupport _ h)))

theorem reading (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (hf : Supported k f) (σ : SpinConfiguration 2) :
    ((z a).val • S a σ) f =
      ∑ i, weightedSpin (board (fine k a)) (weights z a f i) σ i := by
  rw [← sum_component_project f, map_sum, sum_component_project]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightedSpin_apply]
  have ht : HasSum (fun x => weights z a f i x * (σ x).val i)
      (((z a).val • S a σ) (componentTest i (projectTest i f))) := by
    refine ((lattice_scaled hS z a).2 σ _).congr_fun fun x => ?_
    rw [inner_componentTest, projectTest_apply, ← mul_assoc]
    rfl
  refine ht.unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  simp [weights,vanished hf a hx]

theorem mass_sum (hf : Supported k f) (a : Spacing) :
    (∑' x : Site, a.val^3 * ‖f (location a x)‖^2) =
      a.val^3 * ∑ x ∈ board (fine k a), ‖f (location a x)‖^2 := by
  rw [Finset.mul_sum]
  exact (hasSum_sum_of_ne_finset_zero fun x hx => by simp [vanished hf a hx]).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary
end
