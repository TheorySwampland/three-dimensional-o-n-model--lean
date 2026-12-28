module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-! Tensor modes adapted to quarter turns of the cubic frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

abbrev Mode := Fin 3 × Bool

def mode (a : Mode) : Tensor :=
  let i := (axes a.1).1
  let j := (axes a.1).2
  if a.2 then Matrix.single i j 1 + Matrix.single j i 1
  else Matrix.single i i 1 - Matrix.single j j 1

def component (a : Mode) (A : Tensor) : ℝ :=
  let i := (axes a.1).1
  let j := (axes a.1).2
  if a.2 then A i j else (A i i - A j j) / 3

theorem mode_symm (a : Mode) : (mode a).IsSymm := by
  change (mode a).transpose = mode a
  dsimp only [mode]
  split <;> simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_single,
    add_comm]

theorem mode_swap (k : Fin 3) : (axes k).1 ≠ (axes k).2 := by
  fin_cases k <;> decide

theorem weight_mode (a : Mode) (k : Fin 3) (s : Bool) :
    weight (mode a) k s =
      if a.2 then (if k = a.1 then (direction s : ℝ) else 0)
      else ((if k = (axes a.1).2 then 1 else 0) - (if k = (axes a.1).1 then 1 else 0)) := by
  rcases a with ⟨j,b⟩
  fin_cases j <;> cases b <;> fin_cases k <;>
    norm_num [weight, mode, axes, Matrix.trace, Fin.sum_univ_three, Matrix.single_apply]

theorem component_weight (A : Tensor) (k : Fin 3) (s : Bool) :
    ∑ a, component a A * weight (mode a) k s = weight A k s := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, component, weight_mode]
  fin_cases k <;>
    norm_num [weight, axes, Matrix.trace, Fin.sum_univ_three] <;> ring

theorem split_component (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ) (A : Tensor)
    (x : Point 2) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) :
    ∑ a, component a A * splitStress G Δ B h (mode a) x l y =
      splitStress G Δ B h A x l y := by
  simp only [splitStress, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← component_weight A k s, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
