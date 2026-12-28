module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-!
# Reflection of the two new magnetic legs

The six unoriented directions permute. A direction containing the
time axis reverses its orientation. Its two new labels are identical,
so the reversal uses the unconditional reindexing of the kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Tower

namespace Charge.Magnetic.Mirror

open Insertion.Radial (Index color dir)

variable {m : ℕ}

def colors (i : Index) (l : Fin m → Fin 2 ⊕ Tensor) : Fin (m+2) → Fin 2 ⊕ Tensor :=
  Fin.cons (.inl (color i)) (Fin.cons (.inl (color i)) l)

def turn (i : Index) : Index :=
  (i.1, if i.1 = 0 then i.2.1 else !i.2.1, color i)

theorem turn_involutive : Function.Involutive turn := by
  rintro ⟨k,u,c⟩
  by_cases h : k = 0 <;> simp [turn,color,h]

theorem turn_dir (i : Index) :
    (Motion.coord 0).loc (dir i) = if i.1 = 0 then dir (turn i) else -dir (turn i) := by
  rcases i with ⟨k,u,c⟩
  funext j
  change (direction ((Motion.coord 0).2 j) : ℝ) * dir (k,u,c) ((Motion.coord 0).1 j) = _
  fin_cases k <;> cases u <;> fin_cases j <;>
    norm_num [Motion.coord,dir,turn,faceDirection,axes,axis,Pi.single_apply,direction]

theorem turn_weight (A : Tensor) (i : Index) :
    Stress.weight A (turn i).1 (turn i).2.1 =
      Stress.weight (cubeMatrix (Motion.coord 0).1 (Motion.coord 0).2 * A *
        (cubeMatrix (Motion.coord 0).1 (Motion.coord 0).2).transpose) i.1 i.2.1 := by
  rcases i with ⟨k,u,c⟩
  fin_cases k <;> cases u <;>
    norm_num [Stress.weight,Matrix.trace_fin_three,cubeMatrix_conjugate,Motion.coord,axes,
      turn,direction]

theorem turn_coefficient (Δ b t : ℝ) (s : Fin 3 × Fin 3) (i : Index) :
    Insertion.Radial.coefficient Δ b t (Insertion.pair s) (turn i) =
      tensorSign s * Insertion.Radial.coefficient Δ b t (Insertion.pair s) i := by
  rw [Insertion.Radial.coefficient,turn_weight,coord_conjugate,Stress.weight_smul,Insertion.Radial.coefficient,mul_left_comm]

theorem reflect_add (ρ : ℝ) (x y : Point 2) :
    reflect ρ (x+y) = reflect ρ x + (Motion.coord 0).loc y := by
  funext i
  change _ = reflect ρ x i + (direction ((Motion.coord 0).2 i) : ℝ) * y ((Motion.coord 0).1 i)
  by_cases h : i = 0
  · subst i
    simp [reflect,Motion.coord,direction]
    ring
  simp [reflect,Motion.coord,direction,h]

theorem reflect_sub (ρ : ℝ) (x y : Point 2) :
    reflect ρ (x-y) = reflect ρ x - (Motion.coord 0).loc y := by
  rw [sub_eq_add_neg,reflect_add,map_neg,sub_eq_add_neg]

theorem swap_pair (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (Δ b : ℝ) (i : Index)
    (x v : Point 2) (l : Fin m → Fin 2 ⊕ Tensor) (y : Config 2 m) :
    Multiple.kernel ν z Δ b (m+2) (colors i l)
        (Fin.cons (x-v) (Fin.cons (x+v) y)) =
      Multiple.kernel ν z Δ b (m+2) (colors i l)
        (Fin.cons (x+v) (Fin.cons (x-v) y)) := by
  have he := Multiple.kernel_reindex ν z Δ b (colors i l)
    (Fin.cons (x+v) (Fin.cons (x-v) y)) (Equiv.swap 0 1)
  exact (congrArg₂ (Multiple.kernel ν z Δ b (m+2))
    (Matrix.cons_cons_comp_swap_zero_one (.inl (color i)) (.inl (color i)) l)
    (Matrix.cons_cons_comp_swap_zero_one (x+v) (x-v) y)).symm.trans he

theorem kernel_reflected (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (Δ b t ρ : ℝ) (i : Index) (x : Point 2)
    (l : Fin m → Fin 2 ⊕ Tensor) (y : Config 2 m) :
    Multiple.kernel ν z Δ b (m+2) (colors i l)
      (Fin.cons (reflect ρ (x + t • dir i)) (Fin.cons (reflect ρ (x - t • dir i)) y)) =
      Multiple.kernel ν z Δ b (m+2) (colors (turn i) l)
        (Multiple.pair t (reflect ρ x,y) (turn i)) := by
  rw [reflect_add,reflect_sub,map_smul,turn_dir]
  split
  · rfl
  · rw [smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    exact swap_pair ν z Δ b i _ _ l y

theorem pairing_reflected (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (Δ b t ρ : ℝ) (s : Fin 3 × Fin 3) (x : Point 2)
    (l : Fin m → Fin 2 ⊕ Tensor) (y : Config 2 m) :
    (∑ i, Insertion.Radial.coefficient Δ b t (Insertion.pair s) i *
      Multiple.kernel ν z Δ b (m+2) (colors i l)
        (Fin.cons (reflect ρ (x + t • dir i)) (Fin.cons (reflect ρ (x - t • dir i)) y))) =
      tensorSign s * ∑ i, Insertion.Radial.coefficient Δ b t (Insertion.pair s) i *
        Multiple.kernel ν z Δ b (m+2) (colors i l) (Multiple.pair t (reflect ρ x,y) i) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Function.Involutive.toPerm turn turn_involutive) _ _ fun i => ?_
  change _ = tensorSign s * (Insertion.Radial.coefficient Δ b t (Insertion.pair s) (turn i) *
    Multiple.kernel ν z Δ b (m+2) (colors (turn i) l) (Multiple.pair t (reflect ρ x,y) (turn i)))
  rw [kernel_reflected,← mul_assoc,← turn_coefficient, turn_involutive i]

end Charge.Magnetic.Mirror
end Tower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
