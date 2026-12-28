module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.RawArray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ShiftSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
import Mathlib.Tactic.Ring

/-!
# First moments under a change of marked cell

The vector index is permuted and acquires its coordinate sign.
The internal average is taken on each complete first moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory

variable {ν : Grid.Law} {r : ℕ} {W : Site → Observable} {H : ℝ}

private theorem bounded_sum {s : Finset Site} (h : ∀ u ∈ s, IsBoundedObservable (W u)) :
    IsBoundedObservable (∑ u ∈ s, W u) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .of_continuous continuous_const
  | @insert u s hu ih =>
    rw [Finset.sum_insert hu]
    exact (h u (Finset.mem_insert_self _ _)).add (ih fun v hv => h v (Finset.mem_insert_of_mem hv))

theorem RawArrayBound.first_bounded (h : RawArrayBound ν r W H) (i : Fin 3) :
    IsBoundedObservable (first r W i) :=
  bounded_sum (W := fun u => (u i : ℝ) • W u) fun u hu => (h.bounded u hu).smul _

theorem RawArrayBound.first_support (h : RawArrayBound ν r W H) (i : Fin 3) :
    DependsOn (first r W i) (box r : Set Site) := by
  intro σ τ he
  simp only [first, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun u hu => congrArg ((u i : ℝ) • ·) ((h.localize u hu).dependsOn he)

private theorem average_smul (a : ℝ) (X : Observable) :
    internalAverage (a • X) = a • internalAverage X := by
  funext σ
  simp only [internalAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem first_projectArray (p : Part) (h : ∀ u ∈ box r, IsBoundedObservable (W u)) (i : Fin 3) :
    first r (projectArray p W) i =
      ∑ g : CubeAction, (cellWeight p g * (direction (g.2 i) : ℝ)) •
        (fun σ => internalAverage (first r W (g.1 i)) (σ ∘ permuteCell g)) := by
  funext σ
  simp only [first, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projectArray, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  conv_lhs => rw [← sum_permuteCell g r]
  have hh (u) (hu : u ∈ box r) : IsBoundedObservable ((u (g.1 i) : ℝ) • W u) := (h u hu).smul _
  rw [average_box_sum hh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he : (permuteCell g u i : ℝ) = (direction (g.2 i) : ℝ) * (u (g.1 i) : ℝ) := by
    change ((direction (g.2 i) * u (g.1 i) : ℤ) : ℝ) = _
    rw [Int.cast_mul]
  rw [he, Equiv.symm_apply_apply, average_smul, Pi.smul_apply, smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
