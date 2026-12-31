module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Record
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs


/-! Use one real basis of the full finite local coefficient
algebra. The recurrence is applied after all jet coefficients have
been taken, so its denominator is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Finset Module Network.Flow
open scoped Classical

variable {κ J X ι : Type} [CommRing J] [Algebra ℝ J] [AddCommGroup X] [Module J X]
    [Fintype ι] (e : Basis ι ℝ (κ → J)) (a : Mark.Chain κ J X)
    (L : Dual ℝ J) (x : X) (O : X →ₗ[J] J)

def block (i j : ι) (n : ℕ) := e.coord i (a.D (a.step n (e j)))

def input (i : ι) (n : ℕ) := e.coord i (a.D (a.G (a.marked n x)))

def output (i : ι) (n : ℕ) := L (a.edge O n (e i))

def reading (n : ℕ) := L (O (a.marked n x))

def wire (i : ι) (n : ℕ) := e.coord i (a.signal x (n+1))

theorem coordinates (Y : (κ → J) →ₗ[J] J) (y : κ → J) :
    L (Y y) = ∑ j, L (Y (e j)) * e.coord j y := by
  have h := congrArg (fun z => L (Y z)) (e.sum_repr y)
  simp only [map_sum,← Basis.coord_apply,LinearMap.map_smul_of_tower,map_smul,smul_eq_mul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem block_step (i : ι) (n : ℕ) (y : κ → J) :
    e.coord i (a.D (a.step n y)) = ∑ j, block e a i j n * e.coord j y := by
  have h := congrArg (fun z => e.coord i (a.D (a.step n z))) (e.sum_repr y)
  simp only [map_sum,← Basis.coord_apply,LinearMap.map_smul_of_tower,map_smul,smul_eq_mul] at h
  exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem wire_step (i : ι) (n : ℕ) :
    wire e a x i n = input e a x i n + ∑ j, delay (block e a i j) (wire e a x j) n := by
  rw [wire,Mark.Chain.signal,Mark.Chain.row,a.unfold_step,map_add,map_sum,map_add,map_sum,
    map_add,map_sum]
  unfold delay
  rw [Finset.sum_comm (s := Finset.univ)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m hm => ?_)
  have he : n-m = n-(m+1)+1 := by have := mem_range.mp hm; omega
  rw [he]
  exact block_step e a i m _

theorem solution :
    solves (block e a) (input e a x) (output e a L O) (reading a L x O)
      (fun n => L (a.read O x (n+1))) := by
  refine ⟨wire e a x,wire_step e a x,fun n => ?_⟩
  dsimp only
  rw [a.observe,map_add,map_sum]
  unfold delay
  rw [Finset.sum_comm (s := Finset.univ)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m hm => ?_)
  have he : n-m = n-(m+1)+1 := by have := mem_range.mp hm; omega
  rw [he]
  exact coordinates e L (a.edge O m) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
