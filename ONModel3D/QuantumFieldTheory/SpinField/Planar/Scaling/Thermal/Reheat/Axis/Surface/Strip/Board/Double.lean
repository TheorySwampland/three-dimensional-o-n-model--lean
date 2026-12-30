module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Vertical.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Horizontal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! Horizontal bonds and the open angular layer of a double at fixed temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double

open Matrix Finset
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator Classical

variable (β : Length.Band)
variable {X : Type} (d : Double X)

def bond (n : ℕ) (a b : Angular.Bits n) : ℝ :=
  Kernel.bond (β : ℝ) (Angular.canonical n a) (Angular.canonical n b)

theorem bond_comm (n : ℕ) (a b : Angular.Bits n) : bond β n a b = bond β n b a := by
  rw [bond,bond,Kernel.bond,Kernel.bond,real_inner_comm]

def internal (n : ℕ) (j : Fin 2) (u : d.SpinTable n) (x : X) : ℝ :=
  if d.side x = false ∧ d.side (d.step j x) = false then
    bond β n (u (d.origin x)) (u (d.origin (d.step j x))) else 1

variable (n : ℕ)

private theorem split (u v : d.SpinTable n) (j : Fin 2) (x : X) :
    let s := Layer.unfoldPair _ d.side d.rev d.flip d.involutive (u,v)
    bond β n (s x) (s (d.step j x)) =
      internal β d n j u x * internal β d n j v (d.reverseEdge j x) *
        (if d.side (d.step j x) ≠ d.side x then bond β n (u (d.origin x)) (v (d.origin x))
          else 1) := by
  dsimp only
  have he (h : d.side (d.step j x) ≠ d.side x) : d.origin (d.step j x) = d.origin x := by
    rw [d.bridge j x h,d.origin_rev]
  rw [Planar.Recovery.Plane.Balance.Heat.Board.Double.read,
    Planar.Recovery.Plane.Balance.Heat.Board.Double.read,internal,internal]
  simp only [Planar.Recovery.Plane.Balance.Heat.Board.Double.reverseEdge,Equiv.coe_fn_mk,d.reverse,d.flip,d.origin_rev]
  cases hx : d.side x <;> cases hy : d.side (d.step j x)
  · simp
  · simp [he (by simp [hx,hy])]
  · simp [he (by simp [hx,hy]),bond_comm β n (v (d.origin x))]
  · simp [bond_comm β n (v (d.origin x))]

variable [Fintype X]

theorem horizontal (u v : d.SpinTable n) (j : Fin 2) :
    let s := Layer.unfoldPair _ d.side d.rev d.flip d.involutive (u,v)
    (∏ x, bond β n (s x) (s (d.step j x))) =
      (∏ x, internal β d n j u x) * (∏ x, internal β d n j v x) *
        Kernel.vertical (β : ℝ) (Angular.canonical n) (u ∘ d.bind j) (v ∘ d.bind j) := by
  dsimp only
  simp only [split,Finset.prod_mul_distrib,(d.reverseEdge j).prod_comp]
  rw [← Finset.prod_filter]
  exact congrArg (_ * ·) (Finset.prod_subtype (p := fun x => d.side (d.step j x) ≠ d.side x)
    _ (by simp) (fun x => bond β n (u (d.origin x)) (v (d.origin x))))

def diagonal (d : Double X) (n : ℕ) (u : d.SpinTable n × d.SpinTable n) : ℝ :=
  (Fintype.card (d.SpinTable n) : ℝ)⁻¹ *
    Kernel.half (β : ℝ) (Angular.canonical n) (d.step 0) (d.step 1) (d.joined n u)

def weight (u : d.SpinTable n) : ℝ :=
  (Fintype.card (d.SpinTable n) : ℝ)⁻¹ *
    (∏ x, internal β d n 0 u x) * (∏ x, internal β d n 1 u x)

def layer (y : d.Ports n 1 × d.Ports n 0) : Matrix (d.SpinTable n) (d.SpinTable n) ℝ :=
  Layer.layer (weight β d n) (Layer.legs β n) (Layer.openLegs β n (d.bind 1) (d.bind 0)) y

theorem layer_hermitian (y : d.Ports n 1 × d.Ports n 0) : (layer β d n y).IsHermitian :=
  Layer.hermitian _ _ _ _

theorem weight_eq (u v : d.SpinTable n) :
    weight β d n u * weight β d n v *
      (∑ i, Layer.openLegs β n (d.bind 1) (d.bind 0) u i *
        Layer.openLegs β n (d.bind 1) (d.bind 0) v i) =
    diagonal β d n (u,v)^2 := by
  refine (congrArg (weight β d n u * weight β d n v * ·)
    (Eq.trans ?_ (Layer.openLegs_eq β n (d.bind 1) (d.bind 0) u v))).trans ?_
  · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [diagonal,mul_pow,pow_two (Kernel.half ..),
    Cycle.half_mul_half,Finset.prod_mul_distrib]
  have ht (j : Fin 2) := horizontal β d n u v j
  simp only [bond] at ht
  unfold Planar.Recovery.Plane.Balance.Heat.Board.Double.joined
  rw [ht 0,ht 1,weight,weight]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double
end
