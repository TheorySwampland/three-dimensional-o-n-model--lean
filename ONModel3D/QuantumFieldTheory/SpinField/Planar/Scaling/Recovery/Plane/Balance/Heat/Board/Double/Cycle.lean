module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Diagonal
import Mathlib.Tactic.Ring

/-! Trace the flagged word over physical spin assignments. Every
site has one uniform pair measure and one outgoing time bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator
open scoped Classical

def mass (n : ℕ) : ℝ := ((Fintype.card (Angular.Bits n) : ℝ)⁻¹)^2

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)

private theorem mass_product :
    (∏ _x : d.Site, mass n) = ((Fintype.card (d.SpinTable n) : ℝ)⁻¹)^2 := by
  unfold SpinTable
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow,
    ← inv_pow,mass,pow_right_comm]

theorem layer_product (p : d.Signs n 1) (u : d.Tables n) :
    Time.diagonal (d.weight n) (Layer.openLegs n (d.bind 1) (d.bind 0)) p u =
    (∏ _x : d.Site, mass n) * (∏ x, d.edge n 0 none u x) * (∏ x, d.edge n 1 p u x) := by
  have hs := d.ends_sum n p u
  rw [d.mass_product,d.edge_product,d.edge_product]
  cases p <;> dsimp only [Time.diagonal] at hs ⊢ <;> rw [hs] <;> unfold weight <;> ring

theorem vertical_product (u v : d.Tables n) :
    ((∑ j : d.SpinTable n, Layer.legs n u.1 j * Layer.legs n v.1 j) *
      (∑ j : d.SpinTable n, Layer.legs n u.2 j * Layer.legs n v.2 j)) =
    ∏ a, parallel n (d.row n u a) (d.row n v a) := by
  have leg (x y : d.SpinTable n) :
      (∑ j : d.SpinTable n, Layer.legs n x j * Layer.legs n y j) =
        Kernel.vertical betaChi (Angular.canonical n) x y := by
    exact (Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans (Layer.legs_eq n x y)
  rw [leg,leg]
  simp only [parallel,Finset.prod_mul_distrib]
  rfl

variable {m : ℕ} [NeZero m]

def cycle (p : Fin m → d.Signs n 1) (u : Fin m → d.Tables n) : ℝ :=
  ∏ t, (∏ a, mass n * parallel n (d.row n (u t) a) (d.row n (u (t+1)) a)) *
    (∏ x, d.edge n 0 none (u t) x) * (∏ x, d.edge n 1 (p t) (u t) x)

theorem trace_cycle (p : Fin m → d.Signs n 1) :
    (Time.interval (Time.flag (d.layer n)) m p).trace = ∑ u, d.cycle n p u := by
  unfold layer
  rw [Time.trace_diagonal]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [layer_product,vertical_product,cycle,Finset.prod_mul_distrib]
  ring

theorem active_cycle (L g : ℕ) [NeZero (2*L+2*g)] (i j k l : Fin L → d.Ports n 1) :
    Time.active (d.layer n) L g (i,j) (k,l) =
      ∑ u, d.cycle n (Time.loop L g (fun t => (i t,k t)) (fun t => (j t,l t))) u := by
  rw [Time.active_entry _ (d.layer_hermitian n),d.trace_cycle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
end
