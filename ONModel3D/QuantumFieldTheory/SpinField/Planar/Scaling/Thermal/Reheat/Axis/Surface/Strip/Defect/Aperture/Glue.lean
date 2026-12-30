module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Assemble
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Glue
import Mathlib.Tactic.Ring

/-! Glue the end caps and slices of compatible boards at the same temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Side

open Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal
open Equator.Loop.Time.Lower.Duality.Side (diagonal_real diagonal_tensor_sum)

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def height [DecidableEq Z] (d : Double X) (e : Double Y) (f : Fin 2 → Z → Z) (E : d.Site ⊕ e.Site ≃ Z) (n : ℕ)
    (u : d.SpinTable n × e.SpinTable n) : ℝ :=
  (Real.sqrt (Fintype.card (Z → Angular.Bits n) : ℝ))⁻¹ *
    Kernel.half (β : ℝ) (Angular.canonical n) (f 0) (f 1) (Joint.state n E u)

def capMatrix (d : Double X) (n : ℕ) (r : d.Ports n 1 × d.Ports n 0) :
    Matrix (d.SpinTable n) (d.SpinTable n) ℂ :=
  (Matrix.diagonal (cap β d n r)).map Complex.ofReal

def sliceMatrix (d : Double X) (n : ℕ) (r : d.Ports n 1 × d.Ports n 0) :
    Matrix (d.SpinTable n) (d.SpinTable n) ℂ :=
  (Matrix.diagonal (slice β d n r)).map Complex.ofReal

variable {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z} {E : d.Site ⊕ e.Site ≃ Z}
    {γ : ∀ j, d.Cut j ≃ e.Cut j}

private theorem legsHalf_relabel {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (g : I ≃ J) (x : J → Angular.Bits n) (z : I → Angular.Bits n) :
    legsHalf β n x (z ∘ g.symm) = legsHalf β n (x ∘ g) z := by
  calc
    _ = ∏ i, gramHalf β n (x (g i)) (z (g.symm (g i))) :=
      (g.prod_comp fun j => gramHalf β n (x j) (z (g.symm j))).symm
    _ = _ := by simp [legsHalf]

theorem openLegsHalf_ports (n : ℕ) (γ : ∀ j, d.Cut j ≃ e.Cut j) (u : d.SpinTable n) (v : e.SpinTable n) :
    (∑ y, openLegsHalf β n (d.bind 1) (d.bind 0) u y *
      openLegsHalf β n (e.bind 1) (e.bind 0) v (Joint.ports n γ y)) =
      Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (u ∘ d.bind 1) (v ∘ e.bind 1 ∘ γ 1) *
        Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (u ∘ d.bind 0) (v ∘ e.bind 0 ∘ γ 0) := by
  rw [← legsHalf_eq, ← legsHalf_eq, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun j _ => ?_
  change legsHalf β n (u ∘ d.bind 1) i * legsHalf β n (u ∘ d.bind 0) j *
    (legsHalf β n (v ∘ e.bind 1) (i ∘ (γ 1).symm) * legsHalf β n (v ∘ e.bind 0) (j ∘ (γ 0).symm)) = _
  rw [legsHalf_relabel, legsHalf_relabel]
  simp only [Function.comp_assoc]
  ring

omit [Fintype X] [Fintype Y] in
theorem height_sq [DecidableEq Z] (d : Double X) (e : Double Y) (f : Fin 2 → Z → Z) (E : d.Site ⊕ e.Site ≃ Z)
    (n : ℕ) (u : d.SpinTable n × e.SpinTable n) :
    (height β d e f E n u)^2 = (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
      (Kernel.half (β : ℝ) (Angular.canonical n) (f 0) (f 1) (Joint.state n E u))^2 := by
  rw [height, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem cap_entry [DecidableEq Z] (h : Joint.Compatible d e f E γ) (n : ℕ)
    (u : d.SpinTable n) (v : e.SpinTable n) :
    (∑ r, cap β d n r u * cap β e n (Joint.ports n γ r) v) = height β d e f E n (u,v) := by
  let A := Real.sqrt (Strip.Board.Double.weight β d n u)
  let B := Real.sqrt (Strip.Board.Double.weight β e n v)
  let L := Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (u ∘ d.bind 1) (v ∘ e.bind 1 ∘ γ 1)
  let R := Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (u ∘ d.bind 0) (v ∘ e.bind 0 ∘ γ 0)
  have hsum : (∑ r, cap β d n r u * cap β e n (Joint.ports n γ r) v) = (A*B)*(L*R) := by
    rw [← openLegsHalf_ports β n γ u v, Finset.mul_sum]
    exact Finset.sum_congr (by ext; simp) fun _ _ => mul_mul_mul_comm A _ B _
  have hL : 0 ≤ L := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hR : 0 ≤ R := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hnonneg : 0 ≤ ∑ r, cap β d n r u * cap β e n (Joint.ports n γ r) v := by
    rw [hsum]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg hL hR)
  have hheight : 0 ≤ height β d e f E n (u,v) := by
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  apply (sq_eq_sq₀ hnonneg hheight).mp
  rw [hsum, height_sq, mul_pow, mul_pow, mul_pow]
  dsimp only [A, B, L, R]
  rw [Real.sq_sqrt (weight_nonneg β d n u), Real.sq_sqrt (weight_nonneg β e n v),
    vertical_half_sq, vertical_half_sq, ← Strip.Joint.openLegs_ports]
  exact Strip.Joint.horizontal_weight β h n u v

private theorem slice_entry [DecidableEq Z] (h : Joint.Compatible d e f E γ) (n : ℕ)
    (u : d.SpinTable n) (v : e.SpinTable n) :
    (∑ r, slice β d n r u * slice β e n (Joint.ports n γ r) v) = (height β d e f E n (u,v))^2 := by
  rw [height_sq, ← Strip.Joint.horizontal_weight β h n u v, Finset.mul_sum]
  exact Finset.sum_congr (by ext; simp) fun _ _ =>
    mul_mul_mul_comm (Strip.Board.Double.weight β d n u) _ (Strip.Board.Double.weight β e n v) _

theorem cap_glue [DecidableEq Z] (h : Joint.Compatible d e f E γ) (n : ℕ) :
    (∑ r, capMatrix β d n r ⊗ₖ capMatrix β e n (Joint.ports n γ r)) =
      (Matrix.diagonal (height β d e f E n)).map Complex.ofReal := by
  unfold capMatrix
  rw [diagonal_tensor_sum]
  apply congrArg (fun w => (Matrix.diagonal w).map Complex.ofReal)
  funext ⟨u,v⟩
  exact cap_entry β h n u v

theorem slice_glue [DecidableEq Z] (h : Joint.Compatible d e f E γ) (n : ℕ) :
    (∑ r, sliceMatrix β d n r ⊗ₖ sliceMatrix β e n (Joint.ports n γ r)) =
      (Matrix.diagonal (height β d e f E n)).map Complex.ofReal *
        (Matrix.diagonal (height β d e f E n)).map Complex.ofReal := by
  unfold sliceMatrix
  rw [diagonal_tensor_sum]
  have hh : (fun u => ∑ r, slice β d n r u.1 * slice β e n (Joint.ports n γ r) u.2) =
      fun u => (height β d e f E n u)^2 := by
    funext ⟨u,v⟩
    exact slice_entry β h n u v
  rw [hh, diagonal_real, diagonal_real, Matrix.diagonal_mul_diagonal]
  simp only [pow_two, Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Side
end
