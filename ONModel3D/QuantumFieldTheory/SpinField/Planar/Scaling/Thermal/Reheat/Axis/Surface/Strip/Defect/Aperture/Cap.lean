module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Transfer
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Ring

/-! Angular Gram factors at half temperature close the end cap to the thermal layer link. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Side

open Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped MatrixOrder Matrix.Norms.L2Operator Classical Kronecker

variable (β : Length.Band)

def gramHalf (n : ℕ) : Matrix (Angular.Bits n) (Angular.Bits n) ℝ :=
  CFC.sqrt (Matrix.of fun i j => Kernel.bond ((β : ℝ)/2) (Angular.canonical n i) (Angular.canonical n j))

theorem gramHalf_eq (n : ℕ) (x y : Angular.Bits n) :
    (∑ i, gramHalf β n x i * gramHalf β n y i) =
      Kernel.bond ((β : ℝ)/2) (Angular.canonical n x) (Angular.canonical n y) := by
  let A := Matrix.of fun i j => Kernel.bond ((β : ℝ)/2) (Angular.canonical n i) (Angular.canonical n j)
  have hA : A.PosSemidef :=
    Kernel.bond_posSemidef (div_nonneg (Length.in_band β.property).1.le (by norm_num)) (Angular.canonical n)
  have hs : (gramHalf β n)ᵀ = gramHalf β n := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have h : gramHalf β n * (gramHalf β n)ᵀ = A := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  exact congrArg (fun M : Matrix (Angular.Bits n) (Angular.Bits n) ℝ => M x y) h

def legsHalf (n : ℕ) {X : Type*} [Fintype X] (x y : X → Angular.Bits n) : ℝ :=
  ∏ a, gramHalf β n (x a) (y a)

theorem legsHalf_eq (n : ℕ) {X : Type*} [Fintype X] (x y : X → Angular.Bits n) :
    (∑ z, legsHalf β n x z * legsHalf β n y z) =
      Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) x y := by
  change (∑ z, legsHalf β n x z * legsHalf β n y z) =
    ∏ a, Kernel.bond ((β : ℝ)/2) (Angular.canonical n (x a)) (Angular.canonical n (y a))
  simp only [legsHalf, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun a k => gramHalf β n (x a) k * gramHalf β n (y a) k), gramHalf_eq]

def openLegsHalf (n : ℕ) {U V X : Type*} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x : X → Angular.Bits n)
    (z : (U → Angular.Bits n) × (V → Angular.Bits n)) : ℝ :=
  legsHalf β n (x ∘ l) z.1 * legsHalf β n (x ∘ r) z.2

theorem openLegsHalf_eq (n : ℕ) {U V X : Type*} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x y : X → Angular.Bits n) :
    (∑ z, openLegsHalf β n l r x z * openLegsHalf β n l r y z) =
      Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (x ∘ l) (y ∘ l) *
        Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (x ∘ r) (y ∘ r) := by
  rw [← legsHalf_eq, ← legsHalf_eq, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [openLegsHalf]
  ring

theorem vertical_half_sq (n : ℕ) {X : Type*} [Fintype X] (x y : X → Angular.Bits n) :
    (Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) x y)^2 =
      Kernel.vertical (β : ℝ) (Angular.canonical n) x y := by
  unfold Kernel.vertical
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
  congr 1
  ring

variable {X : Type} [Fintype X] (D : Double X) (n : ℕ)

def leg : Matrix (D.SpinTable n) (D.SpinTable n) ℝ := Matrix.of (Strip.Board.Layer.legs β n)

def vertical : Matrix (D.SpinTable n) (D.SpinTable n) ℝ := leg β D n * (leg β D n)ᵀ

def slice (z : D.Ports n 1 × D.Ports n 0) (u : D.SpinTable n) : ℝ :=
  Strip.Board.Double.weight β D n u * Strip.Board.Layer.openLegs β n (D.bind 1) (D.bind 0) u z

def cap (z : D.Ports n 1 × D.Ports n 0) (u : D.SpinTable n) : ℝ :=
  Real.sqrt (Strip.Board.Double.weight β D n u) * openLegsHalf β n (D.bind 1) (D.bind 0) u z

def tip (z : D.Ports n 1 × D.Ports n 0) : Matrix (D.SpinTable n) (D.SpinTable n) ℝ :=
  Matrix.diagonal (cap β D n z) * leg β D n

theorem layer_eq (z : D.Ports n 1 × D.Ports n 0) :
    Strip.Board.Double.layer β D n z = (leg β D n)ᵀ * Matrix.diagonal (slice β D n z) * leg β D n := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, leg, Matrix.of_apply, Strip.Board.Double.layer, Layer.layer, slice]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem vertical_apply (u v : D.SpinTable n) :
    vertical β D n u v = Kernel.vertical (β : ℝ) (Angular.canonical n) u v := by
  rw [vertical, Matrix.mul_apply]
  refine Eq.trans ?_ (Strip.Board.Layer.legs_eq β n u v)
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem weight_nonneg (u : D.SpinTable n) : 0 ≤ Strip.Board.Double.weight β D n u := by
  have h j x : 0 ≤ Strip.Board.Double.internal β D n j u x := by
    unfold Strip.Board.Double.internal
    split
    · exact (Real.exp_pos _).le
    · exact zero_le_one
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun x _ => h 0 x)) (Finset.prod_nonneg fun x _ => h 1 x)

private theorem diagonal_nonneg (u v : D.SpinTable n) : 0 ≤ Strip.Board.Double.diagonal β D n (u,v) := by
  unfold Strip.Board.Double.diagonal Kernel.half
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private theorem cap_sum (u v : D.SpinTable n) :
    (∑ z, cap β D n z u * cap β D n z v) =
      (Real.sqrt (Strip.Board.Double.weight β D n u) * Real.sqrt (Strip.Board.Double.weight β D n v)) *
      (Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (u ∘ D.bind 1) (v ∘ D.bind 1) *
        Kernel.vertical ((β : ℝ)/2) (Angular.canonical n) (u ∘ D.bind 0) (v ∘ D.bind 0)) := by
  let A := Real.sqrt (Strip.Board.Double.weight β D n u)
  let B := Real.sqrt (Strip.Board.Double.weight β D n v)
  let F (z : D.Ports n 1 × D.Ports n 0) :=
    openLegsHalf β n (D.bind 1) (D.bind 0) u z * openLegsHalf β n (D.bind 1) (D.bind 0) v z
  calc
    _ = ∑ z, (A*B)*F z := by
      exact Finset.sum_congr rfl fun z _ => mul_mul_mul_comm A _ B _
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg ((A*B)*·)
      refine Eq.trans ?_ (openLegsHalf_eq β n (D.bind 1) (D.bind 0) u v)
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem cap_pair (u v : D.SpinTable n) :
    (∑ z, cap β D n z u * cap β D n z v) = Strip.Board.Double.diagonal β D n (u,v) := by
  have hnonneg : 0 ≤ ∑ z, cap β D n z u * cap β D n z v := by
    rw [cap_sum]
    unfold Kernel.vertical
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Finset.prod_nonneg ?_) (Finset.prod_nonneg ?_))
    all_goals exact fun _ _ => (Real.exp_pos _).le
  apply (sq_eq_sq₀ hnonneg (diagonal_nonneg β D n u v)).mp
  rw [cap_sum, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (weight_nonneg β D n u),
    Real.sq_sqrt (weight_nonneg β D n v), vertical_half_sq, vertical_half_sq]
  refine Eq.trans ?_ (Strip.Board.Double.weight_eq β D n u v)
  apply congrArg (Strip.Board.Double.weight β D n u * Strip.Board.Double.weight β D n v * ·)
  refine (Strip.Board.Layer.openLegs_eq β n (D.bind 1) (D.bind 0) u v).symm.trans ?_
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem tip_eq : reflected (tip β D n) = Layer.link (Strip.Board.Layer.legs β n) (Strip.Board.Double.diagonal β D n) := by
  ext ⟨u,v⟩ ⟨x,y⟩
  simp only [reflected, Matrix.sum_apply, Matrix.kronecker_apply, tip, Matrix.diagonal_mul, Layer.link,
    Matrix.of_apply]
  calc
    _ = (∑ z, cap β D n z u * cap β D n z v) * (leg β D n u x * leg β D n v y) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr (by ext; simp) fun z _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [cap_pair]; simp only [leg, Matrix.of_apply, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Side
end
