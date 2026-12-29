module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Bond
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Ring

/-! Real Gram features for the half weight of an angular bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Matrix NonGaussian
open Light.Slab
open scoped MatrixOrder Matrix.Norms.L2Operator Classical

def gramHalf (n : ℕ) : Matrix (Angular.Bits n) (Angular.Bits n) ℝ :=
  CFC.sqrt (Matrix.of fun i j => Kernel.bond (betaChi/2) (Angular.canonical n i) (Angular.canonical n j))

theorem gramHalf_eq (n : ℕ) (x y : Angular.Bits n) :
    (∑ i, gramHalf n x i * gramHalf n y i) =
      Kernel.bond (betaChi/2) (Angular.canonical n x) (Angular.canonical n y) := by
  let A := Matrix.of fun i j => Kernel.bond (betaChi/2) (Angular.canonical n i) (Angular.canonical n j)
  have hA : A.PosSemidef := Kernel.bond_posSemidef (div_nonneg Threshold.betaChi_pos.le (by norm_num)) (Angular.canonical n)
  have hs : (gramHalf n)ᵀ = gramHalf n := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have h : gramHalf n * (gramHalf n)ᵀ = A := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  exact congrArg (fun M : Matrix (Angular.Bits n) (Angular.Bits n) ℝ => M x y) h

def legsHalf (n : ℕ) {X : Type*} [Fintype X] (x y : X → Angular.Bits n) : ℝ :=
  ∏ a, gramHalf n (x a) (y a)

theorem legsHalf_eq (n : ℕ) {X : Type*} [Fintype X] (x y : X → Angular.Bits n) :
    (∑ z, legsHalf n x z * legsHalf n y z) =
      Kernel.vertical (betaChi/2) (Angular.canonical n) x y := by
  change (∑ z, legsHalf n x z * legsHalf n y z) =
    ∏ a, Kernel.bond (betaChi/2) (Angular.canonical n (x a)) (Angular.canonical n (y a))
  simp only [legsHalf, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun a k => gramHalf n (x a) k * gramHalf n (y a) k), gramHalf_eq]

def openLegsHalf (n : ℕ) {U V X : Type*} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x : X → Angular.Bits n)
    (z : (U → Angular.Bits n) × (V → Angular.Bits n)) : ℝ :=
  legsHalf n (x ∘ l) z.1 * legsHalf n (x ∘ r) z.2

theorem openLegsHalf_eq (n : ℕ) {U V X : Type*} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x y : X → Angular.Bits n) :
    (∑ z, openLegsHalf n l r x z * openLegsHalf n l r y z) =
      Kernel.vertical (betaChi/2) (Angular.canonical n) (x ∘ l) (y ∘ l) *
        Kernel.vertical (betaChi/2) (Angular.canonical n) (x ∘ r) (y ∘ r) := by
  rw [← legsHalf_eq, ← legsHalf_eq, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [openLegsHalf]
  ring

theorem vertical_half_sq (n : ℕ) {X : Type*} [Fintype X] (x y : X → Angular.Bits n) :
    (Kernel.vertical (betaChi/2) (Angular.canonical n) x y)^2 =
      Kernel.vertical betaChi (Angular.canonical n) x y := by
  unfold Kernel.vertical
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
