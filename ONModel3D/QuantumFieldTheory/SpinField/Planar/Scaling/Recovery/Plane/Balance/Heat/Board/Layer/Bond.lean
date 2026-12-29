module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Canonical
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Ring

/-! Split the angular bond using its positive square root.
Summing the open indices restores the exact interlayer kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer

open Matrix NonGaussian
open Scaling.Equator.Loop.Time.Light.Slab
open scoped MatrixOrder Matrix.Norms.L2Operator Classical

/-- The row of the real positive square root is the bond feature. -/
def gram (n : ℕ) : Matrix (Angular.Bits n) (Angular.Bits n) ℝ :=
  CFC.sqrt (Matrix.of fun i j => Kernel.bond betaChi (Angular.canonical n i) (Angular.canonical n j))

theorem gram_eq (n : ℕ) (i j : Angular.Bits n) :
    (∑ k, gram n i k * gram n j k) =
      Kernel.bond betaChi (Angular.canonical n i) (Angular.canonical n j) := by
  let A := Matrix.of fun i j => Kernel.bond betaChi (Angular.canonical n i) (Angular.canonical n j)
  have hA : A.PosSemidef := Kernel.bond_posSemidef Threshold.betaChi_pos.le (Angular.canonical n)
  have hs : (gram n)ᵀ = gram n := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have h : gram n * (gram n)ᵀ = A := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  exact congrArg (fun M : Matrix (Angular.Bits n) (Angular.Bits n) ℝ => M i j) h

def legs (n : ℕ) {X : Type} [Fintype X] (x y : X → Angular.Bits n) : ℝ :=
  ∏ a, gram n (x a) (y a)

theorem legs_eq (n : ℕ) {X : Type} [Fintype X] (x y : X → Angular.Bits n) :
    (∑ z, legs n x z * legs n y z) = Kernel.vertical betaChi (Angular.canonical n) x y := by
  change (∑ z, legs n x z * legs n y z) =
    ∏ a, Kernel.bond betaChi (Angular.canonical n (x a)) (Angular.canonical n (y a))
  simp only [legs,← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun a k => gram n (x a) k * gram n (y a) k),gram_eq]

def openLegs (n : ℕ) {U V X : Type} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x : X → Angular.Bits n)
    (y : (U → Angular.Bits n) × (V → Angular.Bits n)) : ℝ :=
  legs n (x ∘ l) y.1 * legs n (x ∘ r) y.2

theorem openLegs_eq (n : ℕ) {U V X : Type} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x y : X → Angular.Bits n) :
    (∑ z, openLegs n l r x z * openLegs n l r y z) =
      Kernel.vertical betaChi (Angular.canonical n) (x ∘ l) (y ∘ l) *
        Kernel.vertical betaChi (Angular.canonical n) (x ∘ r) (y ∘ r) := by
  rw [← legs_eq,← legs_eq,Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [openLegs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Layer
end
