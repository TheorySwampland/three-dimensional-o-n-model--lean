module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Fold
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Ring

/-! Thermal transfer in real coordinates and the angular square-root factorization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board

open Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board (norm_map_ofReal)
open scoped MatrixOrder Matrix.Norms.L2Operator

variable (β : Length.Band)
variable {X : Type*} [Fintype X]

/-- The real transfer matrix for the canonical finite angular grid. -/
def transfer (n : ℕ) (f g : X → X) :
    Matrix (Planar.Recovery.Plane.Pressure.Thermal.Matrix.Layer X n) (Planar.Recovery.Plane.Pressure.Thermal.Matrix.Layer X n) ℝ :=
  Kernel.transfer (β : ℝ) (Angular.canonical n) f g

theorem transfer_posSemidef (n : ℕ) (f g : X → X) : (transfer β n f g).PosSemidef :=
  Kernel.transfer_posSemidef (Length.in_band β.property).1.le _ _ _

variable [DecidableEq X]

theorem transfer_trace (n : ℕ) (L : ℕ+) (f g : X → X) :
    ((transfer β n f g) ^ L.val).trace = Periodic.Z β n L f g := by
  change ((transfer β n f g) ^ L.val).trace =
    (((transfer β n f g).map Complex.ofRealHom) ^ L.val).trace.re
  rw [← Matrix.map_pow, ← AddMonoidHom.map_trace Complex.ofRealHom]
  exact (Complex.ofReal_re _).symm

theorem transfer_norm (n : ℕ) (f g : X → X) :
    ‖transfer β n f g‖ = ‖Periodic.transfer β n f g‖ :=
  norm_map_ofReal (transfer β n f g)

namespace Layer

open Planar.Recovery.Plane.Balance.Heat.Board.Layer
  (Half unfoldPair unfold_left unfold_right product_split)
open scoped Classical

/-- The row of the real positive square root is the bond feature. -/
def gram (n : ℕ) : Matrix (Angular.Bits n) (Angular.Bits n) ℝ :=
  CFC.sqrt (Matrix.of fun i j => Kernel.bond (β : ℝ) (Angular.canonical n i) (Angular.canonical n j))

theorem gram_eq (n : ℕ) (i j : Angular.Bits n) :
    (∑ k, gram β n i k * gram β n j k) =
      Kernel.bond (β : ℝ) (Angular.canonical n i) (Angular.canonical n j) := by
  let A := Matrix.of fun i j => Kernel.bond (β : ℝ) (Angular.canonical n i) (Angular.canonical n j)
  have hA : A.PosSemidef := Kernel.bond_posSemidef (Length.in_band β.property).1.le (Angular.canonical n)
  have hs : (gram β n)ᵀ = gram β n := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have h : gram β n * (gram β n)ᵀ = A := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  exact congrArg (fun M : Matrix (Angular.Bits n) (Angular.Bits n) ℝ => M i j) h

def legs (n : ℕ) {X : Type} [Fintype X] (x y : X → Angular.Bits n) : ℝ :=
  ∏ a, gram β n (x a) (y a)

theorem legs_eq (n : ℕ) {X : Type} [Fintype X] (x y : X → Angular.Bits n) :
    (∑ z, legs β n x z * legs β n y z) = Kernel.vertical (β : ℝ) (Angular.canonical n) x y := by
  change (∑ z, legs β n x z * legs β n y z) =
    ∏ a, Kernel.bond (β : ℝ) (Angular.canonical n (x a)) (Angular.canonical n (y a))
  simp only [legs,← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun a k => gram β n (x a) k * gram β n (y a) k),gram_eq]

def openLegs (n : ℕ) {U V X : Type} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x : X → Angular.Bits n)
    (y : (U → Angular.Bits n) × (V → Angular.Bits n)) : ℝ :=
  legs β n (x ∘ l) y.1 * legs β n (x ∘ r) y.2

theorem openLegs_eq (n : ℕ) {U V X : Type} [Fintype U] [Fintype V]
    (l : U → X) (r : V → X) (x y : X → Angular.Bits n) :
    (∑ z, openLegs β n l r x z * openLegs β n l r y z) =
      Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ l) (y ∘ l) *
        Kernel.vertical (β : ℝ) (Angular.canonical n) (x ∘ r) (y ∘ r) := by
  rw [← legs_eq,← legs_eq,Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [openLegs]
  ring

variable {X : Type} [Fintype X]

theorem vertical_split (n : ℕ) (side : X → Bool) (rev : X ≃ X)
    (hs : ∀ x, side (rev x) = !side x) (hr : Function.Involutive rev)
    (u v : (Half side → Angular.Bits n) × (Half side → Angular.Bits n)) :
    Kernel.vertical (β : ℝ) (Angular.canonical n) (unfoldPair _ side rev hs hr u)
        (unfoldPair _ side rev hs hr v) =
      Kernel.vertical (β : ℝ) (Angular.canonical n) u.1 v.1 *
        Kernel.vertical (β : ℝ) (Angular.canonical n) u.2 v.2 := by
  simp only [Kernel.vertical]
  rw [product_split side rev hs hr]
  simp only [unfold_left, unfold_right]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board
end
