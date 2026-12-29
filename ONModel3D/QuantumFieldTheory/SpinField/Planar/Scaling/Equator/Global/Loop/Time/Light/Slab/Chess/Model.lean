module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Fintype.BigOperators

/-! # A transverse transfer for each coordinate of the spatial chessboard -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


/-- A square-lattice model. A spin in this model may itself be the
whole list of spins around a periodic time circle. -/
structure Model (S : Type*) where
  atom : S → ℝ
  bond : Matrix S S ℝ
  atom_nonneg : ∀ x, 0 ≤ atom x
  bond_nonneg : ∀ x y, 0 ≤ bond x y
  gram : bond.PosSemidef

abbrev Field (S : Type*) (m n : ℕ) := ZMod m → ZMod n → S

namespace Model

variable {S : Type*} (D : Model S) {m n : ℕ} [NeZero m] [NeZero n]

def path (x : Field S m n) : ℝ :=
  ∏ i, ∏ j, D.atom (x i j) * D.bond (x i j) (x i (j+1)) *
    D.bond (x i j) (x (i+1) j)

def flip : Field S m n ≃ Field S n m where
  toFun x i j := x j i
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

theorem path_flip (x : Field S m n) : D.path (flip x) = D.path x := by
  rw [path,path,Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j _ => mul_right_comm _ _ _

def rowWeight (x : ZMod n → S) : ℝ :=
  Real.sqrt (∏ i, D.atom (x i) * D.bond (x i) (x (i+1)))

def bondRow (n : ℕ) [NeZero n] : Matrix (ZMod n → S) (ZMod n → S) ℝ :=
  fun x y => ∏ i, D.bond (x i) (y i)

def kernel (n : ℕ) [NeZero n] : Matrix (ZMod n → S) (ZMod n → S) ℝ :=
  fun x y => D.rowWeight x * D.bondRow n x y * D.rowWeight y

theorem bondRow_pos (n : ℕ) [NeZero n] : (D.bondRow n).PosSemidef := by
  let A (s : Finset (ZMod n)) : Matrix (ZMod n → S) (ZMod n → S) ℝ :=
    fun x y => ∏ j ∈ s, D.bond (x j) (y j)
  suffices h : ∀ s, (A s).PosSemidef from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    change (Matrix.of (fun x y : ZMod n → S => ∏ i ∈ (∅ : Finset (ZMod n)),
      D.bond (x i) (y i))).PosSemidef
    simpa only [Finset.prod_empty,Matrix.gram,Real.inner_apply,mul_one] using
      (posSemidef_gram ℝ (fun _ : ZMod n → S => (1:ℝ)))
  | insert i s hi ih =>
    have h : A (insert i s) = (D.bond.submatrix (· i) (· i)) ⊙ A s := by
      ext x y
      exact Finset.prod_insert hi
    rw [h]
    exact (D.gram.submatrix _).hadamard ih

theorem kernel_pos [Fintype S] (n : ℕ) [NeZero n] : (D.kernel n).PosSemidef := by
  classical
  let H : Matrix (ZMod n → S) (ZMod n → S) ℝ := diagonal D.rowWeight
  have h := (D.bondRow_pos n).conjTranspose_mul_mul_same H
  have ht : Hᴴ = H := by simp [H]
  rw [ht] at h
  convert h using 1
  ext x y
  simp only [kernel, H, mul_diagonal, diagonal_mul]

theorem row_sq (x : ZMod n → S) :
    D.rowWeight x ^ 2 = ∏ i, D.atom (x i) * D.bond (x i) (x (i+1)) :=
  Real.sq_sqrt (Finset.prod_nonneg fun _ _ =>
    mul_nonneg (D.atom_nonneg _) (D.bond_nonneg _ _))

theorem path_eq (x : Field S m n) :
    D.path x = ∏ i, D.kernel n (x i) (x (i+1)) := by
  have h : (∏ i, D.rowWeight (x (i+1))) = ∏ i, D.rowWeight (x i) :=
    Equiv.prod_comp (Equiv.addRight 1) fun i => D.rowWeight (x i)
  calc
    _ = ∏ i, D.rowWeight (x i)^2 * D.bondRow n (x i) (x (i+1)) := by
      exact Finset.prod_congr rfl fun i _ => by rw [row_sq,bondRow,← Finset.prod_mul_distrib]
    _ = _ := by
      simp only [kernel,Finset.prod_mul_distrib,pow_two,h]
      exact mul_right_comm _ _ _

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
