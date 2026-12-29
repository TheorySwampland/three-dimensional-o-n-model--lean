module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Flat
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! The blank double chessboard is two independent copies of the same flat torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Chess

open Scaling.Equator.Loop.Time.Light.Slab
open Scaling.Equator.Loop.Time.Light.Slab.Chess (Model SpinRow Mark spatial period)
open scoped Kronecker Matrix.Norms.L2Operator

def double (n : ℕ) (S : ℕ+) : Model (SpinRow n S × SpinRow n S) where
  atom x := (spatial n S).atom x.1 * (spatial n S).atom x.2
  bond := (spatial n S).bond ⊗ₖ (spatial n S).bond
  atom_nonneg x := mul_nonneg ((spatial n S).atom_nonneg x.1) ((spatial n S).atom_nonneg x.2)
  bond_nonneg x y :=
    mul_nonneg ((spatial n S).bond_nonneg x.1 y.1) ((spatial n S).bond_nonneg x.2 y.2)
  gram := (spatial n S).gram.kronecker (spatial n S).gram

private def splitFields (A : Type*) (b d : ℕ) :
    Chess.Field (A × A) b d ≃ Chess.Field A b d × Chess.Field A b d where
  toFun x := (fun i j => (x i j).1,fun i j => (x i j).2)
  invFun x i j := (x.1 i j,x.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem double_path (n : ℕ) (S : ℕ+) {b d : ℕ} [NeZero b] [NeZero d]
    (x : Chess.Field (SpinRow n S × SpinRow n S) b d) :
    (double n S).path x =
      (spatial n S).path (fun i j => (x i j).1) * (spatial n S).path (fun i j => (x i j).2) := by
  simp only [Model.path,double,Matrix.kroneckerMap_apply,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

theorem double_sum_path (n : ℕ) (S b d : ℕ+) :
    (∑ x : Chess.Field (SpinRow n S × SpinRow n S) b.val d.val, (double n S).path x) =
      (Flat.Z n S b d)^2 := by
  let _ : Fintype (Chess.Field (SpinRow n S) b.val d.val) := inferInstance
  calc
    _ = ∑ x : Chess.Field (SpinRow n S) b.val d.val × Chess.Field (SpinRow n S) b.val d.val,
        (spatial n S).path x.1 * (spatial n S).path x.2 :=
      Fintype.sum_equiv (splitFields (SpinRow n S) b.val d.val) _ _ fun x => double_path n S x
    _ = _ := by rw [Fintype.sum_prod_type,← Finset.sum_mul_sum,Chess.sum_path,pow_two]

theorem double_total_one (n : ℕ) (S : ℕ+) (k l m m' : ℕ) [NeZero m] [NeZero m'] :
    (double n S).total (1 : Mark (SpinRow n S × SpinRow n S) k l m m') =
      (↑((((Balance.Heat.Board.Space.flat n (period m k) (period m' l)) ^ S.val).trace)^2) : ℂ) := by
  rw [Model.total_one,← Complex.ofReal_sum]
  have h := double_sum_path n S (period m k) (period m' l)
  rw [← (Balance.Heat.Board.Space.flat_data n (period m k) (period m' l)).2.2 S] at h
  exact congrArg Complex.ofReal h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Chess
end
