module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Quad
import Mathlib.Tactic.Ring

/-! The same transfer joins arbitrary open, marked, and idle boundary columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board
open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Line Label Rect pin retain horizontal pairing pairing_kernel Quad pack
   quad_pairing twins sum_quad pairing_flip)
open Planar.Recovery.Plane.Balance.Heat.Board.Double (Pair)
open Strip.Board.Double (parallel bond port across endWeight)

variable {n m : ℕ} {w : ℕ+}

private theorem pin_sum (x : Pair n) (p : Option (Pair n)) :
    (∑ z : Pair n, (Strip.Board.Layer.gram β n x.1 z.1 * Strip.Board.Layer.gram β n x.2 z.2) * pin p z) =
      endWeight β n p x := by
  cases p with
  | some y =>
    simp [pin,endWeight]
  | none =>
    rw [Fintype.sum_prod_type]
    simp only [pin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact Strip.Board.Layer.gram_eq β n x.1 x.2

private theorem bond_sum (x y : Pair n) :
    (∑ z : Pair n, (Strip.Board.Layer.gram β n x.1 z.1 * Strip.Board.Layer.gram β n x.2 z.2) *
        (Strip.Board.Layer.gram β n y.1 z.1 * Strip.Board.Layer.gram β n y.2 z.2)) = parallel β n x y := by
  rw [Fintype.sum_prod_type,parallel,bond,bond,← Strip.Board.Layer.gram_eq,← Strip.Board.Layer.gram_eq,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem attach (x : Line n m w) (p : Label n m w) :
    (∑ z, openEdge β x z * retain p z) = cover β p x := by
  unfold cover port
  simp only [← pin_sum,Fintype.prod_sum,openEdge,retain,Finset.prod_mul_distrib]

theorem link (x y : Line n m w) :
    (∑ z, openEdge β x z * openEdge β y z) = join β x y := by
  unfold join across
  simp only [← bond_sum,Fintype.prod_sum,openEdge,Finset.prod_mul_distrib]

section

variable (n : ℕ) (T d h : ℕ+)

theorem strip_cover (p q : Label n T.val d) :
    pairing (strip β n T d ^ h.val) (retain p) (retain q) =
      ∑ u : Rect n T.val d h, cylinder β u * cover β p (horizontal u false) *
        cover β q (horizontal u true) := by
  rw [pairing_kernel (X := Rect n T.val d h) _ (cylinder β) (fun u => openEdge β (horizontal u false))
    (fun u => openEdge β (horizontal u true)) (strip_pow β n T d h)]
  simp only [attach]

theorem strip_join (x y : Line n T.val d) :
    pairing (strip β n T d ^ h.val) (openEdge β x) (openEdge β y) =
      ∑ u : Rect n T.val d h, cylinder β u * join β (horizontal u false) x *
        join β (horizontal u true) y := by
  rw [pairing_kernel (X := Rect n T.val d h) _ (cylinder β) (fun u => openEdge β (horizontal u false))
    (fun u => openEdge β (horizontal u true)) (strip_pow β n T d h)]
  simp only [link]

theorem strip_hermitian : (strip β n T d ^ h.val).IsHermitian :=
  (strip_data β n T d).1.isHermitian.pow _

end

set_option synthInstance.maxSize 1024

variable (n : ℕ) (T w h : ℕ+)

theorem quad_cover (p : Bool → Bool → Bool → Label n T.val w) :
    pairing (twins (twins (strip β n T w)) ^ h.val)
      (pack (fun i j => retain (p false i j))) (pack (fun i j => retain (p true i j))) =
    ∑ U : Quad (Rect n T.val w h), ∏ i, ∏ j, cylinder β (U i j) *
      ∏ s, cover β (p s i j) (horizontal (U i j) (!s)) := by
  rw [quad_pairing]
  refine Eq.trans ?_ (sum_quad (fun i j (u : Rect n T.val w h) =>
    cylinder β u * ∏ s, cover β (p s i j) (horizontal u (!s)))).symm
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [pairing_flip (strip_hermitian β n T w h),strip_cover]
  exact Finset.sum_congr rfl fun u _ => by rw [Fintype.prod_bool,mul_assoc]; rfl

theorem quad_join (x y : Quad (Line n T.val w)) :
    pairing (twins (twins (strip β n T w)) ^ h.val)
      (pack (fun i j => openEdge β (x i j))) (pack (fun i j => openEdge β (y i j))) =
    ∑ U : Quad (Rect n T.val w h), ∏ i, ∏ j,
      cylinder β (U i j) * join β (horizontal (U i j) true) (x i j) *
        join β (horizontal (U i j) false) (y i j) := by
  rw [quad_pairing]
  refine Eq.trans ?_ (sum_quad (fun i j (u : Rect n T.val w h) =>
    cylinder β u * join β (horizontal u true) (x i j) *
      join β (horizontal u false) (y i j))).symm
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [pairing_flip (strip_hermitian β n T w h),strip_join]
  exact Finset.sum_congr rfl fun u _ => mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space
end
