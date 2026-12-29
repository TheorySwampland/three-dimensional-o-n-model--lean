module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Attach
import Mathlib.Tactic.Ring

/-! Four parallel strips. The same four-fold transfer joins two
labelled masks and two arrays of adjacent unmarked rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical

set_option synthInstance.maxSize 1024

variable {J : Type}

abbrev Quad (J : Type) := Bool → Bool → J

def pack (f : Bool → Bool → J → ℝ) (x : Quad J) : ℝ := ∏ i, ∏ j, f i j (x i j)

theorem quad_pairing [Fintype J] [DecidableEq J] (T : Matrix J J ℝ) (h : ℕ)
    (f g : Bool → Bool → J → ℝ) :
    pairing (twins (twins T) ^ h) (pack f) (pack g) =
      ∏ i, ∏ j, pairing (T ^ h) (f i j) (g i j) := by
  rw [twins_pow,twins_pow]
  refine (pairing_twins (twins (T^h)) (fun i x => ∏ j, f i j (x j))
    (fun i y => ∏ j, g i j (y j))).trans ?_
  exact Finset.prod_congr rfl fun i _ => pairing_twins (T^h) (f i) (g i)

theorem sum_quad [Fintype J] (f : Bool → Bool → J → ℝ) :
    (∑ u : Quad J, ∏ r, ∏ t, f r t (u r t)) = ∏ r, ∏ t, ∑ x, f r t x := by
  simp only [Fintype.prod_sum]

variable (n : ℕ) (T w h : ℕ+)

theorem quad_cover (p : Bool → Bool → Bool → Label n T.val w) :
    pairing (twins (twins (strip n T w)) ^ h.val)
      (pack (fun i j => retain (p false i j))) (pack (fun i j => retain (p true i j))) =
    ∑ U : Quad (Rect n T.val w h), ∏ i, ∏ j, cylinder (U i j) *
      ∏ s, cover (p s i j) (horizontal (U i j) (!s)) := by
  rw [quad_pairing]
  refine Eq.trans ?_ (sum_quad (fun i j (u : Rect n T.val w h) =>
    cylinder u * ∏ s, cover (p s i j) (horizontal u (!s)))).symm
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [pairing_flip (strip_hermitian n T w h),strip_cover]
  exact Finset.sum_congr rfl fun u _ => by rw [Fintype.prod_bool,mul_assoc]; rfl

theorem quad_join (x y : Quad (Line n T.val w)) :
    pairing (twins (twins (strip n T w)) ^ h.val)
      (pack (fun i j => openEdge (x i j))) (pack (fun i j => openEdge (y i j))) =
    ∑ U : Quad (Rect n T.val w h), ∏ i, ∏ j,
      cylinder (U i j) * Space.join (horizontal (U i j) true) (x i j) *
        Space.join (horizontal (U i j) false) (y i j) := by
  rw [quad_pairing]
  refine Eq.trans ?_ (sum_quad (fun i j (u : Rect n T.val w h) =>
    cylinder u * Space.join (horizontal u true) (x i j) *
      Space.join (horizontal u false) (y i j))).symm
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [pairing_flip (strip_hermitian n T w h),strip_join]
  exact Finset.sum_congr rfl fun u _ => mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
