module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Cell
public import Mathlib.Data.PNat.Basic
import Mathlib.Data.List.OfFn

/-! Concatenate equal-length time words in increasing cell order. The
matrix product respects the order both between and within cells. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board.Time (interval)

def stack (a t : ℕ+) {I : Type*} (w : Fin a.val → Fin t.val → I)
    (s : Fin (a*t).val) : I :=
  let p := finProdFinEquiv.symm s
  w p.1 p.2

@[simp] theorem stack_apply (a t : ℕ+) {I : Type*} (w : Fin a.val → Fin t.val → I)
    (i : Fin a.val) (j : Fin t.val) :
    stack a t w (finProdFinEquiv (i,j)) = w i j := by
  simp only [stack, Equiv.symm_apply_apply]

theorem stack_map (a t : ℕ+) {I J : Type*} (f : I → J)
    (w : Fin a.val → Fin t.val → I) :
    stack a t (fun i j => f (w i j)) = f ∘ stack a t w :=
  rfl

theorem stack_list_prod (a t : ℕ+) {M : Type*} [Monoid M] (w : Fin a.val → Fin t.val → M) :
    (List.ofFn (stack a t w)).prod =
      (List.ofFn (fun i => (List.ofFn (w i)).prod)).prod := by
  change (List.ofFn (fun s : Fin (a.val*t.val) => stack a t w s)).prod = _
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  rw [← stack_apply a t w i j]
  congr 1
  apply Fin.ext
  ac_rfl

theorem stack_prod (a t : ℕ+) {M : Type*} [CommMonoid M] (w : Fin a.val → Fin t.val → M) :
    (∏ s, stack a t w s) = ∏ i, ∏ j, w i j := by
  calc
    _ = ∏ ij : Fin a.val × Fin t.val, stack a t w (finProdFinEquiv ij) :=
      (finProdFinEquiv.prod_comp (fun s : Fin (a.val*t.val) => stack a t w s)).symm
    _ = _ := by
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => stack_apply a t w i j

theorem stack_interval {I J : Type} [Fintype J] [DecidableEq J]
    (A : I → Matrix J J ℝ) (a t : ℕ+) (w : Fin a.val → Fin t.val → I) :
    interval A (a*t).val (stack a t w) =
      (List.ofFn (fun i => interval A t.val (w i))).prod :=
  stack_list_prod a t (fun i j => A (w i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
