module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Glue.Product
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! # Closing open transfer paths around a period -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The open path is unchanged by transporting its length. -/
theorem openPath_cast (K : Matrix I I ℂ) {h' h : ℕ} (e : h' = h)
    (f : (Fin (h+1) → I) → ℂ) :
    openPath K h' (fun x => f (fun j => x (j.cast (congrArg (·+1) e.symm)))) =
      openPath K h f := by
  subst h'
  rfl

theorem openPath_blank (K : Matrix I I ℂ) (h : ℕ) (hK : ∀ i j, K i j ≠ 0) :
    openPath K h (fun _ => 1) = K^h := by
  rw [openPath_ratio K h (fun _ => 1) (fun _ => K) hK,
    List.ofFn_const, List.prod_replicate]
  intro x
  simp [div_self, hK]

private theorem trace_snoc (K : Matrix I I ℂ) (h : ℕ) [NeZero h]
    (f : (Fin (h+1) → I) → ℂ) :
    (openPath K h f).trace =
      ∑ y : Fin h → I,
        let z := Fin.snoc (α := fun _ => I) y (y 0)
        (∏ d : Fin h, K (z d.castSucc) (z d.succ)) * f z := by
  rw [openPath, Matrix.trace_sum,
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (h+1) => I)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.snocEquiv_apply, Fin.snoc_apply_zero, Fin.snoc_last]
  rw [Finset.sum_eq_single_of_mem (y 0) (Finset.mem_univ _)]
  · rw [Matrix.trace_single_eq_same]
  · intro c _ hc
    exact Matrix.trace_single_eq_of_ne _ _ _ hc.symm

private theorem finEquiv_cast (h : ℕ) [NeZero h] (d : Fin h) :
    ZMod.finEquiv h d = (d.val : ZMod h) := by
  have hv : (ZMod.finEquiv h d).val = d.val := by
    cases h with
    | zero => exact d.elim0
    | succ h => rfl
  rw [← hv, ZMod.natCast_zmod_val]

/-- Taking the matrix trace closes each path, retaining its given weight
on the closed tuple. -/
theorem trace_openPath (K : Matrix I I ℂ) (h : ℕ) [NeZero h]
    (f : (Fin (h+1) → I) → ℂ) :
    (openPath K h f).trace =
      ∑ x : ZMod h → I, (∏ i : ZMod h, K (x i) (x (i+1))) * f (fun t => x t.val) := by
  let e := ZMod.finEquiv h
  rw [trace_snoc]
  symm
  refine Fintype.sum_equiv (e.symm.toEquiv.arrowCongr (Equiv.refl I)) _ _ fun x => ?_
  let y (d : Fin h) := x (e d)
  have hpath : Fin.snoc (α := fun _ => I) y (y 0) = fun d : Fin (h+1) => x d.val := by
    funext d
    cases d using Fin.lastCases with
    | last => simp only [Fin.snoc_last, y, map_zero, Fin.val_last, ZMod.natCast_self]
    | cast d => simp only [Fin.snoc_castSucc, Fin.val_castSucc, y, e, finEquiv_cast]
  change _ =
    (∏ d : Fin h, K (Fin.snoc (α := fun _ => I) y (y 0) d.castSucc)
      (Fin.snoc (α := fun _ => I) y (y 0) d.succ)) * f (Fin.snoc (α := fun _ => I) y (y 0))
  rw [hpath]
  congr 1
  refine Fintype.prod_equiv e.symm.toEquiv _ _ fun i => ?_
  let d := e.symm i
  have hd : (d.val : ZMod h) = i :=
    (finEquiv_cast h d).symm.trans (e.apply_symm_apply i)
  change K (x i) (x (i+1)) = K (x d.val) (x (↑(d.val+1) : ZMod h))
  rw [Nat.cast_add, Nat.cast_one, hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
