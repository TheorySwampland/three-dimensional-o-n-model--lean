module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Mean
public import Mathlib.Order.PiLex
import Mathlib.Data.Int.ModEq

/-! A finite initial coloring followed by successive binary refinements.
At depth n the earlier colors are determined by a single residue vector.
Any two distinct sites are separated at a finite depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase

open Finset
open scoped Classical

/-- The predecessor of the period, to use a nonempty residue group. -/
def period (p n : ℕ) := (p+1) * 2^n - 1

theorem period_succ (p n : ℕ) : period p n + 1 = (p+1) * 2^n :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by decide) _))

theorem period_gt (p n : ℕ) : n < period p n + 1 := by
  rw [period_succ]
  exact Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem restrict_residue {p n k : ℕ} {x y : Site} (hk : k ≤ n)
    (h : residue (period p n) x = residue (period p n) y) :
    residue (period p k) x = residue (period p k) y := by
  have hd : period p k + 1 ∣ period p n + 1 := by
    rw [period_succ,period_succ]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hk)
  funext i
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd)
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h i)))

def color (p n : ℕ) (x : Site) : Lex (Fin 3 → ℕ) :=
  toLex (fun i => (residue (period p n) x i).val)

def address (p : ℕ) (x : Site) : Lex (ℕ → Lex (Fin 3 → ℕ)) :=
  toLex (fun n => color p n x)

theorem color_eq {p n : ℕ} {x y : Site} :
    color p n x = color p n y ↔ residue (period p n) x = residue (period p n) y := by
  refine ⟨fun h => ?_,fun h => by unfold color; rw [h]⟩
  funext i
  exact ZMod.val_injective _ (congrFun (congrArg ofLex h) i)

theorem separated (p n : ℕ) (x y : Site)
    (h : ∀ i, (y i - x i).natAbs < period p n + 1)
    (hc : color p n x = color p n y) : x = y := by
  funext i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (period p n + 1)).mp
    (congrFun (color_eq.mp hc) i)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa only [Int.natAbs_natCast] using h i))).symm

theorem address_injective (p : ℕ) : Function.Injective (address p) := by
  intro x y h
  let n := univ.sup (fun i => (y i - x i).natAbs)
  exact separated p n x y (fun i => (le_sup (f := fun j => (y j - x j).natAbs)
    (mem_univ i)).trans_lt (period_gt p n)) (congrFun (congrArg ofLex h) n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance.Phase
end
