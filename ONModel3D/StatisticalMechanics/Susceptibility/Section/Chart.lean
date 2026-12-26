module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Prism
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Coordinates on an arbitrary square section tiled by smaller squares.
The local successor agrees with the global one except at the last residue
of a row or column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section

open Stiffness.Slab (Plate)
open FixedCenter.Large.Fold (val_finEquiv)

/-- Indices of the repeated squares. -/
abbrev Block (r : ℕ) := Fin r × Fin r

variable {r M : ℕ} [NeZero r] [NeZero M]

def axis (r M : ℕ) [NeZero r] [NeZero M] : Fin r × ZMod M ≃ ZMod (r*M) :=
  ((Equiv.prodCongr (Equiv.refl (Fin r)) (ZMod.finEquiv M).toEquiv.symm).trans
    finProdFinEquiv).trans (ZMod.finEquiv (r*M)).toEquiv

theorem axis_val (p : Fin r) (x : ZMod M) :
    (axis r M (p,x)).val = x.val + M * p.val := by
  change (ZMod.finEquiv (r*M) (finProdFinEquiv (p,(ZMod.finEquiv M).symm x))).val = _
  rw [val_finEquiv]
  change ((ZMod.finEquiv M).symm x).val + M * p.val = _
  rw [← val_finEquiv M ((ZMod.finEquiv M).symm x), RingEquiv.apply_symm_apply]

theorem axis_eq (p : Fin r) (x : ZMod M) :
    axis r M (p,x) = ((x.val + M * p.val : ℕ) : ZMod (r*M)) := by
  rw [← axis_val p x, ZMod.natCast_zmod_val]

theorem axis_succ (p : Fin r) {x : ZMod M} (hx : x ≠ -1) :
    axis r M (p,x+1) = axis r M (p,x) + 1 := by
  have h : x.val + 1 < M := by
    have h₁ := ZMod.val_lt x
    by_contra h₂
    apply hx
    rw [eq_neg_iff_add_eq_zero]
    have he := congrArg (fun n : ℕ => (n : ZMod M)) (show x.val + 1 = M by omega)
    simpa only [Nat.cast_add_one, ZMod.natCast_zmod_val, ZMod.natCast_self] using he
  have hv : (x+1).val = x.val + 1 := by
    simpa only [Nat.cast_add_one, ZMod.natCast_zmod_val] using ZMod.val_cast_of_lt h
  rw [axis_eq, axis_eq, hv, add_right_comm x.val 1, Nat.cast_add_one]

def chart (r M : ℕ) [NeZero r] [NeZero M] : Block r × Plate M ≃ Plate (r*M) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (axis r M) (axis r M))

theorem chart_apply (p : Block r) (x : Plate M) :
    chart r M (p,x) = (axis r M (p.1,x.1), axis r M (p.2,x.2)) := rfl

theorem chart_first (p : Block r) (x : Plate M) (hx : x.1 ≠ -1) :
    chart r M (p,x.1+1,x.2) = ((chart r M (p,x)).1 + 1, (chart r M (p,x)).2) :=
  Prod.ext (axis_succ p.1 hx) rfl

theorem chart_second (p : Block r) (x : Plate M) (hx : x.2 ≠ -1) :
    chart r M (p,x.1,x.2+1) = ((chart r M (p,x)).1, (chart r M (p,x)).2 + 1) :=
  Prod.ext rfl (axis_succ p.2 hx)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section
end
