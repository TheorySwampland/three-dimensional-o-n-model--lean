module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! # Changing the transfer direction in a weighted rectangular torus -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open NonGaussian (betaChi)

variable {n : ℕ} {H B d : ℕ+}

private def swapSite : (ZMod H.val × Section B d) ≃ (ZMod B.val × Section H d) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regard the first section coordinate as the new transfer coordinate. -/
def swapPath : (ZMod H.val → Layer n B d) ≃ (ZMod B.val → Layer n H d) where
  toFun x c i := x i.1 (c, i.2)
  invFun y t p := y p.1 (t, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem swapPath_apply (x : ZMod H.val → Layer n B d) (c : ZMod B.val) (i : Section H d) :
    swapPath x c i = x i.1 (c, i.2) := rfl

/-- The closed path weight of an individual field is independent of which of
the first two axes is used for the transfer. -/
theorem swapPath_weight (x : ZMod H.val → Layer n B d) :
    (∏ t, layer n B d (x t) (x (t+1))) =
      ∏ c, layer n H d (swapPath x c) (swapPath x (c+1)) := by
  let y := swapPath x
  change (∏ t, ((Kernel.transfer betaChi (Angular.canonical n) (· + (1, 0)) (· + (0, 1))
    (x t) (x (t+1)) : ℝ) : ℂ)) =
    ∏ c, ((Kernel.transfer betaChi (Angular.canonical n) (· + (1, 0)) (· + (0, 1))
      (y c) (y (c+1)) : ℝ) : ℂ)
  simp only [← Complex.ofReal_prod, Cycle.transfer_path]
  apply congrArg Complex.ofReal
  rw [Fintype.card_congr (swapPath (n := n) (H := H) (B := B) (d := d))]
  congr 1
  let f (t : ZMod H.val) (p : Section B d) :=
    Kernel.bond betaChi (Angular.canonical n (x t p)) (Angular.canonical n (x t (p + (1,0)))) *
    Kernel.bond betaChi (Angular.canonical n (x t p)) (Angular.canonical n (x t (p + (0,1)))) *
    Kernel.bond betaChi (Angular.canonical n (x t p)) (Angular.canonical n (x (t+1) p))
  let g (c : ZMod B.val) (p : Section H d) :=
    Kernel.bond betaChi (Angular.canonical n (y c p)) (Angular.canonical n (y c (p + (1,0)))) *
    Kernel.bond betaChi (Angular.canonical n (y c p)) (Angular.canonical n (y c (p + (0,1)))) *
    Kernel.bond betaChi (Angular.canonical n (y c p)) (Angular.canonical n (y (c+1) p))
  change (∏ t, ∏ p, f t p) = ∏ c, ∏ p, g c p
  rw [← Fintype.prod_prod_type (fun p : ZMod H.val × Section B d => f p.1 p.2),
    ← Fintype.prod_prod_type (fun p : ZMod B.val × Section H d => g p.1 p.2)]
  refine Fintype.prod_equiv swapSite _ _ fun ⟨t,c,z⟩ => ?_
  simp only [f, g, swapSite, Equiv.coe_fn_mk, y, swapPath_apply, Prod.mk_add_mk, add_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end
