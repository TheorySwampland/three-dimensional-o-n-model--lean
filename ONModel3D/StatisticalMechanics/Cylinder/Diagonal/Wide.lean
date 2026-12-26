module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Box
import Mathlib.Tactic

/-! Cut the double prism across the short spatial direction. The seam becomes a translation along the long direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

open FixedCenter.Large.Fold (finEquiv_add_one val_finEquiv)

def wideChart (L : ℕ+) : Fin L.val × Plane L ≃ Box L where
  toFun u := (u.2.1, ZMod.finEquiv L.val u.1, u.2.2)
  invFun u := ((ZMod.finEquiv L.val).symm u.2.1, u.1, u.2.2)
  left_inv u := by simp
  right_inv u := by simp

def wideRows (P : Type) (L : ℕ+) : (Box L → P) ≃ (Fin L.val → Wide P L) :=
  ((wideChart L).symm.arrowCongr (Equiv.refl P)).trans (Equiv.curry _ _ _)

theorem wideRows_apply (σ : Box L → P) (j : Fin L.val) (z : Plane L) :
    wideRows P L σ j z = σ (wideChart L (j,z)) := rfl

def partner (d : Long L) (s : Fin L.val → Wide P L) (j : Fin L.val) : Wide P L :=
  if j.val + 1 = L.val then twist P d (s (j+1)) else s (j+1)

theorem partner_apply (d : Long L) (σ : Box L → P) (j : Fin L.val) (z : Plane L) :
    partner d (wideRows P L σ) j z = σ (across d (wideChart L (j,z))) := by
  rcases z with ⟨t, y⟩
  by_cases h : j.val + 1 = L.val <;>
    simp [partner, wideRows_apply, twist_apply, across, wideChart, val_finEquiv, h]

theorem twist_flat (d : Long L) (x : P → Spin N) (s : Wide P L) :
    flat x (twist P d s) = flat x s := by
  refine Fintype.sum_equiv (Equiv.addRight (d, (0 : ZMod L.val))) _ _ fun z => ?_
  simp only [twist_apply, Equiv.coe_addRight]
  rw [add_right_comm z (1, 0), add_right_comm z (0, 1)]

theorem twist_wt (d : Long L) (w : P → ℝ) (s : Wide P L) :
    wt w (twist P d s) = wt w s :=
  Equiv.prod_comp (Equiv.addRight (d, (0 : ZMod L.val))) (fun z => w (s z))

theorem partner_flat (d : Long L) (x : P → Spin N) (s : Fin L.val → Wide P L) (j : Fin L.val) :
    flat x (partner d s j) = flat x (s (j+1)) := by
  rw [partner]
  split
  · exact twist_flat _ _ _
  rfl

theorem partner_wt (d : Long L) (w : P → ℝ) (s : Fin L.val → Wide P L) (j : Fin L.val) :
    wt w (partner d s j) = wt w (s (j+1)) := by
  rw [partner]
  split
  · exact twist_wt _ _ _
  rfl

theorem wide_energy (d : Long L) (x : P → Spin N) (σ : Box L → P) :
    energy d (x ∘ σ) =
      ∑ j, (flat x (wideRows P L σ j) + side x (wideRows P L σ j) (partner d (wideRows P L σ) j)) := by
  rw [energy, ← (wideChart L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flat, side, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Function.comp_apply, wideRows_apply, partner_apply]
  rw [add_right_comm]
  simp [wideChart, add_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
