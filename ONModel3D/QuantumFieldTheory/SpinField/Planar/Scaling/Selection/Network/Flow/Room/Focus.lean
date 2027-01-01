module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Center a family at the insertion sphere and change to unit scale while preserving its period lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Letter.Period.Magnetic
open Slot (scale shrinkBy)
open scoped Classical

variable {κ : Type} {F : Frame κ} {w : Family} {g : Sphere}

def inverseUnit (g : Sphere) : Spacing := ⟨g.2.val⁻¹,inv_pos.mpr g.2.property⟩

def focus (g : Sphere) (w : Family) : Family :=
  Placement.place (-(g.2.val⁻¹ • g.1)) (inverseUnit g) w

theorem place_focus (g : Sphere) (w : Family) : Placement.place g.1 g.2 (focus g w) = w := by
  have he (x : Point 2) :
      g.2.val • (g.2.val⁻¹ • x + -(g.2.val⁻¹ • g.1)) + g.1 = x := by
    rw [smul_add,smul_neg,smul_smul,smul_smul,mul_inv_cancel₀ g.2.property.ne',
      one_smul,one_smul,add_assoc,neg_add_cancel,add_zero]
  have ht (a : Spacing) : (⟨g.2.val * (g.2.val⁻¹ * a.val),
      mul_pos g.2.property (mul_pos (inv_pos.mpr g.2.property) a.property)⟩ : Spacing) = a :=
    Subtype.ext (by dsimp; rw [← mul_assoc,mul_inv_cancel₀ g.2.property.ne',one_mul])
  have h (i : Item) :
      Placement.shift g.1 (Item.scale g.2
        (Placement.shift (-(g.2.val⁻¹ • g.1)) (Item.scale (inverseUnit g) i))) = i := by
    rcases i with ⟨x,a,c⟩ | ⟨x,a,n⟩
    · exact congrArg Sum.inl (Prod.ext (he x) (Prod.ext (ht a) rfl))
    exact congrArg Sum.inr (Prod.ext (he x) (Prod.ext (ht a) rfl))
  rcases w with ⟨n,w⟩
  exact congrArg (Sigma.mk n) (funext fun i => h (w i))

theorem ClearAt.remote (h : ClearAt F w g) : Mark.Book.Remote F (focus g w) := by
  obtain ⟨p,hp⟩ := h.power
  have ht : (inverseUnit g).val = F.period^(-p) := by rw [zpow_neg,← hp]; rfl
  refine ⟨Placement.legal_place _ _ h.legal,Placement.tuned_place _ _ ht h.tuned,fun i => ?_⟩
  let x := w.2 i
  have hs : radius ((focus g w).2 i).center = g.2.val⁻¹ * radius (x.center - g.1) := by
    change radius (Placement.shift (-(g.2.val⁻¹ • g.1)) (Item.scale (inverseUnit g) x)).center = _
    rw [Placement.center_shift,Item.center_scale,← sub_eq_add_neg]
    change radius (g.2.val⁻¹ • x.center - g.2.val⁻¹ • g.1) = _
    rw [← smul_sub,Stress.Geometry.radius_smul (inv_pos.mpr g.2.property).le]
  have hl : ((focus g w).2 i).last F.ratio.val = g.2.val⁻¹ * x.last F.ratio.val :=
    (Placement.last_shift (-(g.2.val⁻¹ • g.1)) F.ratio.val (Item.scale (inverseUnit g) x)).trans (Item.last_scale _ _ _)
  have hh : ((focus g w).2 i).hole F.protect = g.2.val⁻¹ * x.hole F.protect :=
    (Placement.hole_shift (-(g.2.val⁻¹ • g.1)) F.protect (Item.scale (inverseUnit g) x)).trans (Item.hole_scale _ _ _)
  rw [Mark.Tree.Clear,Mark.Tree.Surround,hs,hl,hh]
  rcases h.clear i with h₁|h₁
  · left
    rw [mul_left_comm F.protect,← inv_mul_cancel₀ g.2.property.ne',← mul_add,
      mul_lt_mul_iff_right₀ (inv_pos.mpr g.2.property)]
    exact h₁
  right
  rw [← inv_mul_cancel₀ g.2.property.ne',← mul_add,mul_lt_mul_iff_right₀ (inv_pos.mpr g.2.property)]
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
