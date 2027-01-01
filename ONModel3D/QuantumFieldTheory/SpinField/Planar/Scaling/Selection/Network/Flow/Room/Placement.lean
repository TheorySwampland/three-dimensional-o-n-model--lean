module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
import Mathlib.Tactic.Ring

/-! Sending a local arm back to the original sphere gives exactly the arm used by the analytic insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Letter.Period.Magnetic
open Slot (scale shrinkBy)
open scoped Classical

variable {κ : Type} {F : Frame κ} {w : Family} {g : Sphere}

theorem place_join (b : Point 2) (a : Spacing) (w v : Family) :
    Placement.place b a (join w v) = join (Placement.place b a w) (Placement.place b a v) := by
  apply congrArg (Sigma.mk (w.1+v.1))
  funext i
  cases i using Fin.addCases with
  | left i => simp only [Placement.place,Placement.translate,shrinkBy,join,Function.comp_apply,
      Fin.append_left]
  | right i => simp only [Placement.place,Placement.translate,shrinkBy,join,Function.comp_apply,
      Fin.append_right]

theorem scale_dial (F : Frame κ) (n : ℕ) :
    (dial F.ratio (-(n:ℤ))).val = (Slot.scale F n).val := by
  change F.ratio.val^(-(n:ℤ)) = _
  rw [zpow_neg,zpow_natCast,Slot.scale_val]

theorem place_ring (g : Sphere) (F : Frame κ) (n : ℕ) :
    Placement.place g.1 g.2 (Flow.ring (0,Slot.scale F n) n) =
      Flow.ring (resize (dial F.ratio (-(n:ℤ))) g) n := by
  cases n with
  | zero =>
    apply congrArg (Sigma.mk 0)
    exact funext fun i => Fin.elim0 i
  | succ n =>
    apply congrArg (Sigma.mk 1)
    funext i
    have hx : g.2.val • (0:Point 2)+g.1 = g.1 := by rw [smul_zero,zero_add]
    have hu : g.2*(Slot.scale F (n+1)) = (dial F.ratio (-((n+1:ℕ):ℤ)))*g.2 := by
      apply Subtype.ext
      rw [spacing_mul,spacing_mul,scale_dial,mul_comm]
    exact congrArg Sum.inr (Prod.ext hx (Prod.ext hu rfl))

theorem place_low (g : Sphere) (F : Frame κ) (n : ℕ) (i : Fin F.ends.count) :
    Placement.place g.1 g.2 (shrinkBy (Slot.scale F n) (F.lowWord i)) =
      (F.ends.inner i).at F.ends.unit (resize (dial F.ratio (-(n:ℤ))) g) := by
  apply congrArg (Sigma.mk (F.ends.inner i).size)
  funext j
  let x := (F.ends.inner i).point j
  have hx : g.2.val • ((Slot.scale F n).val • ((0:Point 2) + (1:ℝ) • x)) + g.1 =
      g.1 + ((dial F.ratio (-(n:ℤ))).val * g.2.val) • x := by
    rw [one_smul,zero_add,smul_smul,scale_dial,mul_comm,add_comm]
  have hu : g.2*(Slot.scale F n * (F.ends.unit*Frame.unit.2)) =
      F.ends.unit*(dial F.ratio (-(n:ℤ))*g.2) := by
    apply Subtype.ext
    simp only [spacing_mul,scale_dial,Frame.unit]
    ring
  exact congrArg Sum.inl (Prod.ext hx (Prod.ext hu rfl))

theorem place_arm (g : Sphere) (F : Frame κ) (n : ℕ) (i : Fin F.ends.count) :
    Placement.place g.1 g.2 (Slot.arm F n (F.lowWord i)) =
      Flow.arm F.ratio F.ends.unit (F.ends.inner i) g n := by
  rw [Slot.arm,place_join,place_ring,place_low,Flow.arm,Nat.cast_add,Nat.cast_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
