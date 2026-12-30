module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radial separation for a template at either end of a chain. The bounds
do not depend on its length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Flow.Frame (unit)

namespace Frame

variable {κ : Type*} (F : Frame κ)

/-- The outer word in the frame of scale t. -/
def topWord (i : Fin F.ends.count) (t : Spacing) : Family :=
  (F.ends.outer i).at F.ends.unit (0,t)

/-- The inner word in the unit frame. -/
def lowWord (i : Fin F.ends.count) : Family := (F.ends.inner i).at F.ends.unit unit

/-- The position of the outer word relative to the first mark. -/
def summit (r : Spacing) (n : ℕ) : Spacing :=
  ⟨r.val * F.ratio.val^n,mul_pos r.property (pow_pos F.ratio.property _)⟩

theorem topWord_plain (i : Fin F.ends.count) (t : Spacing) : Plain (F.topWord i t) :=
  Pattern.plain _ _ _

theorem lowWord_plain (i : Fin F.ends.count) : Plain (F.lowWord i) :=
  Pattern.plain _ _ _

theorem summit_ge (r : Spacing) (n : ℕ) : r.val ≤ (F.summit r n).val :=
  le_mul_of_one_le_right r.property.le (one_le_pow₀ F.ratio_ge)

end Frame

namespace Fit

variable {κ : Type*} {F : Frame κ} (h : Fit F)
include h

theorem one : 1 ≤ F.protect := by linarith only [h.protect]

theorem pos : 0 < F.protect := zero_lt_one.trans_le h.one

theorem ratio_ge : F.protect ≤ F.ratio.val :=
  (le_self_pow₀ h.one (by decide : 2 ≠ 0)).trans h.ratio.le

theorem unit_le : F.ends.unit.val ≤ 1 := by
  have h₁ := le_mul_of_one_le_left F.ends.unit.property.le h.one
  linarith only [h₁,h.tiny]

theorem lower (i : Fin F.ends.count) (j : Fin (F.lowWord i).1) :
    radius (((F.lowWord i).2 j).center - 0) +
      F.protect * ((F.lowWord i).2 j).last F.ratio.val < 1 := by
  change radius ((0 : Point 2) + (1:ℝ) • (F.ends.inner i).point j - 0) +
    F.protect * (F.ends.unit.val * 1) < 1
  rw [sub_zero,one_smul,zero_add,mul_one]
  linarith only [h.low i j,h.tiny]

theorem upper (i : Fin F.ends.count) (t : Spacing) (j : Fin (F.topWord i t).1) :
    t.val + F.protect * ((F.topWord i t).2 j).last F.ratio.val <
      radius (((F.topWord i t).2 j).center - 0) := by
  change t.val + F.protect * (F.ends.unit.val * t.val) <
    radius ((0 : Point 2) + t.val • (F.ends.outer i).point j - 0)
  rw [sub_zero,zero_add,Stress.Geometry.radius_smul t.property.le]
  have h₁ : 1 + F.protect * F.ends.unit.val < radius ((F.ends.outer i).point j) :=
    by linarith only [h.tiny,(h.high i j).1]
  exact (le_of_eq (by ring)).trans_lt (mul_lt_mul_of_pos_left h₁ t.property)

theorem pair (i j : Fin F.ends.count) : Legal F.protect F.ratio.val
    (join (F.topWord i unit.2) (F.lowWord j)).2 :=
  Legal.join ((h.outer i).legal _) ((h.inner j).legal _)
    (FreePair.separated (q := unit) (r := 1) (h.upper i unit.2) (h.lower j))

theorem scene (i : Fin F.ends.count) (r : Spacing) (n : ℕ) {w : Family}
    (hw : Plain w) (hl : Legal F.protect F.ratio.val w.2)
    (hr : ∀ j, radius ((w.2 j).center - 0) + F.protect * (w.2 j).last F.ratio.val <
      r.val / F.protect) :
    Scene F.protect F.ratio.val (0,r) n (F.topWord i (F.summit r n)) w := by
  have hu := h.upper i (F.summit r n)
  have he := (div_le_self r.property.le h.one).trans (F.summit_ge r n)
  refine ⟨F.topWord_plain _ _,hw,(h.outer i).legal _,hl,
    FreePair.separated (q := unit) hu (fun j => (hr j).trans_le he),?_,fun _ => hr⟩
  intro hn j
  have hp : F.protect * (r.val * F.ratio.val^(n-1)) ≤ (F.summit r n).val := by
    cases n with
    | zero => exact absurd rfl hn
    | succ n =>
      change F.protect * (r.val * F.ratio.val^n) ≤ r.val * F.ratio.val^(n+1)
      rw [pow_succ,mul_comm F.protect,← mul_assoc r.val]
      exact mul_le_mul_of_nonneg_left h.ratio_ge (mul_nonneg r.property.le (pow_nonneg F.ratio.property.le _))
  exact (add_le_add_left hp _).trans_lt (hu j)

theorem ladder_scene (i j : Fin F.ends.count) (n : ℕ) :
    Scene F.protect F.ratio.val (0,F.ratio) n (F.topWord i (F.summit F.ratio n)) (F.lowWord j) :=
  h.scene i F.ratio n (F.lowWord_plain _) ((h.inner j).legal _) fun l =>
    (h.lower j l).trans_le ((one_le_div h.pos).mpr h.ratio_ge)

theorem crown_scene (i : Fin F.ends.count) (n : ℕ) :
    Scene F.protect F.ratio.val unit n (F.topWord i (F.summit unit.2 n)) vacant :=
  h.scene i unit.2 n (fun j => Fin.elim0 j) (fun {j} => Fin.elim0 j) (fun j => Fin.elim0 j)

theorem span_top {ε r : ℝ} (hε : ε*4 ≤ F.ends.unit.val) (i : Fin F.ends.count) (t : Spacing) :
    Span F.ratio.val ε r (4*t.val) (F.topWord i t) :=
  Pattern.span_outer (fun j => (h.high i j).2.le) h.unit_le hε

theorem span_low {ε : ℝ} (hε : ε*F.ratio.val ≤ F.ends.unit.val) (i : Fin F.ends.count) (n : ℕ) :
    Span F.ratio.val ε F.ratio.val (4*(F.summit F.ratio n).val) (F.lowWord i) :=
  Pattern.span_inner (fun j => (h.low i j).le.trans (by norm_num)) F.ratio_ge
    ((F.summit_ge _ _).trans (le_mul_of_one_le_left (F.summit _ _).property.le (by norm_num)))
    h.unit_le (hε.trans_eq (mul_one _).symm)

end Fit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
