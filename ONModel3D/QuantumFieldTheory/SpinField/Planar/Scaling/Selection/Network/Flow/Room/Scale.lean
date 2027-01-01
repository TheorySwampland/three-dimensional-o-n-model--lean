module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the endpoint pair for an inward arm and a growing chain. The period division and multiplication are exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

variable {b : Spacing}

def bottom (b : Spacing) (s : Sphere) (n : ℕ) : Sphere :=
  resize (dial b (-(n:ℤ))) s

def top (b : Spacing) (s : Sphere) (n : ℕ) : Sphere :=
  resize (dial b (n:ℤ)) s

theorem top_val (b : Spacing) (s : Sphere) (n : ℕ) :
    (top b s n).2.val = s.2.val * b.val^n := by
  change b.val^(n:ℤ)*s.2.val = _
  rw [zpow_natCast,mul_comm]

theorem bottom_val (b : Spacing) (s : Sphere) (n : ℕ) :
    (bottom b s n).2.val = (b.val^n)⁻¹*s.2.val := by
  change b.val^(-(n:ℤ))*s.2.val = _
  rw [zpow_neg,zpow_natCast]

theorem line_in (hb : 1 ≤ b.val) (s : Sphere) (n : ℕ) : Line b.val n (bottom b s n) s := by
  refine ⟨hb,rfl,?_⟩
  rw [bottom_val]
  have hp : 0 < b.val := b.property
  field_simp

theorem line_out (hb : 1 ≤ b.val) (s : Sphere) (n : ℕ) : Line b.val n s (top b s n) :=
  ⟨hb,rfl,top_val _ _ _⟩

theorem bottom_step (b : Spacing) (s : Sphere) (n : ℕ) :
    (bottom b s (n+1)).2.val = (bottom b s n).2.val / b.val := by
  rw [bottom_val,bottom_val,pow_succ,mul_inv,div_eq_mul_inv]
  ring

theorem arm_eq (b τ : Spacing) (t : Pattern) (s : Sphere) (n : ℕ) :
    arm b τ t s n = join (ring (bottom b s n) n) (t.at τ (bottom b s (n+1))) := by
  rw [arm,bottom,bottom,Nat.cast_add,Nat.cast_one]

theorem crown_eq (b τ : Spacing) (t : Pattern) (s : Sphere) (n : ℕ) :
    reachOut b τ t (bottom b s 1) n = join (ring s n) (t.at τ (top b s n)) := by
  have hp := b.property.ne'
  have h₁ : resize b (bottom b s 1) = s := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change b.val * (bottom b s 1).2.val = s.2.val
    rw [bottom_val,pow_one,mul_inv_cancel_left₀ hp]
  have h₂ : resize (dial b (n+1:ℤ)) (bottom b s 1) = top b s n := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change b.val^((n:ℤ)+1) * (bottom b s 1).2.val = (top b s n).2.val
    rw [bottom_val,pow_one,top_val,zpow_add₀ hp,zpow_natCast,zpow_one,mul_assoc,
      mul_inv_cancel_left₀ hp,mul_comm]
  rw [reachOut,h₁,h₂]

theorem same_line (hb : 1 ≤ b.val) (s : Sphere) (n : ℕ) :
    Line b.val n (resize b s) (top b s (n+1)) := by
  refine ⟨hb,rfl,?_⟩
  rw [top_val,pow_succ]
  change _ = b.val*s.2.val*b.val^n
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
