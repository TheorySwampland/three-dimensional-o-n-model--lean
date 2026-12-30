module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two choices with the same divergence on common walls agree up to
an exponentially small error. A sixth-power gain from the smallest wall
absorbs both the price there and the change of units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

def Control.comparison (g : Control) (H : ℝ) :=
  g.C * (exp (6*g.span)*(2*H) + 2*(g.C*(6*H)))

variable {ν : Grid.Law} {V : ℝ → Fin 3 → Observable} {t s y H d T : ℝ} {A B : Observable}
    {g : Control} {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}

theorem Control.comparison_pos (g : Control) (hh : 0 < H) : 0 < g.comparison H := by
  have := g.pos
  unfold comparison
  positivity

private theorem sixth_power (hh : 0 ≤ H) (hd : 0 ≤ d) (hy : |y-t| ≤ d/16) :
    exp (-6*(y-(t-d))) * (2*H * exp (4*d)) ≤ 2*H * exp (-d) := by
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hd,(abs_le.mp hy).1])) (mul_nonneg zero_le_two hh)

theorem Access.agree (h : Access g ν Y O T) (hh : 0 ≤ H) (hd : 0 ≤ d)
    (ht : T ≤ t-d) (hY : ∀ x ∈ Icc (t-d) (t+d), Y x ∈ O)
    (hab : ∀ x ∈ Icc (t-d) (t+d),
      Common ν (V x) x H d (inUnit x t A) ∧ Common ν (V x) x H d (inUnit x s B))
    (hy : |y-t| ≤ d/16) :
    Reading ν (exp (t-d)/2) (A - inUnit t s B) ∧
    prediction (A - inUnit t s B) ⌊exp y⌋₊ ≤ g.comparison H * exp (-d) := by
  have hs : t-d ≤ y := by linarith only [hd,(abs_le.mp hy).1]
  have hu : y ≤ t+d := by linarith only [hd,(abs_le.mp hy).2]
  have he (x : ℝ) : inUnit t x (inUnit x t A - inUnit x s B) = A - inUnit t s B := by
    rw [inUnit_sub,inUnit_comp,inUnit_comp,inUnit_self]
  obtain ⟨ha,hb⟩ := hab _ ⟨le_rfl,hs.trans hu⟩
  have hr := ha.diff_read hb t
  have hp := ha.diff_price hb hh (show t-(t-d) ≤ d by linarith)
  rw [he] at hr hp
  have hg (x : ℝ) (hx : x ∈ Icc (t-d) y) :
      m (exp x) (grad (exp x) (A - inUnit t s B)) ≤ 6*H * exp (-d) := by
    obtain ⟨hx₁,hx₂⟩ := hab x ⟨hx.1,hx.2.trans hu⟩
    rw [← he x]
    exact hx₁.diff_grad hx₂ hh (by linarith only [hx.1])
  have hε : 0 ≤ 6*H * exp (-d) := by positivity
  have h₁ := h.scalar_transfer ht hs (fun x hx => hY _ ⟨hx.1,hx.2.trans hu⟩) hr hε hg
  refine ⟨hr,h₁.trans ?_⟩
  have h₂ := (mul_le_mul_of_nonneg_left hp (exp_pos (-6*(y-(t-d)))).le).trans
    (sixth_power hh hd hy)
  rw [mul_assoc (exp (6*g.span))]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) le_rfl) g.pos.le).trans_eq
    (by unfold Control.comparison; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
