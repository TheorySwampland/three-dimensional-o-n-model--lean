module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Past
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Observed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed offsets of logarithmic size stay on the same observation
window. Uniform growth controls the window at each moved visit without
fixing the sign of the offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Meet Real
open Meet.Weight (actual threshold)
open Actual.Ancestor.Shift.Scale (Bounded Rapid)
open scoped Classical

variable {g : Filter ℕ} {w J : ℕ → ℝ} {H : ℕ → ℕ}

def ShortRange (g : Filter ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ) : Prop :=
  ∃ b : ℕ, ∀ᶠ s in g, (H s:ℝ) ≤ b * window w s

theorem short_range (hw : PositiveScale g w) (b k C : ℕ) :
    ShortRange g w (fun s => depth w b s * k + C) := by
  refine ⟨(b+1)*k+C,?_⟩
  filter_upwards [hw.upper_depth b,hw.large] with s hs hu
  push_cast
  refine (add_le_add (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg k))
    (le_mul_of_one_le_right (Nat.cast_nonneg C) hu)).trans_eq ?_
  ring

variable (h : ShortRange g w H) (hw : PositiveScale g w) (hJ : Depth.Common g w J)
include h

theorem ShortRange.bounded : Bounded g w (fun s => exp (H s)) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,Nat.cast_nonneg _,hb.mono fun s hs => ⟨(exp_pos _).le,exp_le_exp.mpr hs⟩⟩

include hw hJ

theorem ShortRange.inside : ∀ᶠ s in g, (H s:ℝ) ≤ Meet.Weight.threshold w J s := by
  obtain ⟨b,hb⟩ := h
  filter_upwards [hb,(Coupling.graph_room hw hJ).graphs b] with s hs ht using hs.trans ht

theorem ShortRange.move {P : ℕ → Prop} (hp : ∀ᶠ s in g, P s) :
    ∀ᶠ s in g, ∀ t : ℤ, t.natAbs ≤ H s → P (Depth.move t s) := by
  filter_upwards [h.inside hw hJ,Lag.Ordinary.previous hw hJ hp] with s hs he t ht
  exact he t ((Nat.cast_le.mpr ht).trans hs)

theorem ShortRange.window_le (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n) :
    ∀ᶠ s in g, ∀ t : ℤ, t.natAbs ≤ H s → window w s ≤ 2 * window w (Depth.move t s) := by
  obtain ⟨b,hb⟩ := h
  let δ := (1/4:ℝ) / ((b:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * b ≤ 1/4 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hr := Coupling.graph_room hw hJ
  filter_upwards [hw.pos,hw.large,hb,hr.interior b,hw.window_top.eventually_ge_atTop (4*log 4),
    hJ.growth hw hu (by norm_num) hn hδ 1] with s hs hw' hb' hi hl he t ht
  have h₁ : (Nat.dist s (Depth.move t s):ℝ) ≤ b * window w s :=
    (Nat.cast_le.mpr ((Depth.move_dist t s).trans ht)).trans hb'
  have hx : (Nat.dist s (Depth.move t s):ℝ) ≤ 1 * actual w J s := by
    rw [one_mul]
    exact h₁.trans ((lower_depth w b s).trans (Nat.cast_le.mpr hi))
  obtain ⟨h₂,h₂'⟩ := he _ hx
  have h₃ : 0 < w (Depth.move t s) :=
    pos_of_mul_pos_right (pos_of_mul_pos_left (hs.trans_le h₂') (exp_pos _).le) (by norm_num)
  have h₄ := log_le_log h₃ h₂
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) hs.ne'] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₁ hδ.le
  rw [← mul_assoc] at h₅
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hw'))
  unfold window at *
  linarith only [h₄,h₆,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
