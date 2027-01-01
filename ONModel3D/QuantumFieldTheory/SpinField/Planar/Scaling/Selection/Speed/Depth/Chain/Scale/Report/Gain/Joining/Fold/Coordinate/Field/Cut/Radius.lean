module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The smaller of the genuine energy cutoff and the squared logarithmic window still beats every fixed exponential accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Filter Finset Meet Real
open Ancestor.Shift.Scale (Bounded Rapid radius bounded_radius constant positive)
open scoped Classical

variable {l : Filter ℕ} {a F : ℕ → ℝ} {N : ℕ → ℕ} {k B : ℕ} {δ D : ℝ}

theorem radius_decay (ha : PositiveScale l a) (hB : 1 ≤ B) (hd : 0 < δ) :
    Rapid l a (fun s => exp (-(δ*cap (radius a B s) ⌈window a s^2⌉₊))) := by
  intro d h₀
  have hr := Shift.Scale.rapid_radius ha hB (by positivity : 0 < δ/8)
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop (d/δ),hr d h₀,
    Shift.Scale.room ha hB (le_refl (B+1))]
    with s hs hl he hN
  refine ⟨(exp_pos _).le,?_⟩
  have hL := zero_le_one.trans hs
  unfold cap
  rcases le_total ⌈window a s^2⌉₊ (4*radius a B s/16) with h|h
  · rw [min_eq_left h,exp_le_exp,neg_le_neg_iff]
    rw [div_le_iff₀ hd] at hl
    refine (mul_le_mul_of_nonneg_right hl hL).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hd.le)
    exact le_of_eq (by ring)
  rw [min_eq_right h]
  refine le_trans ?_ he.2
  rw [exp_le_exp,neg_le_neg_iff]
  have hx : (radius a B s:ℝ) ≤ 8*((4*radius a B s/16:ℕ):ℝ) :=
    by exact_mod_cast (show radius a B s ≤ 8*(4*radius a B s/16) by omega)
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ δ/8)).trans_eq (by ring)

theorem rapid_le (ha : PositiveScale l a) (h : Rapid l a F) (M : ℕ) :
    ∀ᶠ s in l, F s ≤ a s^M := by
  filter_upwards [ha.pos,h M (Nat.cast_nonneg _)] with s hs hi
  refine hi.2.trans ?_
  rw [show a s^M = exp ((M:ℝ)*log (a s)) by rw [exp_natCast_mul,exp_log hs],exp_le_exp]
  unfold window
  linarith only [Nat.cast_nonneg (α := ℝ) M]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
