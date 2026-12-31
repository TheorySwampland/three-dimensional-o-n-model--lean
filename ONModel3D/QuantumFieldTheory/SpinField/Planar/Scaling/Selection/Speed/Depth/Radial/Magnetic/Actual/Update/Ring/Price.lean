module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponentially priced panel. The number of extra moments
depends only on the chosen response degree and output moment.
The decay and volume constants may be chosen later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Filter Finset
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Carrier.Balance
open Real (exp)

def span (d : ℕ) := 16*8^d
def reserve (d : ℕ) := Fibre.exponent d + 6
def start (d s : ℕ) := s / span d

theorem span_pos (d : ℕ) : 0 < span d := by unfold span; positivity

theorem cover_eq (d r : ℕ) : cover d r = span d * r := by
  unfold cover span radius
  rw [mul_assoc]

theorem cover_start (d s : ℕ) : cover d (start d s) ≤ s := by
  rw [cover_eq,start]
  exact Nat.mul_div_le _ _

theorem start_le {d s : ℕ} (h : span d ≤ s) :
    (s:ℝ) ≤ 2*(span d:ℝ)*(start d s:ℝ) := by
  have ht := Nat.mod_add_div s (span d)
  have hr := Nat.mod_lt s (span_pos d)
  have ha := Nat.le_mul_of_pos_right (span d) (Nat.div_pos h (span_pos d))
  have he : s ≤ 2*span d*(s/span d) := by rw [mul_assoc]; omega
  exact_mod_cast he

variable {d m k s : ℕ} {x c δ C D : ℝ}

def scale (d : ℕ) (hx : 256 ≤ x) : Precision where
  H := exp x
  E := exp (-((reserve d:ℝ)*x))
  reserve := reserve d
  large := (by linarith only [hx] : 256 ≤ x + 1).trans (Real.add_one_le_exp x)
  positive := Real.exp_pos _
  small := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _)
    (by linarith only [hx])))
  tail := by
    rw [← Real.exp_natCast_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem scale_error (d : ℕ) (hx : 256 ≤ x) :
    (scale d hx).err (Fibre.exponent d + 5) = exp (-x) := by
  unfold Precision.err
  simp only [scale,reserve,← Real.exp_natCast_mul,← Real.exp_add]
  congr 1
  push_cast
  ring

theorem large_panel (m : ℕ) (h : 0 < c) :
    ∀ᶠ s : ℕ in atTop, ∀ d (hx : 256 ≤ c*s), Within (scale d hx) (combine (2*s) m) := by
  have ht : Tendsto (fun s : ℕ => c*s) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h
  filter_upwards [ht.eventually (eventual_growth (inv_pos.mpr h) m 1 zero_le_one),
    ht.eventually (eventual_growth (inv_pos.mpr h) m 3 (by norm_num : (0:ℝ) ≤ 27))]
    with s h₁ h₂ d hx
  have hs : s ≤ logRadius c⁻¹ (c*s) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    simpa only [inv_mul_cancel_left₀ h.ne'] using logRadius_lower c⁻¹ (c*s)
  have hn := combine_mono m (by omega : 2*s ≤ 128*logRadius c⁻¹ (c*s))
  refine ⟨?_,(box_size (Nat.le_succ _)).trans (h₂ _ hn)⟩
  simpa only [scale,Nat.cast_add,Nat.cast_one,add_comm,pow_one,one_mul] using h₁ _ hn

theorem large_budget (d : ℕ) (h : 0 < c) :
    ∀ᶠ s : ℕ in atTop, ∀ hx : 256 ≤ c*s, Fibre.Budget (scale d hx) d := by
  have ht : Tendsto (fun s : ℕ => c*s) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h
  filter_upwards [ht.eventually (eventual_constant (2*Fibre.cost d)),
    ht.eventually (eventual_constant (2*Fibre.loss d)),
    ht.eventually (eventual_constant (Fibre.loss d*4^d)),
    ht.eventually (eventual_constant (2^(d+1)))] with s h₁ h₂ h₃ h₄ hx
  exact ⟨h₁,h₂,h₃,h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
