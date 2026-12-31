module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only a logarithmic number of steps is required. The bound
is independent of the length of the chord because the smallest
hole has fixed relative radius at a given width parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


def count (s : ℝ) := ⌈10^20*s^16⌉₊

theorem count_le (hs : 1 ≤ s) : ((count s:ℕ):ℝ)+1 ≤ (2*10^20)*s^16 := by
  have hi : ((count s:ℕ):ℝ) < 10^20*s^16 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hi,one_le_pow₀ hs (n := 16)]

theorem power_small (hs : 1 ≤ s) :
    decay^(count s) ≤ exp (-((4*s)^16)) / 10000000 := by
  have h₁ : decay ≤ exp (-1/1000000) := by
    unfold decay
    linarith only [Real.add_one_le_exp (-1/1000000)]
  have h₂ := pow_le_pow_left₀ decay_mem.1.le h₁ (count s)
  rw [← exp_natCast_mul] at h₂
  have hn : 10^20*s^16 ≤ ((count s:ℕ):ℝ) := Nat.le_ceil _
  have hm : ((count s:ℕ):ℝ) * (-1/1000000) ≤ -((4*s)^16) - 10000000 := by
    rw [mul_pow]
    linarith only [hn,one_le_pow₀ hs (n := 16)]
  refine (h₂.trans (exp_le_exp.mpr hm)).trans ?_
  rw [exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
    (by linarith only [Real.add_one_le_exp 10000000])

variable {q : ℝ}

theorem final_size (hs : 1 ≤ s) (hq : q ∈ Ioc (0:ℝ) p)
    (hb : q ≤ 2000000*b) (ht : hole p s ≤ t) :
    remainder q (count s) ∈ Ioc (0:ℝ) (p/1000000) ∧
    remainder q (count s) ≤ 2*b ∧ 100*remainder q (count s) ≤ t := by
  have hh := mul_le_mul_of_nonneg_right (power_small hs) hq.1.le
  have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (show 0 ≤ (4*s)^16 from by positivity))
  have hi := mul_le_mul_of_nonneg_right hl hq.1.le
  have hu := mul_le_mul_of_nonneg_left hq.2 (Real.exp_pos (-((4*s)^16))).le
  refine ⟨⟨rem_pos hq.1 _,?_⟩,?_,?_⟩
  · unfold remainder
    linarith only [hh,hi,hq.2,hq.1]
  · unfold remainder
    linarith only [hh,hi,hb,hq.1]
  unfold remainder
  unfold hole Hinge.width at ht
  linarith only [hh,hu,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
