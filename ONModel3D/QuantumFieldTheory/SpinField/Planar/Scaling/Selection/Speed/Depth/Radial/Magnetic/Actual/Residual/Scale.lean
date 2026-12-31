module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Work in sixty-fourths of a power. This leaves integer margins
for a bootstrap starting from the one-eighth-power estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Asymptotics Meet Meet.Trajectory
open Real (log)

def unitScale (a : ℕ → ℝ) (s : ℕ) := a s^((1:ℝ)/64)

variable {l : Filter ℕ} {a w : ℕ → ℝ} {B : ℝ}

theorem unit_positive (ha : PositiveScale l a) : PositiveScale l (unitScale a) := by
  refine ⟨ha.pos.mono fun _ hp => Real.rpow_pos_of_pos hp _,?_⟩
  unfold unitScale
  simpa only [Real.zero_rpow (by norm_num : (1:ℝ)/64 ≠ 0)] using
    ha.zero.rpow_const (p := (1:ℝ)/64) (.inr (by norm_num))

theorem unit_power {s : ℕ} (hp : 0 < a s) (k : ℕ) :
    unitScale a s^k = a s^((k:ℝ)/64) := by
  rw [unitScale,← Real.rpow_mul_natCast hp.le]
  congr 1
  ring

theorem unit_exact {s : ℕ} (hp : 0 < a s) (n : ℕ) :
    unitScale a s^(64*n) = a s^n := by
  rw [unit_power hp,← Real.rpow_natCast (a s) n]
  congr 1
  push_cast
  ring

theorem window_units (ha : PositiveScale l a) :
    ∀ᶠ s in l, window (unitScale a) s ≤ window a s ∧
      window a s ≤ 64*window (unitScale a) s := by
  filter_upwards [ha.pos,ha.large] with s hp hs
  rw [window,unitScale,Real.log_rpow hp,window]
  unfold window at hs
  constructor <;> linarith only [hs]

theorem unit_length (ha : PositiveScale l a) (hw : window a =O[l] window w) :
    window (unitScale a) =O[l] window w := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans hw
  filter_upwards [window_units ha,(unit_positive ha).large] with s hs hu
  rw [Real.norm_of_nonneg (zero_le_one.trans hu)]
  exact hs.1

def remap (ha : PositiveScale l a) (i : Position l a) : Position l (unitScale a) := by
  refine ⟨i.val,?_⟩
  obtain ⟨D,hD,ht⟩ := i.size
  refine ⟨D*64,by positivity,?_⟩
  filter_upwards [window_units ha,ht] with s hs hi
  rw [mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left hs.2 hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
