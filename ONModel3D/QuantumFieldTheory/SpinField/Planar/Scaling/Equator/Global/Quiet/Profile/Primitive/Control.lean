module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common constants for the two parts of the primitive construction.
Wall multipliers may vary at each step within a bounded interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Real Set

structure Control where
  C : ℝ
  δ : ℝ
  large : 4 ≤ C
  gap : δ ∈ Ioc 0 1

namespace Control

variable (p : Control)

def c := p.δ / 32

def span := log p.C

def reserve := 1 + 2*p.C

def vector := p.C * p.reserve

def gain := 3*p.C * ((1+p.C)*p.vector + 1)

def scalar := 2 * p.gain * exp (4*p.span)

def cost := p.C * exp (4*p.span) * p.scalar + p.C * p.vector

theorem pos : 0 < p.C := lt_of_lt_of_le (by norm_num) p.large

theorem one_le : 1 ≤ p.C := le_trans (by norm_num) p.large

theorem rate : 0 < p.c := div_pos p.gap.1 (by norm_num)

theorem small : p.c ≤ 1/32 := div_le_div_of_nonneg_right p.gap.2 (by norm_num)

theorem gap_eq : p.δ = 32*p.c := by unfold c; ring

theorem span_pos : 0 < p.span := log_pos (lt_of_lt_of_le (by norm_num) p.large)

theorem reserve_pos : 0 < p.reserve := by
  have := p.pos
  unfold reserve
  positivity

theorem vector_pos : 0 < p.vector := mul_pos p.pos p.reserve_pos

theorem gain_pos : 0 < p.gain := by
  have := p.pos
  have := p.vector_pos
  unfold gain
  positivity

theorem scalar_pos : 0 < p.scalar := mul_pos (mul_pos two_pos p.gain_pos) (exp_pos _)

theorem cost_pos : 0 < p.cost :=
  add_pos (mul_pos (mul_pos p.pos (exp_pos _)) p.scalar_pos) (mul_pos p.pos p.vector_pos)

theorem reserve_le : p.reserve ≤ p.vector := le_mul_of_one_le_left p.reserve_pos.le p.one_le

theorem rate_le {r : ℝ} (hr : r ∈ Ioc 0 p.c) : r ≤ 1 :=
  hr.2.trans (p.small.trans (by norm_num))

theorem step {B : ℝ} (hb : B ∈ Icc 4 p.C) :
    log B ∈ Icc (log 4) p.span :=
  ⟨log_le_log (by norm_num) hb.1,log_le_log (lt_of_lt_of_le (by norm_num) hb.1) hb.2⟩

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end
