module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Weight
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the support price after the block and growth
constants. The summed one-input contribution can therefore
be made smaller than any fixed positive requirement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

structure Budget (L C ε q : ℝ) : Prop where
  one : 1 ≤ q
  growth : 1 ≤ L
  input : 1 ≤ C
  target : 0 < ε
  geometric : L*(C/q) ≤ 1/2
  high : L*(C/q) ≤ ε/4

theorem prices (hL : 1 ≤ L) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ q in atTop, Budget L C ε q := by
  have ht := ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).const_mul L
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    ht.eventually_le_const (by positivity : 0 < ε/4)] with q hq he hg
  exact ⟨hq,hL,hC,hε,he,hg⟩

namespace Budget

variable (h : Budget L C ε q)
include h

theorem large (s : ℕ) : L^s*(C/q)^s ≤ (1/2:ℝ)^s := by
  have hl := zero_le_one.trans h.growth
  have hc := zero_le_one.trans h.input
  have hp := one_pos.trans_le h.one
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h.geometric s

theorem small (hs : 0 < s) : L^s*(C/q)^s ≤ ε/2 * (1/2:ℝ)^s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [pow_succ,pow_succ,pow_succ,mul_mul_mul_comm]
  exact (mul_le_mul (h.large n) h.high (by
    have hl := zero_le_one.trans h.growth
    have hc := zero_le_one.trans h.input
    have hp := one_pos.trans_le h.one
    positivity) (by positivity)).trans_eq (by ring)

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
