module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Annulus

/-! At each halving the annulus and the remaining ball together cost
at most the full envelope bound. The mass at the final radius tends to
zero on the selected tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter
open Scaling.FirstZero.Return (Tail)
open scoped Topology

variable {ν : History.State} (A : Sample.Family ν) {U : Tail} {r : ℝ}

private theorem half_step (h : Shape (profile A U)) (hr : 0 < r) :
    mass A U r - 216*r^3*envelope (profile A U) r ≤
      mass A U (r/2) - 216*(r/2)^3*envelope (profile A U) (r/2) := by
  have hs := h.scale (half_pos hr) (half_le_self hr.le)
  have he := h.le_envelope (half_pos hr)
  linarith only [mass_step A U hr, mul_le_mul_of_nonneg_left hs hr.le,
    mul_le_mul_of_nonneg_left he (pow_nonneg hr.le 3)]

theorem mass_le (he : A.E ∈ U.val) (h : Shape (profile A U)) (hr : 0 < r) :
    mass A U r ≤ 216*r^3*envelope (profile A U) r := by
  let t (n : ℕ) := r / 2^n
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hz : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht⟩
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hb (n : ℕ) : mass A U r - 216*r^3*envelope (profile A U) r ≤
      mass A U (t n) - 216*(t n)^3*envelope (profile A U) (t n) := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
      rw [show t (n+1) = t n / 2 by unfold t; rw [pow_succ, div_div]]
      exact ih.trans (half_step A h (ht n))
  refine sub_nonpos.mp (ge_of_tendsto' ((mass_small A he).comp hz) fun n => ?_)
  exact (hb n).trans (sub_le_self _ (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (ht n).le 3)) (h.envelope_pos (ht n)).le))

theorem box_bound (he : A.E ∈ U.val) (h : Shape (profile A U)) (hr : 0 < r) :
    ∀ᶠ n in (U.val : Filter ℕ), volume A r n ≤ 217*r^3*envelope (profile A U) r := by
  refine (volume_limit A U hr).eventually_le_const ((mass_le A he h hr).trans_lt ?_)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num)
    (pow_pos hr 3)) (h.envelope_pos hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
