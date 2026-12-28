module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Depth-independent control of the nonlinear response. The block
scale pays for the growth of the linear map. The amplitude of the
source can be chosen after all scale-dependent constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

open Filter
open scoped Topology

/-- Bounds valid for every depth at a fixed block scale. -/
structure Bounds (r C L M u ρ ε : ℝ) : Prop where
  regular : 0 ≤ C
  linear : 0 ≤ L
  initial : 0 ≤ M
  source : 0 ≤ u
  shrink : u ≤ 1
  decay : 0 ≤ ρ
  bounded : ρ ≤ 1
  amplitude : 0 ≤ ε
  radius : (2*C+1)*ε ≤ r
  small : C*((2*C+1)*ε) ≤ 1
  start : M*ε ≤ 1
  propagate : ((L+1)*M + cost C)*u^2 ≤ M*ρ

def size (ε u : ℝ) (m j : ℕ) := ε * u^(m-j)

variable {r C L M u ρ ε : ℝ} {m j : ℕ}

/-- Choose a single error constant and then a single source interval,
without restrictions on the depth. -/
theorem available (hr : 0 < r) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hg : (L+1)*u^2 < ρ) {M₀ : ℝ} (hm : 0 ≤ M₀) :
    ∃ M ≥ M₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Bounds r C L M u ρ ε := by
  let M := max M₀ (cost C*u^2 / (ρ - (L+1)*u^2))
  have h0 : M₀ ≤ M := le_max_left _ _
  have h1 : cost C*u^2 ≤ M * (ρ - (L+1)*u^2) :=
    (div_le_iff₀ (sub_pos.mpr hg)).mp (le_max_right _ _)
  have ht (a : ℝ) : Tendsto (fun ε => a * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ))
      (s := Set.Ioi 0) tendsto_id).const_mul a
  refine ⟨M, h0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (ht (2*C+1)).eventually_le_const hr,
    (ht (C*(2*C+1))).eventually_le_const zero_lt_one, (ht M).eventually_le_const zero_lt_one]
    with ε he ha hb hd
  exact ⟨hc, hl, hm.trans h0, hu, hu', hρ, hρ', (Set.mem_Ioi.mp he).le, ha,
    by rwa [← mul_assoc], hd, by linarith only [h1]⟩

namespace Bounds

variable (h : Bounds r C L M u ρ ε)
include h

theorem small_at (m j : ℕ) :
    (2*C+1)*size ε u m j ≤ r ∧ C*((2*C+1)*size ε u m j) ≤ 1 ∧
    M * size ε u m j ^ 2 * ρ^j ≤ size ε u m j := by
  have hq : 0 ≤ size ε u m j := mul_nonneg h.amplitude (pow_nonneg h.source _)
  have hqe : size ε u m j ≤ ε :=
    mul_le_of_le_one_right h.amplitude (pow_le_one₀ h.source h.shrink)
  have hc := h.regular
  have hb := mul_le_mul_of_nonneg_left hqe (show 0 ≤ 2*C+1 by positivity)
  refine ⟨hb.trans h.radius, (mul_le_mul_of_nonneg_left hb hc).trans h.small, ?_⟩
  rw [sq, ← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg h.initial hq) hq)
    (pow_le_one₀ h.decay h.bounded)).trans
    (mul_le_of_le_one_left hq ((mul_le_mul_of_nonneg_left hqe h.initial).trans h.start))

theorem iterate {e : ℕ → ℝ} (he : e 0 ≤ M * size ε u m 0 ^ 2)
    (hs : ∀ i < m, e i ≤ size ε u m i →
      e (i+1) ≤ (L+1)*e i + cost C * size ε u m i ^ 2 * ρ^i)
    (hj : j ≤ m) : e j ≤ M * size ε u m j ^ 2 * ρ^j := by
  induction j with
  | zero => simpa using he
  | succ j ih =>
    have hi := ih (Nat.le_of_succ_le hj)
    have hn : size ε u m j = u * size ε u m (j+1) := by
      unfold size
      rw [show m - j = (m - (j+1)) + 1 by omega, pow_succ]
      ring
    have hz := hs j hj (hi.trans (h.small_at _ _).2.2)
    refine hz.trans ((add_le_add (mul_le_mul_of_nonneg_left hi
      (add_nonneg h.linear zero_le_one)) le_rfl).trans ?_)
    rw [hn, pow_succ ρ]
    have hp := mul_le_mul_of_nonneg_right h.propagate
      (mul_nonneg (sq_nonneg (size ε u m (j+1))) (pow_nonneg h.decay j))
    linarith only [hp]

end Bounds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
