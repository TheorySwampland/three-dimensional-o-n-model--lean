module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Gate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Covariance propagation through successive cuts. The first and last
cuts charge absolute first moments. Each intervening cut contracts a
second moment at a rate which can be made arbitrarily small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open Filter
open MeasureTheory hiding average
open StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open Twist (average)
open scoped Topology

variable {Ω : Finset Site} {W A B N R F G : Reading ↥Ω}
    {S T Q U : Finset ↥Ω} {k : ℝ} {n : ℕ}

def factor (k : ℝ) := k^2 * stepCost k

def terminalCost (k : ℝ) := (k*k+(k*k)^2)^2

def totalCost (k : ℝ) := k^2 * entryCost k * terminalCost k

theorem factor_nonneg (hk : 1 < k) : 0 ≤ factor k :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (one_lt_mul_of_lt_of_le hk hk.le).le)
    (by positivity))

theorem choose_factor {ε : ℝ} (hε : 0 < ε) : ∃ k : ℝ, 1 < k ∧ factor k ≤ ε := by
  have hc : Continuous factor := by unfold factor stepCost; fun_prop
  have h₀ : factor 1 < ε := by simpa [factor,stepCost] using hε
  have he : ∀ᶠ k in 𝓝[>] (1:ℝ), factor k ≤ ε :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds h₀)
  exact ((show ∀ᶠ k in 𝓝[>] (1:ℝ), 1 < k from self_mem_nhdsWithin).and he).exists

/-- The law of the last outer part and the support of its reading are
fixed throughout a chain. -/
inductive Chain (k : ℝ) (R : Reading ↥Ω) (Q : Finset ↥Ω) :
    ℕ → Reading ↥Ω → Reading ↥Ω → Finset ↥Ω → Prop where
  | last {W A : Reading ↥Ω} {S T : Finset ↥Ω} (h : Joint W A R S T (k*k)) (hq : Q ⊆ T) : Chain k R Q 0 W A S
  | next {W A B N : Reading ↥Ω} {S T U : Finset ↥Ω} {n : ℕ}
      (h : Gate W A B N S T U k) (hq : Q ⊆ T) (tail : Chain k R Q n N B U) :
      Chain k R Q (n+1) W A S

private theorem carry {x y z d f g : ℝ} (hk : 1 < k) (hx : x^2 ≤ k^2 * y^2)
    (hy : y^2 ≤ terminalCost k * factor k ^ n * z * g^2) (hz : z ≤ d * f) :
    x^2 ≤ k^2 * d * terminalCost k * factor k ^ n * f * g^2 := by
  have h := pow_nonneg (factor_nonneg hk) n
  have hc : 0 ≤ terminalCost k := sq_nonneg _
  refine hx.trans ((mul_le_mul_of_nonneg_left (hy.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (mul_nonneg hc h))
      (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_)
  ring

theorem Chain.middle (h : Chain k R Q n W A S) (hk : 1 < k)
    (hF : Continuous F) (hf : Supported S F) (hG : Continuous G) (hg : Supported Q G) :
    covariance W F G ^ 2 ≤ terminalCost k * factor k ^ n * average A (F*F) * moment R G ^ 2 := by
  induction h generalizing F with
  | last h hq =>
    have hp := pow_le_pow_left₀ (abs_nonneg _) (h.terminal hF hf hG (hg.mono hq)) 2
    rw [sq_abs,mul_pow,mul_pow] at hp
    rw [pow_zero,mul_one,terminalCost]
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (moment_sq h.left hF) (sq_nonneg _)) (sq_nonneg _))
  | next h hq _ ih =>
    obtain ⟨L,hL,hl,hc,_,hx⟩ := h.carry F hF hf
    refine (carry hk (hx G hG (hg.mono hq)) (ih hL hl) hc).trans_eq ?_
    rw [pow_succ (factor k),show k^2 * stepCost k = factor k from rfl]
    ring

theorem Chain.bound (h : Chain k R Q (n+1) W A S) (hk : 1 < k)
    (hF : Continuous F) (hf : Supported S F) (hG : Continuous G) (hg : Supported Q G) :
    covariance W F G ^ 2 ≤ totalCost k * factor k ^ n * moment A F ^ 2 * moment R G ^ 2 := by
  cases h with
  | next h hq tail =>
    obtain ⟨L,hL,hl,_,hc,hx⟩ := h.carry F hF hf
    exact carry hk (hx G hG (hg.mono hq)) (tail.middle hk hL hl hG hg) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
