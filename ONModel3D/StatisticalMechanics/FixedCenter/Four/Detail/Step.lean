module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.High
import Mathlib.Tactic

/-! One step of the two-signal prediction estimate: apply the binary test
and add the variance of the block mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Record
open Domination (block)

variable {N : ℕ+} {k : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
  {S : Set (Spin N → ℝ)} {C r δ p b m n l : ℝ} {A : Type} [TopologicalSpace A] [CompactSpace A]
  [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {ρ : Measure A}
  [IsProbabilityMeasure ρ] {s : A → ℝ} {F G : Spin N → ℝ} {R : ℕ} {ι : Type} [Fintype ι]
  [DecidableEq ι] {f : ι → A → (DyadicTorus k → Spin N) → ℝ}

local notation "T" => DyadicTorus k
local notation "Ω" => (DyadicTorus k → Spin N)
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

/-- Amplitude of the binary signal for a block of side 2^i. -/
def strength (i : ℕ) := (8 * (2:ℝ)^i)⁻¹

def price (C : ℝ) := 256 * (C+4) * bottom⁻¹ * toll

theorem price_nonneg (hC : 0 < C) : 0 ≤ price C := by
  have h := zero_le_one.trans one_le_toll
  have h0 : 0 < bottom := Real.exp_pos _
  unfold price
  positivity

omit [IsProbabilityMeasure ν] in
theorem strength_bound (hν : Regular ν S C r) (hG : G ∈ S) (i : ℕ) (t : Spin N) :
    |strength i * G t| ≤ 1/2 := by
  have h : strength i ≤ 8⁻¹ := inv_anti₀ (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one_le_two))
  have hp : 0 ≤ strength i := by unfold strength; positivity
  rw [abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul h (hν.bound _ hG t) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- At the current scale, add one probe of G and bound the old readings
using the two gains in the enlarged experiment. -/
theorem Pair.step (h : Pair ν ρ S F f δ p b)
    (hν : Regular ν (insert F S) C r) (hC : 0 < C) (hs : Fair ρ s)
    (hG : G ∈ insert F S) (i : ℕ) {L : ℝ}
    (hL : ∀ x : T, (∫ ω, (Group.smooth G i x ω - ∫ η, G (η x) ∂ν)^2 ∂ν) ≤ L)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hU : ∀ H ∈ S, gain ν ρ (Sum.elim f (probe s (strength i) G)) H ≤ V * m)
    (hF : gain ν ρ (Sum.elim f (probe s (strength i) G)) F ≤ V * n) :
    gain ν ρ f G ≤ V * (2 * price C * ((2:ℝ)^i)^2 * (p * (m+δ) + b * (n+δ)) + 2 * L) := by
  have hg := hν.continuous G hG
  have hk : Kernel ρ (Sum.elim f (probe s (strength i) G)) :=
    h.kernel.sum (kernel_probe hs hg (strength_bound hν hG i))
  have hc0 : 0 < bottom := Real.exp_pos _
  have he := h.bound _ _ m n hm hn hk hU hF
  have hi := high_expense hν hC hs h.kernel h.floor hG (by positivity : 0 < 2 ^ i)
    (show strength i = (8 * ((2 ^ i : ℕ) : ℝ))⁻¹ by simp [strength])
  have hu := hi.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hv (x : T) : gap ν ρ f Finset.univ (fun ω => G (ω x)) (∫ ω, G (ω x) ∂ν) ≤
      2 * gap ν ρ f Finset.univ (local_difference G (2 ^ i) x) 0 + 2 * L := by
    have hd := continuous_difference hg (2 ^ i) x
    have hb := continuous_block hg (2 ^ i) x
    have hs' := h.kernel.gap_add_le (μ := ν) (J := Finset.univ) hd hb 0 (∫ ω, G (ω x) ∂ν)
    have ht := (h.kernel.gap_le (μ := ν) (J := Finset.univ) hb (∫ ω, G (ω x) ∂ν)).trans (hL x)
    simp only [local_difference, sub_add_cancel, zero_add] at hs' ⊢
    exact hs'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht zero_le_two))
  refine (Finset.sum_le_sum fun x _ => hv x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu zero_le_two) le_rfl).trans_eq ?_
  unfold price
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
