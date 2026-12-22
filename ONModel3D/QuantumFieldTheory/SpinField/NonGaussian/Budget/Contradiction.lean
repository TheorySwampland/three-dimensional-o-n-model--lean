module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Net
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two opposing total mass bounds in growth/README.md. Only the
outer bound on x is needed for the arithmetic. The outer record enters
when applying the first-crossing and retention estimates, and may have
slope 5/6 as in growth/outer.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

open Filter
open scoped Topology

variable {x : ℕ → ℝ} {C c D : ℝ}

/-- Fix the short length before choosing either of the long parameters. -/
theorem eventually_short_fee (hc : 0 < c) (D : ℝ) :
    ∀ᶠ k₀ : ℕ in atTop, D / (k₀ : ℝ)^2 < c/2 := by
  have hhalf : 0 < c/2 := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_linear_gt hhalf D] with k₀ hk₀ hd
  have h₁ : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  apply (div_lt_iff₀ (by positivity : 0 < (k₀ : ℝ)^2)).mpr
  exact hd.trans_le (mul_le_mul_of_nonneg_left (by nlinarith only [h₁]) hhalf.le)

/-- A single list obstructs every common mass sequence. The constants D,
d and E can be arbitrary real numbers fixed at the indicated stages. -/
theorem trimmed_obstruction (hg : Growth x C) (hc : 0 < c) (hc₁ : c ≤ 1) (D : ℝ) :
    ∀ᶠ k₀ : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (J : ℕ) (d : ℝ), ∀ᶠ k : ℕ in atTop,
        ∀ (I V T : ℕ) (E : ℝ), ∀ᶠ N : ℕ in atTop, x N ≤ 7/4 * N →
          ∃ L, Admissible x η k₀ k J N L ∧ ∀ M, TrimmedMassBounds x c τ I V T L M →
            x N - N + d * longCount L + D / (k₀ : ℝ)^2 * shortCount L + E <
              -Real.logb 2 (M L.length / M 0) := by
  have hhalf : 0 < c/2 := by positivity
  have hhalf₁ : c/2 ≤ 1 := by linarith only [hc₁]
  filter_upwards [eventually_gt_atTop 0, eventually_short_fee hc D] with k₀ hk₀ hfee
  filter_upwards [eventually_net hg hhalf hhalf₁ hk₀] with η hη
  filter_upwards [hη, self_mem_nhdsWithin] with τ hτ hpos
  have hτ₀ : 0 < τ := hpos
  intro J d
  filter_upwards [hτ J d] with k hk
  intro I V T E
  let F := ((I : ℝ) + V + T) * ((k : ℝ) + C / 2 + c)
  filter_upwards [hk.2 (E + F)] with N hN
  intro hx
  obtain ⟨L, hL, hlow⟩ := hN hx
  have ha := hL.toAdmissible
  refine ⟨L, ha, fun M hM => ?_⟩
  have hu := hM.total hg ha hk₀ hk.1 hc.le hτ₀.le
  have he := ha.cost_add_short (c/2) (c/2) τ
  rw [add_halves] at he
  have hf := mul_le_mul_of_nonneg_right hfee.le (Nat.cast_nonneg (α := ℝ) (shortCount L))
  have hr := shortRate_pos hhalf hg.nonneg hk₀
  have hb : 0 ≤ shortRate (c/2) C k₀ / 256 * N := by positivity
  unfold F at hlow
  linarith only [hu, he, hf, hb, hlow]

/-- Specialization when a minimum scale already accounts for all
discarded final intervals. -/
theorem obstruction (hg : Growth x C) (hc : 0 < c) (hc₁ : c ≤ 1) (D : ℝ) :
    ∀ᶠ k₀ : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (J : ℕ) (d : ℝ), ∀ᶠ k : ℕ in atTop,
        ∀ (I V : ℕ) (E : ℝ), ∀ᶠ N : ℕ in atTop, x N ≤ 7/4 * N →
          ∃ L, Admissible x η k₀ k J N L ∧ ∀ M, MassBounds x c τ I V L M →
            x N - N + d * longCount L + D / (k₀ : ℝ)^2 * shortCount L + E <
              -Real.logb 2 (M L.length / M 0) := by
  filter_upwards [trimmed_obstruction hg hc hc₁ D] with k₀ hk₀
  filter_upwards [hk₀] with η hη
  filter_upwards [hη] with τ hτ
  intro J d
  filter_upwards [hτ J d] with k hk
  intro I V E
  filter_upwards [hk I V 0 E] with N hN
  intro hx
  obtain ⟨L, hL, h⟩ := hN hx
  exact ⟨L, hL, fun M hM => h M (hM.trim 0)⟩

/-- The 5/3 upper estimate along records, with an arbitrary additive
constant depending on the accuracy, suffices for the fixed 7/4 bound. -/
theorem frequently_outer {p : ℝ} (hr : ∃ᶠ N in atTop, IsRecord x p N)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ N : ℕ in atTop,
      IsRecord x p N → x N ≤ (5/3 + ε) * N + B) :
    ∃ᶠ N : ℕ in atTop, IsRecord x p N ∧ x N ≤ 7/4 * N := by
  obtain ⟨B, hB⟩ := hu (1/24) (by norm_num)
  have hb := eventually_linear_gt (by norm_num : (0 : ℝ) < 1/24) B
  exact (hr.and_eventually (hB.and hb)).mono fun _ h =>
    ⟨h.1, by linarith only [h.2.1 h.1, h.2.2]⟩

/-- Contradiction at arbitrarily late 5/6 records. All the exponents in
the list are chosen before M. Both sides must hold for this very same M.
The number of omitted first and last segments, the minimum starting
exponent and the additive endpoint cost are fixed before N. -/
theorem contradiction (hg : Growth x C)
    (houter : ∃ᶠ N : ℕ in atTop, IsRecord x (5/6) N ∧ x N ≤ 7/4 * N)
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hm : ∀ᶠ k₀ : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∃ (J : ℕ) (d : ℝ), ∀ᶠ k : ℕ in atTop,
        ∃ (I V T : ℕ) (E : ℝ), ∀ᶠ N : ℕ in atTop, IsRecord x (5/6) N →
          ∀ L, Admissible x η k₀ k J N L →
            ∃ M, TrimmedMassBounds x c τ I V T L M ∧
              -Real.logb 2 (M L.length / M 0) ≤
                x N - N + d * longCount L + D / (k₀ : ℝ)^2 * shortCount L + E) : False := by
  obtain ⟨k₀, h₀, g₀⟩ := (hm.and (trimmed_obstruction hg hc hc₁ D)).exists
  obtain ⟨η, hη, gη⟩ := (h₀.and g₀).exists
  obtain ⟨τ, ⟨J, d, hτ⟩, gτ⟩ := (hη.and gη).exists
  obtain ⟨k, ⟨I, V, T, E, hk⟩, gk⟩ := (hτ.and (gτ J d)).exists
  obtain ⟨N, ⟨hr, hx⟩, hN, gN⟩ := (houter.and_eventually (hk.and (gk I V T E))).exists
  obtain ⟨L, hL, hlow⟩ := gN hx
  obtain ⟨M, hM, hu⟩ := hN hr L hL
  exact (hlow M hM).not_ge hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
