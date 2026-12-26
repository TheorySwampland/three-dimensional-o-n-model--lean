module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Harmonic
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Result
import Mathlib.Tactic

/-! The magnetic and second-harmonic reading estimates on the full interval of
large magnetizations. Both are valid after any adaptive thinning of the coins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

open Filter
open Upper (probability slack)
open scoped Topology
variable {u α L : ℝ}

open Variance (chance chance_mono chance_add chance_const_mul tame_test tame_const)
open Upper (tail atypical)
variable {B r M q : ℝ}

/-- Expectations are unnormalized sums over all the pendants. -/
theorem adaptive_reading (hab : a ≠ b) (hβ : 0 < β) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ α ∈ Set.Icc (1:ℝ) 1.6, u^α ≤ level β a b k s h →
      ∀ {Q : (DyadicTorus k → Bool) → History (DyadicTorus k) N}, Reads a b Q →
      let H := dyadicAction β a b k s h
      let M := level β a b k s h
      let p := probability u α
      let L := slack u
      let x := magnetic hab H Q
      let A := fun ω σ i => look hab H (harmonic a b i) (Q ω σ) σ
      (∀ ω, Tame (fun σ => tail M (x ω σ))) ∧
      (∀ ω, Tame (fun σ => ∑ i, A ω σ i)) ∧
      chance p H (fun ω σ => tail M (x ω σ)) ≤ L^30*p/M^2 * Fintype.card (DyadicTorus k) ∧
      chance p H (fun ω σ => ∑ i, A ω σ i) ≤ 2*u^4 * Fintype.card (DyadicTorus k) := by
  obtain ⟨C,hC,ht⟩ := Record.tailBound hβ hab 0.49999 (by norm_num) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1/8)),
    eventually_large (readingPrice N C), eventually_threshold N, eventually_log]
    with u hu hu' hc hs₀ hl
  change 0 < u at hu
  filter_upwards [ht (u^375) (u^(12:ℝ)) (pow_pos hu _) (Real.rpow_pos_of_pos hu _)]
    with k hk s h w α ha hm Q hQ H M p L x A
  have hH : Continuous H := continuous_dyadicAction β a b k s h
  obtain ⟨ha₀,ha₁⟩ := harmonic_sum hab w hQ p
  refine ⟨tame_tail hab hH hQ M, ha₀, ?_, ha₁⟩
  obtain ⟨hp,hp',hp₀,hp₁⟩ := probability_bounds hu hu' ha
  have hp₂ : p ≤ 1 := hp'.trans (by norm_num)
  have hL : 1 ≤ L := slack_ge hu w.small
  have hM : M ≤ 1 := w.high.trans (by linarith only [hu'])
  have hl' : Real.log (2/p)^2 ≤ L := hl hp₀ hp₂
  have h16 := (Real.rpow_le_rpow_of_exponent_ge hu w.small
    (by norm_num : (12:ℝ) ≤ 16)).trans hp₀
  have h₀ := hk h ⟨w.field,w.upper⟩ s ⟨w.plane,w.sle⟩ p hp hp' ((w.hle hu').trans h16)
    (w.width_le.trans h16)
  obtain ⟨hr,hd⟩ := hs₀ α ha M hm
  have hs : 4*Real.exp 4*(h+s) ≤ M/4 := by
    linarith only [hd, mul_le_mul_of_nonneg_left (add_le_add (w.hle hu') w.width_le)
      (Real.exp_pos 4).le]
  have hB : 0 ≤ (C+1)*L^2*p := by
    have : 0 < p := hp
    positivity
  refine (tail_chance hab w hQ hM hs hp hp₂ hB ?_).trans
    (mul_le_mul_of_nonneg_right (reading_price hC hL hc hp w.mpos hM) (Nat.cast_nonneg _))
  intro i t ht'
  have ht₂ : u^2 ≤ t := hr.trans ht'.1
  have ht₀ : u^375 ≤ t := (pow_le_pow_of_le_one hu.le w.small (by norm_num : 2 ≤ 375)).trans ht₂
  exact (h₀ t ⟨ht₀,ht'.2⟩ (threshold_four hu w.small hp₁ hl' ht₂) Q hQ i).trans
    (fourth_power hu w.small hp₀ hl' hC ht₂ ht'.2)

theorem reading (hab : a ≠ b) (hβ : 0 < β) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ α ∈ Set.Icc (1:ℝ) 1.6, u^α ≤ level β a b k s h → level β a b k s h ≤ 2*u^α →
      let H := dyadicAction β a b k s h
      let M := level β a b k s h
      let p := probability u α
      let L := slack u
      let x := fun ω σ i => look hab H (fun τ => (τ (.inr i)).val a) (chosen ω) σ
      let A := fun ω σ i => look hab H
        (fun τ => (τ (.inr i)).val a^2 - (τ (.inr i)).val b^2) (chosen ω) σ
      (∀ ω, Tame (fun σ => tail M (x ω σ))) ∧
      (∀ ω, Tame (fun σ => ∑ i, A ω σ i)) ∧
      chance p H (fun ω σ => tail M (x ω σ)) ≤ L^30*p/M^2 * Fintype.card (DyadicTorus k) ∧
      chance p H (fun ω σ => ∑ i, A ω σ i) ≤ 2*u^4 * Fintype.card (DyadicTorus k) := by
  filter_upwards [adaptive_reading hab hβ] with u hu
  filter_upwards [hu] with k hk s h w α ha hm _
  exact hk s h w α ha hm (reads_chosen a b)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
