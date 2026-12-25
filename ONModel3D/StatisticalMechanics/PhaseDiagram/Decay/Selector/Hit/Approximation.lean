module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Window
import Mathlib.Tactic

/-! Approximation of the prediction by a single sampled window in the observed
box, steep/capacity.md (1). The error is paid from the difference between the
upper energy and the gain of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

theorem square_sub (ν : ProbabilityMeasure (SpinConfiguration N)) (hX : Continuous X)
    (hY : Continuous Y) :
    square ν (X - Y) = square ν X - 2 * pairing ν X Y + square ν Y := by
  have h1 : Continuous fun σ => 2 * (X σ * conj (Y σ)).re :=
    continuous_const.mul (Complex.continuous_re.comp (hX.mul (Complex.continuous_conj.comp hY)))
  simp only [square, pairing, ← integral_const_mul]
  have hx : Continuous fun σ => ‖X σ‖ ^ 2 := hX.norm.pow 2
  have hy : Continuous fun σ => ‖Y σ‖ ^ 2 := hY.norm.pow 2
  rw [← integral_sub (compact_integrable hx) (compact_integrable h1),
    ← integral_add (compact_integrable (hx.fun_sub h1)) (compact_integrable hy)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem exists_box_level (hc : HasCompactSupport f) :
    ∃ L : ℕ, 1 ≤ L ∧ tsupport f ⊆ Metric.ball 0 L := by
  obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
  obtain ⟨L, hL⟩ := exists_nat_gt |M|
  exact ⟨L, by exact_mod_cast (lt_of_le_of_lt (abs_nonneg _) hL), fun x hx =>
    mem_ball_zero_iff.mpr ((hM x hx).trans_lt ((le_abs_self _).trans_lt hL))⟩

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
  (hq : Combine.Quadratic ν)
include hN h hij hq

theorem pairing_bound (ht : Trial l u ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ (B : Finset Site), (∀ s ∈ B, point R s ∈ rect l u) →
      ∀ X, Continuous X → DependsOn X (B : Set Site) →
        pairing ν (root i j ν R) X ^ 2 ≤ square ν X * (cost ψ + ε) := by
  obtain ⟨O, hO, hB, hy, he⟩ := ht.region
  filter_upwards [Far.Capacity.against_site hN h hij hq hO hB ht.smooth ht.compact hy he hε]
    with R hR B hS X hX hD
  have h1 := hR B X hX (fun σ τ hσ => hD fun _ hs => hσ hs) hS
  rw [Chain.corner_zero] at h1
  have h2 : Ratio.against i j ν X (Duration.unit 0) =
      pairing ν (fun σ => coord i j (σ 0)) X := by
    rw [pairing_comm]
    simp only [Ratio.against, pairing, Duration.window_unit]
  rw [h2] at h1
  have hp := Growth.axial_pos h hij R
  have hc : 0 ≤ cost ψ + ε := add_nonneg (cost_nonneg _) hε.le
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  unfold cost at hc ⊢
  rw [sq_abs, mul_pow, Real.sq_sqrt (square_nonneg X), Real.sq_sqrt (mul_nonneg hp.le hc)] at h3
  unfold root
  rw [pairing_div, div_pow, Real.sq_sqrt hp.le, div_le_iff₀ hp]
  exact h3.trans_eq (by ring)

theorem prediction_bound (ht : Trial l u ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ (B : Finset Site), (∀ s ∈ B, point R s ∈ rect l u) →
      ∀ X, Reads ν B (root i j ν R) X → square ν X ≤ cost ψ + ε := by
  filter_upwards [pairing_bound hN h hij hq ht hε] with R hR B hB X hX
  have h1 := hR B hB X hX.continuous hX.depends
  rw [hX.self] at h1
  exact le_of_not_gt fun h2 => by nlinarith [cost_nonneg ψ]

/-- The continuum inequality with the same normalization as the lattice. -/
theorem dual_bound (ht : Trial l u ψ) (hf : Continuous f) (hs : tsupport f ⊆ rect l u) :
    newton f 0 ^ 2 ≤ pair f f * cost ψ := by
  have hfc : HasCompactSupport f := .of_support_subset_isCompact (compact_rect l u)
    ((subset_tsupport f).trans hs)
  obtain ⟨L, hL, hfs⟩ := exists_box_level hfc
  have h1 := potential_limit hN h hij hq hf hL hfs
  have h2 := wave_limit hN h hij hq hf hL hfs
  have hk (ε : ℝ) (hε : 0 < ε) : newton f 0 ^ 2 ≤ pair f f * (cost ψ + ε) := by
    refine le_of_tendsto_of_tendsto (h1.pow 2) (h2.mul_const _) ?_
    filter_upwards [pairing_bound hN h hij hq ht hε] with R hR
    exact hR (sample R L f).support (fun _ hx => hs (Chain.sample_support hx).2)
      _ continuous_wave (wave_depends (Finset.Subset.refl _))
  have h3 : Continuous fun ε : ℝ => pair f f * (cost ψ + ε) := by fun_prop
  have h4 := ge_of_tendsto (h3.continuousWithinAt (s := Ioi 0) (x := 0))
    (show ∀ᶠ ε in 𝓝[>] 0, newton f 0 ^ 2 ≤ pair f f * (cost ψ + ε)
      from eventually_mem_nhdsWithin.mono hk)
  simpa using h4

theorem approximation (ht : Trial l u ψ) (hf : Continuous f) (hL : 1 ≤ L)
    (hs : tsupport f ⊆ Metric.ball 0 L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ (B : Finset Site), (∀ s ∈ B, point R s ∈ rect l u) →
      (sample R L f).support ⊆ B → ∀ X, Reads ν B (root i j ν R) X →
        square ν (X - wave i j ν R L f) ≤ cost ψ - (2 * newton f 0 - pair f f) + ε := by
  have h1 := potential_limit hN h hij hq hf hL hs
  have h2 := wave_limit hN h hij hq hf hL hs
  filter_upwards [prediction_bound hN h hij hq ht (show 0 < ε / 4 by positivity),
    h1.eventually_const_lt (sub_lt_self _ (show 0 < ε / 4 by positivity)),
    h2.eventually_lt_const (lt_add_of_pos_right _ (show 0 < ε / 4 by positivity))]
    with R hR hm hv B hB hS X hX
  rw [square_sub ν hX.continuous continuous_wave, hX.eq _ continuous_wave (wave_depends hS)]
  linarith [hR B hB X hX]

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
