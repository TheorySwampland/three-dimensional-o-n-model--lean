module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Reflection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Result
import Mathlib.Tactic

/-! The single magnetic window and its two second-order limits. We use complex
magnetic units, with variance `pair f f` per plane and response `newton f 0` at the root. -/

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

def root (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (σ : SpinConfiguration N) : ℂ := coord i j (σ 0) / √(axial i j ν R)

def label (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (σ : SpinConfiguration N) : ℂ := coord i j (σ 0) ^ 2 / double i j ν R

def wave (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R L : ℕ)
    (f : Space → ℝ) (σ : SpinConfiguration N) : ℂ :=
  Duration.window i j (sample R L f) σ / √(axial i j ν R)

theorem continuous_root : Continuous (root i j ν R) :=
  (Growth.continuous_site i j 0).div_const _

theorem continuous_label : Continuous (label i j ν R) :=
  ((Growth.continuous_site i j 0).pow 2).div_const _

theorem continuous_wave : Continuous (wave i j ν R L f) :=
  (Ratio.continuous_window i j _).div_const _

theorem wave_depends (hB : (sample R L f).support ⊆ B) : DependsOn (wave i j ν R L f) (B : Set Site) := by
  intro σ τ he
  unfold wave
  refine congrArg (· / _) (Finset.sum_congr rfl fun x hx => ?_)
  simp only [he _ (hB hx)]

theorem pairing_wave (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R L : ℕ) (f : Space → ℝ) :
    pairing ν (root i j ν R) (wave i j ν R L f) =
      Chain.potential i j ν (sample R L f) 0 / axial i j ν R := by
  have h1 : pairing ν (fun σ => coord i j (σ 0)) (Duration.window i j (sample R L f)) =
      Duration.two i j ν (Duration.unit 0) (sample R L f) := by
    rw [Duration.two, Duration.windowed_re]
    simp only [pairing, Duration.spread, Multiset.map_singleton, Multiset.prod_singleton,
      Duration.window_unit]
  have h2 : Duration.two i j ν (Duration.unit 0) (sample R L f) =
      Chain.potential i j ν (sample R L f) 0 := by
    rw [Ratio.two_sum h.stationary, Duration.unit, Finsupp.support_single 0 one_ne_zero, Finset.sum_singleton]
    simp only [Finsupp.single_eq_same, one_mul, sub_zero, Chain.potential, Finsupp.sum, zero_sub,
      Growth.charge_neg h.stationary]
  rw [← h2, ← h1, pairing, pairing, ← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [root, wave, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Growth.axial_pos h hij R).le, Complex.div_ofReal_re]

theorem square_wave (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R L : ℕ) (f : Space → ℝ) :
    square ν (wave i j ν R L f) =
      square ν (Duration.window i j (sample R L f)) / axial i j ν R := by
  simp only [square, wave, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (Growth.axial_pos h hij R).le, integral_div]

theorem newton_rev (f : Space → ℝ) (y : Space) :
    (∫ x, f x * ‖x - y‖⁻¹) = newton f y := by
  exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [norm_sub_rev])

theorem compact_of_inside (hs : tsupport f ⊆ Metric.ball 0 L) : HasCompactSupport f :=
  .of_support_subset_isCompact (isCompact_closedBall _ _) <|
    (subset_tsupport f).trans (hs.trans Metric.ball_subset_closedBall)

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
  (hq : Combine.Quadratic ν)
include hN h hij hq

theorem potential_limit (hf : Continuous f) (hL : 1 ≤ L) (hs : tsupport f ⊆ Metric.ball 0 L) :
    Tendsto (fun R => pairing ν (root i j ν R) (wave i j ν R L f)) atTop (𝓝 (newton f 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Far.Capacity.potential_limit hN h hij hq hf hL (Far.Capacity.zero_of_ball hs)
    (isCompact_singleton (x := (0 : Space))) (half_pos hε)] with R hR
  have h0 : point R 0 = 0 := by ext; simp [Tensor.point_apply]
  have h1 := hR 0 (mem_singleton_iff.mpr h0)
  rw [h0, newton_rev] at h1
  have hg := Growth.axial_pos h hij R
  rw [Real.dist_eq, pairing_wave h hij, div_sub' hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg]
  exact h1.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hg)

theorem wave_limit (hf : Continuous f) (hL : 1 ≤ L) (hs : tsupport f ⊆ Metric.ball 0 L) :
    Tendsto (fun R => square ν (wave i j ν R L f)) atTop (𝓝 (pair f f)) := by
  have hc := compact_of_inside hs
  have hg : Continuous fun x => f x * newton f x := hf.mul (continuous_newton hf hc)
  have hgc : HasCompactSupport fun x => f x * newton f x := hc.mul_right
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Far.Capacity.square_limit hN h hij hq hf hL hs (show 0 < ε / 3 by positivity),
    Tensor.family_sum (F := fun _ x => f x * newton f x) (M := M) (L := L) (hg.comp continuous_snd)
      (fun _ x => hM x) (fun _ x hx => by rw [Far.Capacity.zero_of_ball hs x hx, zero_mul])
        (isCompact_singleton (x := (0:Space))) (I := fun _ => pair f f) continuous_const
        (fun _ _ => rfl) (show 0 < ε / 3 by positivity), eventually_ge_atTop 1] with R h1 h2 hR
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hgR := Growth.axial_pos h hij R
  simp only [newton_rev] at h1
  let u := ∑ y ∈ box (L * R), f (point R y) * newton f (point R y)
  have h3 : |u / (R : ℝ) ^ 3 - pair f f| ≤ ε / 3 := by
    rw [div_sub' (by positivity : (R : ℝ) ^ 3 ≠ 0), abs_div, abs_of_pos (by positivity : (0:ℝ) < (R:ℝ)^3),
      div_le_iff₀ (by positivity)]
    exact h2 0 rfl
  have h4 : |square ν (wave i j ν R L f) - u / (R : ℝ) ^ 3| ≤ ε / 3 := by
    rw [square_wave h hij, div_sub' hgR.ne', abs_div, abs_of_pos hgR, div_le_iff₀ hgR]
    exact h1
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add h4 h3).trans_lt (by linarith))

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
