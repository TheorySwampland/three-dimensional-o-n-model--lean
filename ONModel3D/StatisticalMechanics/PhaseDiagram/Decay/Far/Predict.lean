module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Part
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Project
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Upper

/-! The strong prediction, arrival/flux.md (1): the prediction of a far Laplace window from
all spins of a box is close, in mean square and in the units of the box, to the prediction
of the window at a fixed multiple of its radius. The errors are the costs of the scales
between the two windows, so they tend to zero uniformly in the far scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (window)
open Ratio (IsCost against wave rest continuous_window window_sub)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The spins in a box. -/
def look (r : ℕ) (σ : SpinConfiguration N) : {x // x ∈ box r} → Spin N := fun x => σ x.1

theorem continuous_look (r : ℕ) : Continuous (look (N := N) r) :=
  continuous_pi fun x => continuous_apply x.1

/-- Costs of the scales which control the change of every reading of a box. -/
theorem exists_reading (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ (μ : ℕ → ℝ) (K : ℝ), (∀ l, 0 ≤ μ l) ∧ Summable μ ∧ 0 ≤ K ∧
      ∀ (U : SpinConfiguration N → ℂ) (m : ℕ), Continuous U →
        (∀ σ τ, Set.EqOn σ τ (box (2 ^ m) : Set Site) → U σ = U τ) → ∀ l b, m + 4 ≤ l → l ≤ b →
          |against i j ν U (wave b) - against i j ν U (wave l)| ≤
            √(K * 2 ^ m * ∑ n ∈ Ico l b, μ n) * √(square ν U) := by
  obtain ⟨μ, e, hc, C, hC, ht⟩ := exists_cost h hij
  refine ⟨μ, 216 * C, fun l => (hc.error l).trans (hc.left l), hc.summable, by positivity,
    fun U m hU hl l b hml hlb => ?_⟩
  have h0 : 0 ≤ ∑ n ∈ Ico l b, μ n := sum_nonneg fun l _ => (hc.error l).trans (hc.left l)
  have h1 := Ratio.transport_interval hc (C := C) ht (part_local hij hU hl) hml hlb
  rw [against_part h hij hU, against_part h hij hU] at h1
  refine h1.trans ?_
  have h2 := (sixfold_le_square h (continuous_part hij hU) (2 ^ (m + 2))).trans
    (mul_le_mul_of_nonneg_left (square_part h hij hU) (by positivity))
  rw [show (3:ℝ) = √9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul' _ (square_nonneg U)]
  refine Real.sqrt_le_sqrt ?_
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) h0
  have h4 : ((2 ^ (m + 2) : ℕ) : ℝ) = 4 * 2 ^ m := by push_cast; ring
  rw [h4] at h3
  linarith

/-- The strong prediction from the spins of a box. -/
theorem exists_prediction (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ (μ : ℕ → ℝ) (K : ℝ), (∀ l, 0 ≤ μ l) ∧ Summable μ ∧ 0 ≤ K ∧ ∀ m l b : ℕ, m + 4 ≤ l → l ≤ b →
      ∫ σ, ‖(ν.toMeasure[fun σ => window i j (wave b) σ - window i j (wave l) σ |
        MeasurableSpace.comap (look (2 ^ m)) inferInstance]) σ‖ ^ 2 ∂ν.toMeasure ≤
          K * 2 ^ m * ∑ n ∈ Ico l b, μ n := by
  obtain ⟨μ, K, h0, hs, hK, hr⟩ := exists_reading h hij
  refine ⟨μ, K, h0, hs, hK, fun m l b hml hlb => ?_⟩
  have hS : 0 ≤ K * 2 ^ m * ∑ n ∈ Ico l b, μ n :=
    mul_nonneg (by positivity) (sum_nonneg fun l _ => h0 l)
  have hc : Continuous fun σ : SpinConfiguration N => window i j (wave b) σ - window i j (wave l) σ :=
    (continuous_window i j _).sub (continuous_window i j _)
  have key := condExp_le (μ := ν.toMeasure) (ρ := look (2 ^ m)) (continuous_look _).measurable
    (f := fun σ => window i j (wave b) σ - window i j (wave l) σ)
    (hc.memLp_of_hasCompactSupport (.of_compactSpace _)) (K := √(K * 2 ^ m * ∑ n ∈ Ico l b, μ n))
    (Real.sqrt_nonneg _) fun g hg _ => ?_
  · rwa [Real.sq_sqrt hS] at key
  · have hgc : Continuous fun σ : SpinConfiguration N => g (look (2 ^ m) σ) :=
      hg.comp (continuous_look _)
    have h1 := hr (fun σ => g (look (2 ^ m) σ)) m hgc (fun σ τ he => by
      congr 1
      exact funext fun x => he x.2) l b hml hlb
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
    have hi (w : Duration.Window) : Integrable
        (fun σ => (g (look (2 ^ m) σ) * conj (window i j w σ)).re) ν.toMeasure :=
      (Complex.continuous_re.comp (hgc.mul (Complex.continuous_conj.comp
        (continuous_window i j w)))).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [against, against, ← integral_sub (hi _) (hi _)]
    exact integral_congr_ae (.of_forall fun σ => by simp only [map_sub, mul_sub, Complex.sub_re])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
