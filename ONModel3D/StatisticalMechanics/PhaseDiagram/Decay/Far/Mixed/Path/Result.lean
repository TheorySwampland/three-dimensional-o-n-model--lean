module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Cosine
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Result

/-! The path comparison of arrival/mixed.md (3) for the second coefficient.
The two excess pairs of signs permit a second difference with no loss. The
comparison holds with any number of additional balanced pairs of the inner
window. This lets the inner window be tested by a bounded function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

open Duration.Cut (torusGraph torus_integral lift lift_coe)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped NNReal

/-- Two copies of each window and `k` extra pairs of the inner window. -/
def field (i j : Fin N) (U W : Window) (k : ℕ) (σ : SpinConfiguration N) : ℝ :=
  (window i j W σ ^ 2 * window i j U σ ^ 2).re * (‖window i j U σ‖ ^ 2) ^ k

theorem continuous_field (i j : Fin N) (U W : Window) (k : ℕ) : Continuous (field i j U W k) :=
  (Complex.continuous_re.comp (((continuous_window i j W).pow 2).mul
    ((continuous_window i j U).pow 2))).mul (((continuous_window i j U).norm.pow 2).pow k)

/-- The cosine test with the quadratic coefficient equal to one. -/
def cosine (t x : ℝ) : ℝ := 2 / t ^ 2 * (1 - Real.cos (t * x))

theorem continuous_cosine (t : ℝ) : Continuous (cosine t) := by unfold cosine; fun_prop

/-- The reading of a test against the two pairs of magnetic legs. -/
def weigh (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (U W : Window) (k : ℕ)
    (F : SpinConfiguration N → ℝ) : ℝ := ∫ σ, field i j U W k σ * F σ ∂ν.toMeasure

variable {U W : Window} {B : Finset Site} {v : Site → ℝ}

theorem excess_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hv : ∀ x, 0 ≤ v x) (B : Finset Site) (k : ℕ) (t c : ℝ) (hc : |c| ≤ 1) :
    0 ≤ weigh i j ν U W k (fun σ => Path.excess t c (twin i j B v σ)) := by
  have hF : Continuous fun σ => field i j U W k σ * Path.excess t c (twin i j B v σ) :=
    (continuous_field _ _ _ _ _).mul ((Path.continuous_excess _ _).comp (continuous_twin _ _ _ _))
  refine ge_of_tendsto (Duration.tendsto_observe h hF) (Eventually.of_forall fun l => ?_)
  let p := dyadicProjection l
  let a (y : DyadicTorus l) : ℝ≥0 := ∑ x ∈ B, if p x = y then (v x / 2).toNNReal else 0
  have ha (η : PeriodicConfig N (DyadicTorus l)) : twin i j B v (extendPeriod p η) =
      2 * ∑ y, (a y : ℝ) * (coord i j (η y) ^ 2).re := by
    have e (y : DyadicTorus l) : 2 * ((a y : ℝ) * (coord i j (η y) ^ 2).re) =
        ∑ x ∈ B, if p x = y then v x * (coord i j (η (p x)) ^ 2).re else 0 := by
      rw [NNReal.coe_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [Real.coe_toNNReal _ (div_nonneg (hv x) zero_le_two), hx]
        ring
      · simp
    rw [mul_sum]
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    rfl
  have hp (f : Window) (hf : 0 ≤ f) (η : PeriodicConfig N (DyadicTorus l)) :
      window i j f (extendPeriod p η) = Path.probe i j (lift p f) η := by
    rw [← Duration.value_push]
    simp only [Path.probe, lift_coe p hf]
    rfl
  rw [torus_integral h.pos.le p hF]
  refine div_nonneg ?_ (torusPartition_pos N β p).le
  simp only [field, ha, hp U hU, hp W hW]
  exact Path.graph_cosine (torusGraph h.pos.le p) hij a (lift p U) (lift p W) k t c hc

/-- The two-strand estimate. No absolute value of the unconditioned far field is used. -/
theorem cosine_le (h : BoundaryState β ν) (hij : i ≠ j) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hv : ∀ x, 0 ≤ v x) (B : Finset Site) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |weigh i j ν U W k (fun σ => cosine t (twin i j B v σ))| ≤
      weigh i j ν U W k (fun σ => twin i j B v σ ^ 2) := by
  let A := twin i j B v
  let X := field i j U W k
  have hA : Continuous A := continuous_twin _ _ _ _
  have hX : Continuous X := continuous_field _ _ _ _ _
  have h1 : Integrable (fun σ => X σ * A σ ^ 2) ν.toMeasure :=
    (hX.mul (hA.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun σ => X σ * cosine t (A σ)) ν.toMeasure :=
    (hX.mul ((continuous_cosine _).comp hA)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h3 (c : ℝ) (hc : |c| ≤ 1) :
      0 ≤ weigh i j ν U W k (fun σ => A σ ^ 2) +
        c * weigh i j ν U W k (fun σ => cosine t (A σ)) := by
    refine le_trans (mul_nonneg (by positivity : 0 ≤ 2 / t ^ 2) (excess_nonneg h hij hU hW hv B k t c hc))
      (le_of_eq ?_)
    rw [weigh, weigh, weigh, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h1 (h2.const_mul c)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Path.excess, cosine, A, X]
    field_simp
  exact abs_le.mpr ⟨by linarith [h3 1 (by norm_num)], by linarith [h3 (-1) (by norm_num)]⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
