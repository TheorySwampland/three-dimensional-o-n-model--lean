module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LimitMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite arrow windows with an extra source

The factorial inversion used for vacuum currents still applies if an
extra constant and a larger rate are needed to dominate the coefficients.
The constant and the rates may depend on the finite observation window.
This allows the two limits in `xy-threshold/arm.md` to be taken separately.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram.XY
open StatisticalMechanics.PhaseDiagram.XY.Current
open scoped Topology

variable {B : Type} [Fintype B] {μ : ProbabilityMeasure Counts} {j : B ↪ LatticeArrow}
  {A : B → ℝ} {C : ℝ}

/-- Mixed falling factorial moment on the chosen directed arrows. -/
def factorialMoment (μ : ProbabilityMeasure Counts) (j : B ↪ LatticeArrow) (k : B → ℕ) : ℝ :=
  ∫ m, falling (sample j m) k ∂μ.toMeasure

theorem factorialMoment_nonneg (μ : ProbabilityMeasure Counts) (j : B ↪ LatticeArrow)
    (k : B → ℕ) : 0 ≤ factorialMoment μ j k :=
  integral_nonneg fun _ => falling_nonneg _ _

/-- A rate bound on all mixed moments, at a fixed set of sites. -/
structure FactorialBound (μ : ProbabilityMeasure Counts) (j : B ↪ LatticeArrow)
    (A : B → ℝ) (C : ℝ) : Prop where
  integrable : ∀ k, Integrable (fun m => falling (sample j m) k) μ.toMeasure
  le : ∀ k, factorialMoment μ j k ≤ C * ratePower A k

theorem FactorialBound.inverse_le (h : FactorialBound μ j A C) (k n : B → ℕ) :
    |inverseKernel k n| * factorialMoment μ j (k+n) ≤
      C * Current.weight A k * Current.weight A n := by
  refine (mul_le_mul_of_nonneg_left (h.le (k+n)) (abs_nonneg _)).trans_eq ?_
  rw [mul_left_comm, abs_inverseKernel_mul, mul_assoc]

theorem FactorialBound.atom_le (h : FactorialBound μ j A C) (k : B → ℕ) :
    μ.toMeasure.real (observation j k) ≤ C * Current.weight A k := by
  have hk : 0 ≤ inverseKernel k 0 := by
    apply Finset.prod_nonneg
    intro i _
    simp only [Pi.zero_apply, inverseFactor, pow_zero]
    positivity
  have he : inverseKernel k 0 * falling k k = 1 := by
    rw [inverseKernel, falling, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by simpa using inverseFactor_apply (k i) (k i) 0
  have hb := h.inverse_le k 0
  rw [abs_of_nonneg hk, add_zero, weight_zero, mul_one, factorialMoment,
    ← integral_const_mul] at hb
  have hm := measurable_observation j k
  rw [← integral_indicator_one hm]
  refine le_trans (integral_mono ((integrable_const (1 : ℝ)).indicator hm)
    ((h.integrable k).const_mul _) ?_) hb
  intro m
  by_cases ha : m ∈ observation j k
  · change _ ≤ inverseKernel k 0 * falling (sample j m) k
    rw [Set.indicator_of_mem ha, show sample j m = k from ha, he]
    exact le_rfl
  · rw [Set.indicator_of_notMem ha]
    exact mul_nonneg hk (falling_nonneg _ _)

theorem FactorialBound.hasSum (h : FactorialBound μ j A C) (k : B → ℕ) :
    HasSum (fun n => inverseKernel k n * factorialMoment μ j (k+n))
      (μ.toMeasure.real (observation j k)) := by
  classical
  let F := fun n m => inverseKernel k n * falling (sample j m) (k+n)
  have hi (n) : Integrable (F n) μ.toMeasure := (h.integrable (k+n)).const_mul _
  have hb : Summable fun n => ∫ m, ‖F n m‖ ∂μ.toMeasure := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ ((summable_weight A).mul_left (C * Current.weight A k))
    intro n
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (falling_nonneg _ _),
      integral_const_mul]
    exact h.inverse_le k n
  have he (m) : (∑' n, F n m) = (observation j k).indicator (1 : Counts → ℝ) m := by
    refine (hasSum_inverseKernel (sample j m) k).tsum_eq.trans ?_
    by_cases hmk : sample j m = k <;> simp [observation, hmk]
  have hs := hasSum_integral_of_summable_integral_norm hi hb
  simp only [he, integral_indicator_one (measurable_observation j k)] at hs
  simpa only [F, integral_const_mul, factorialMoment] using hs

/-- Point masses reconstructed from an array of mixed falling factorial moments. -/
def atom (M : (B → ℕ) → ℝ) (k : B → ℕ) : ℝ :=
  ∑' n, inverseKernel k n * M (k+n)

theorem FactorialBound.atom_eq (h : FactorialBound μ j A C) (k : B → ℕ) :
    atom (factorialMoment μ j) k = μ.toMeasure.real (observation j k) :=
  (h.hasSum k).tsum_eq

variable {ι : Type*} {P : ι → ProbabilityMeasure Counts} {l : Filter ι} {M : (B → ℕ) → ℝ}

/-- Local moment convergence together with a single eventual rate bound. -/
structure WindowLimit (P : ι → ProbabilityMeasure Counts) (l : Filter ι)
    (j : B ↪ LatticeArrow) (M : (B → ℕ) → ℝ) : Prop where
  bound : ∃ (A : B → ℝ) (C : ℝ), ∀ᶠ i in l, FactorialBound (P i) j A C
  tendsto : ∀ k, Tendsto (fun i => factorialMoment (P i) j k) l (𝓝 (M k))

theorem WindowLimit.tendsto_atom (h : WindowLimit P l j M) (k : B → ℕ) :
    Tendsto (fun i => (P i).toMeasure.real (observation j k)) l (𝓝 (atom M k)) := by
  obtain ⟨A,C,hb⟩ := h.bound
  let f := fun i n => inverseKernel k n * factorialMoment (P i) j (k+n)
  have hm : ∀ᶠ i in l, ∀ n, ‖f i n‖ ≤ C * Current.weight A k * Current.weight A n := by
    filter_upwards [hb] with i hi n
    unfold f
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (factorialMoment_nonneg _ _ _)]
    exact hi.inverse_le k n
  have ht := tendsto_tsum_of_dominated_convergence (f := f)
    ((summable_weight A).mul_left (C * Current.weight A k))
    (fun n => (h.tendsto (k+n)).const_mul (inverseKernel k n)) hm
  exact ht.congr' (hb.mono fun _ hi => hi.atom_eq k)

theorem WindowLimit.atom_nonneg [l.NeBot] (h : WindowLimit P l j M) (k : B → ℕ) :
    0 ≤ atom M k :=
  ge_of_tendsto (h.tendsto_atom k) (Eventually.of_forall fun _ => measureReal_nonneg)

theorem WindowLimit.atom_le [l.NeBot] (h : WindowLimit P l j M)
    (hb : ∀ᶠ i in l, FactorialBound (P i) j A C) (k : B → ℕ) :
    atom M k ≤ C * Current.weight A k :=
  le_of_tendsto (h.tendsto_atom k) (hb.mono fun _ hi => hi.atom_le k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
