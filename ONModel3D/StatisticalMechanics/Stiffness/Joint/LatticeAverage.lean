module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeShift
public import MaximalCorrelation.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Weighted spatial averages of a local observable concentrate at its mean. The
covariance of two distant translates tends to zero, and near translates have a
negligible share of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The covariance of an observable and its translate. -/
def lag (ν : ProbabilityMeasure (SpinConfiguration N)) (h : C(SpinConfiguration N, ℝ))
    (z : Site) : ℝ :=
  ∫ σ, (h σ - ∫ τ, h τ ∂ν.toMeasure) * (h (fun x => σ (z + x)) - ∫ τ, h τ ∂ν.toMeasure) ∂ν.toMeasure

theorem tendsto_lag (hr : IsReflectionPositiveState ν.toMeasure) (h : C(SpinConfiguration N, ℝ))
    {B : Set Site} (hB : B.Finite) (hd : DependsOn h B) : Tendsto (lag ν h) cofinite (𝓝 0) := by
  have hl : IsLocalL2 ν.toMeasure B h :=
    ⟨h.continuous.measurable, h.continuous.memLp_of_hasCompactSupport (.of_compactSpace _), hd⟩
  refine (hr.mixing B B hB hB h h hl hl).congr fun a => ?_
  rw [covariance, lag]
  have he := Ward.integral_shift (ν := ν) hr.stationary a h.continuous
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (h σ - _) * (h (fun x => σ (a + x)) - ∫ σ, h (fun x => σ (a + x)) ∂ν.toMeasure) = _
  rw [he]

/-- The mean square of a centered weighted sum, for weights of small size. -/
theorem weighted_sq_le (hr : IsReflectionPositiveState ν.toMeasure) (h : C(SpinConfiguration N, ℝ))
    {B : Set Site} (hB : B.Finite) (hd : DependsOn h B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset Site) (w : Site → ℝ) (W : ℝ), (∀ x, |w x| ≤ W) →
      (∫ σ, (∑ x ∈ S, w x * (h (fun z => σ (x + z)) - ∫ τ, h τ ∂ν.toMeasure)) ^ 2 ∂ν.toMeasure) ≤
        ε * (∑ x ∈ S, |w x|) ^ 2 + K * W * ∑ x ∈ S, |w x| := by
  classical
  have hs : IsTranslationInvariant ν := hr.stationary
  set m := ∫ τ, h τ ∂ν.toMeasure
  have hf : {z | ¬ |lag ν h z| ≤ ε}.Finite := by
    have h1 := (tendsto_lag hr h hB hd).eventually (Metric.closedBall_mem_nhds (0:ℝ) hε)
    refine Filter.eventually_cofinite.mp (h1.mono fun z hz => ?_)
    rwa [dist_zero_right, Real.norm_eq_abs] at hz
  let F := hf.toFinset
  let A := ∑ z ∈ F, |lag ν h z|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlag (z : Site) : |lag ν h z| ≤ ε + if z ∈ F then A else 0 := by
    by_cases hz : z ∈ F
    · rw [ite_eq_left hz]
      exact (Finset.single_le_sum (fun z _ => abs_nonneg (lag ν h z)) hz).trans
        (le_add_of_nonneg_left hε.le)
    · rw [ite_eq_right hz, add_zero]
      by_contra hn
      exact hz (hf.mem_toFinset.mpr hn)
  refine ⟨A * F.card, by positivity, fun S w W hW => ?_⟩
  let g (x : Site) (σ : SpinConfiguration N) : ℝ := h (fun z => σ (x + z)) - m
  have hc (x : Site) : Continuous (g x) :=
    (h.continuous.comp (by fun_prop : Continuous fun (σ : SpinConfiguration N) z => σ (x + z))).sub
      continuous_const
  have hg (x z : Site) : (∫ σ, g x σ * g z σ ∂ν.toMeasure) = lag ν h (z - x) := by
    rw [lag, ← Ward.integral_shift hs x (F := fun σ => (h σ - m) *
      (h (fun u => σ (z - x + u)) - m)) ((h.continuous.sub continuous_const).mul
        ((h.continuous.comp (by fun_prop)).sub continuous_const))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [g, ← add_assoc, add_sub_cancel]
  have h1 : (∫ σ, (∑ x ∈ S, w x * g x σ) ^ 2 ∂ν.toMeasure) =
      ∑ x ∈ S, ∑ z ∈ S, w x * w z * lag ν h (z - x) := by
    have he (σ : SpinConfiguration N) : (∑ x ∈ S, w x * g x σ) ^ 2 =
        ∑ x ∈ S, ∑ z ∈ S, w x * w z * (g x σ * g z σ) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
    have hi (x z : Site) : Integrable (fun σ => w x * w z * (g x σ * g z σ)) ν.toMeasure :=
      Twist.integrable (continuous_const.mul ((hc x).mul (hc z)))
    simp only [he]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun z _ => hi x z]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun z _ => hi x z]
    exact Finset.sum_congr rfl fun z _ => by rw [integral_const_mul, hg]
  change (∫ σ, (∑ x ∈ S, w x * g x σ) ^ 2 ∂ν.toMeasure) ≤ _
  rw [h1]
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  have h2 (x : Site) : ∑ z ∈ S, w x * w z * lag ν h (z - x) ≤
      |w x| * (ε * ∑ z ∈ S, |w z| + A * F.card * W) := by
    have h3 : ∑ z ∈ S, |w z| * (if z - x ∈ F then A else 0) ≤ A * F.card * W := by
      calc _ ≤ ∑ z ∈ S, (if z - x ∈ F then W * A else 0) := Finset.sum_le_sum fun z _ => by
            split_ifs
            · exact mul_le_mul_of_nonneg_right (hW z) hA
            · rw [mul_zero]
        _ = ((S.filter fun z => z - x ∈ F).card : ℝ) * (W * A) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (F.card : ℝ) * (W * A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_card_of_injOn (· - x)
              (fun z hz => (Finset.mem_filter.mp hz).2) fun a _ b _ hab => sub_left_injective hab
        _ = _ := by ring
    calc _ ≤ ∑ z ∈ S, |w x| * (|w z| * (ε + if z - x ∈ F then A else 0)) := by
          refine Finset.sum_le_sum fun z _ => (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlag _) (abs_nonneg _))
            (abs_nonneg _)
      _ = |w x| * (ε * ∑ z ∈ S, |w z| + ∑ z ∈ S, |w z| * (if z - x ∈ F then A else 0)) := by
          rw [← Finset.mul_sum, Finset.mul_sum (a := ε), ← Finset.sum_add_distrib]
          exact congrArg _ (Finset.sum_congr rfl fun z _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h3]) (abs_nonneg _)
  refine (Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_
  rw [← Finset.sum_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
