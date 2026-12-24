module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Grid
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Spatial averages of a random array with bounded moments. Their moments are
bounded, and a test function changes little under a fixed lattice displacement.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ → ℝ} {M R : ℕ} {f : RealTest}

/-- The bounds for the moments of a spatial average against a function bounded by B. -/
def averaged (M : ℕ) (B : ℝ) (m : ℕ → ℝ) (q : ℕ) : ℝ := (B * (2 * M + 1) ^ 3) ^ q * m q

theorem sum_pow_le (s : Finset Site) (hs : s.Nonempty) {z : Site → ℝ} (hz : ∀ x, 0 ≤ z x) (q : ℕ) :
    (∑ x ∈ s, z x) ^ q * s.card ≤ (s.card : ℝ) ^ q * ∑ x ∈ s, z x ^ q := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rcases q with _ | q
  · simp
  · have h := pow_sum_div_card_le_sum_pow (s := s) (f := z) (fun x _ => hz x) q
    rw [div_le_iff₀ (by positivity)] at h
    calc (∑ x ∈ s, z x) ^ (q + 1) * s.card ≤ ((∑ x ∈ s, z x ^ (q + 1)) * s.card ^ q) * s.card := by
          gcongr
      _ = _ := by ring

theorem average_moderate {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, |sample R f x| ≤ B) (hR : 1 ≤ R)
    {U : Site → Ω → ℝ} (hU : ∀ x, Moderate μ m (U x)) :
    Moderate μ (averaged M B m) fun ω => average M R f fun x => U x ω := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  let s := box (M * R)
  have hs : s.Nonempty := ⟨0, (Pressure.box_mem_iff _ _).mpr fun i => by
    simp only [Pi.zero_apply]
    omega⟩
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hm : AEStronglyMeasurable (fun ω => average M R f fun x => U x ω) μ := by
    have h : AEStronglyMeasurable (fun ω => ∑ x ∈ s, sample R f x * U x ω) μ :=
      Finset.aestronglyMeasurable_fun_sum s fun x _ => (hU x).measurable.const_mul _
    simpa only [average, div_eq_mul_inv] using h.mul_const _
  have hi (q : ℕ) : Integrable (fun ω => (B * (2 * M + 1) ^ 3) ^ q *
      ((∑ x ∈ s, |U x ω| ^ q) / s.card)) μ :=
    ((integrable_finsetSum _ fun x _ => (hU x).integrable q).div_const _).const_mul _
  have key (q : ℕ) (ω : Ω) : |average M R f fun x => U x ω| ^ q ≤
      (B * (2 * M + 1) ^ 3) ^ q * ((∑ x ∈ s, |U x ω| ^ q) / s.card) := by
    have h1 : |average M R f fun x => U x ω| ≤ B * (∑ x ∈ s, |U x ω|) / R ^ 3 := by
      rw [average, abs_div, abs_of_pos (by positivity : (0:ℝ) < R ^ 3)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
    have h2 := sum_pow_le s hs (fun x => abs_nonneg (U x ω)) q
    have h3 := pow_le_pow_left₀ hc.le (box_card_le M hR) q
    have hS : 0 ≤ ∑ x ∈ s, |U x ω| ^ q := Finset.sum_nonneg fun x _ => pow_nonneg (abs_nonneg _) q
    calc |average M R f fun x => U x ω| ^ q ≤ (B * (∑ x ∈ s, |U x ω|) / R ^ 3) ^ q :=
          pow_le_pow_left₀ (abs_nonneg _) h1 q
      _ = (B / R ^ 3) ^ q * ((∑ x ∈ s, |U x ω|) ^ q * s.card) / s.card := by
          rw [mul_div_right_comm, mul_pow]
          field_simp
      _ ≤ (B / R ^ 3) ^ q * (((2 * M + 1) ^ 3 * R ^ 3) ^ q * ∑ x ∈ s, |U x ω| ^ q) / s.card :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_right h3 hS)) (by positivity)) hc.le
      _ = (B / R ^ 3 * ((2 * M + 1) ^ 3 * R ^ 3)) ^ q * ((∑ x ∈ s, |U x ω| ^ q) / s.card) := by
          rw [mul_pow (B / (R:ℝ) ^ 3)]
          ring
      _ = _ := by
          congr 2
          field_simp
  have hj (q : ℕ) : Integrable (fun ω => |average M R f fun x => U x ω| ^ q) μ :=
    (hi q).mono' (hm.norm.pow q) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) q)]
      exact key q ω)
  refine ⟨hm, hj, fun q => (integral_mono (hj q) (hi q) (key q)).trans ?_⟩
  rw [integral_const_mul, integral_div, integral_finsetSum _ fun x _ => (hU x).integrable q]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hc, mul_comm]
  exact (Finset.sum_le_card_nsmul _ _ _ fun x _ => (hU x).le q).trans_eq (nsmul_eq_mul _ _)

/-- A sampled test function is nearly invariant under a fixed displacement. -/
theorem eventually_sample_shift (f : RealTest) (k : Site) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ x, |sample R f (x + k) - sample R f x| ≤ η := by
  have hu : UniformContinuous (f.toZeroAtInfty : (Fin 3 → ℝ) → ℝ) :=
    ZeroAtInftyContinuousMap.uniformContinuous _
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu η hη
  have hl : Tendsto (fun R : ℕ => ‖(fun i => (k i : ℝ))‖ / (R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_lt_const hδ, eventually_ge_atTop 1] with R hR hR1 x
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have h1 : dist (fun i => ((x + k) i : ℝ) / R) (fun i => (x i : ℝ) / R) < δ := by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i => ?_) hR
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR0]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    rw [Pi.add_apply]
    push_cast
    rw [add_sub_cancel_left]
    exact norm_le_pi_norm (fun i => (k i : ℝ)) i
  have h2 := h h1
  rw [Real.dist_eq] at h2
  exact h2.le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
