module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Smooth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Move

/-! The scaled two-point functions on a fixed dyadic band. The single
charge converges also at moving points. For the double charge it suffices to
work at the corners of the cells containing a prescribed continuum point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Backward.Double (band mem_band)
open Tensor (corner point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n k : ℕ} {A : ℝ}

/-- Ordinary covariance in the units of the radius. -/
def single (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ)
    (x : Site) : ℝ := 2 ^ n * charge i j 1 ν x

/-- Double covariance in the units of the squared ordinary field. -/
def second (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ)
    (x : Site) : ℝ := 4 ^ n * charge i j 2 ν x / relative i j ν n ^ 2

theorem single_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (n : ℕ) (x : Site) :
    0 ≤ single i j ν n x := mul_nonneg (by positivity) (Growth.charge_nonneg h hij _ _)

theorem second_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (n : ℕ) (x : Site) :
    0 ≤ second i j ν n x :=
  div_nonneg (mul_nonneg (by positivity) (Growth.charge_nonneg h hij _ _)) (sq_nonneg _)

theorem four_pow (n : ℕ) : (4 : ℝ) ^ n = (2 ^ n : ℝ) ^ 2 := by
  rw [← pow_mul, mul_comm n, pow_mul]
  norm_num

theorem second_eq (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n : ℕ) (x : Site) :
    second i j ν n x = 2 * amplitude i j ν n ^ 2 *
      (charge i j 2 ν x / double i j ν (2 ^ n) ^ 2) := by
  rw [second, amplitude, relative, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    div_div_eq_mul_div, four_pow]
  ring

theorem amplitude_limit (ha : Tendsto (fun R : ℕ => (R : ℝ) * axial i j ν R) atTop (𝓝 A)) :
    Tendsto (amplitude i j ν) atTop (𝓝 A) := by
  exact (ha.comp dyadic).congr fun n => by simp [amplitude]

theorem single_limit (h : BoundaryState β ν) (hij : i ≠ j) (hf : Chain.IsFree i j ν)
    (ha : Tendsto (fun R : ℕ => (R : ℝ) * axial i j ν R) atTop (𝓝 A))
    {p : Space} (hp : p ≠ 0) {x : ℕ → Site} (hx : Tendsto (fun n => point (2 ^ n) (x n)) atTop (𝓝 p)) :
    Tendsto (fun n => single i j ν n (x n)) atTop (𝓝 (A * ‖p‖⁻¹)) := by
  have hp0 := norm_pos_iff.mpr hp
  have h1 : Tendsto (fun n => charge i j 1 ν (x n) / axial i j ν (2 ^ n) -
      ‖point (2 ^ n) (x n)‖⁻¹) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [dyadic.eventually (hf.newton (‖p‖ / 2) (‖p‖ + 1) (ε / 2) (by positivity)
      (by positivity)), hx.norm.eventually (le_mem_nhds (half_lt_self hp0)),
      hx.norm.eventually (ge_mem_nhds (lt_add_one _))] with n h1 h2 h3
    rw [Real.dist_eq, sub_zero]
    exact (h1 _ h2 h3).trans_lt (half_lt_self hε)
  have h2 := h1.add (hx.norm.inv₀ hp0.ne')
  simp only [sub_add_cancel, zero_add] at h2
  refine ((amplitude_limit ha).mul h2).congr fun n => ?_
  rw [amplitude, single, mul_assoc, mul_div_cancel₀ _ (Growth.axial_pos h hij _).ne']

theorem second_limit (h : BoundaryState β ν) (hij : i ≠ j) (he : Exhausted i j ν)
    (ha : Tendsto (fun R : ℕ => (R : ℝ) * axial i j ν R) atTop (𝓝 A))
    {p : Space} (hp : p ≠ 0) :
    Tendsto (fun n => second i j ν n (corner (2 ^ n) p)) atTop (𝓝 (2 * (A * ‖p‖⁻¹) ^ 2)) := by
  have h1 := (limit_at h he hp).add ((coefficient_sq h hij he).mul_const (‖p‖⁻¹ ^ 2))
  simp only [sub_add_cancel, zero_add, one_mul] at h1
  rw [mul_pow, ← mul_assoc]
  simp only [second_eq]
  exact (((amplitude_limit ha).pow 2).const_mul 2).mul (h1.comp dyadic)

theorem band_bound (h : BoundaryState β ν) (hij : i ≠ j) (ha : Ratio.Far.Amplitude i j ν)
    (hu : Steady i j ν) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ band k n,
      single i j ν n x ≤ B ∧ second i j ν n x ≤ B := by
  obtain ⟨A, hA, hl⟩ := ha
  let L := 8 * (2 : ℝ) ^ k
  have hL : 0 < L := by unfold L; positivity
  have h1 := (amplitude_limit hl).eventually_le_const (lt_add_one A)
  refine ⟨max (L * (A + 1)) (2 * (A + 1) ^ 2 * L ^ 2), by positivity, ?_⟩
  filter_upwards [h1, Backward.Double.axial_back ⟨A, hA, hl⟩ k,
    Backward.Double.double_back h hij ⟨A, hA, hl⟩ hu k,
    eventually_ge_atTop k] with n hn h2 h3 hnk x hx
  have hr : 2 ^ (n - k) ≤ radius x := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
    rw [← pow_add, Nat.add_sub_of_le hnk]
    exact (mem_band.mp hx).2
  have hg := Growth.axial_pos h hij (2 ^ n)
  have hd := Growth.double_pos h hij (2 ^ n)
  constructor
  · refine le_max_of_le_left ?_
    have h4 : charge i j 1 ν x ≤ L * axial i j ν (2 ^ n) := by
      refine (Growth.charge_le_axis h hij one_ne_zero x).trans
        (((Growth.axial_anti h hij hr).trans h2).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) (by positivity)) hg.le
    rw [single]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hn hL.le)
  · refine le_max_of_le_right ?_
    have h4 : charge i j 2 ν x / double i j ν (2 ^ n) ^ 2 ≤ L ^ 2 := by
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      refine (Growth.charge_le_axis h hij (by decide : (2 : ℕ) ≠ 0) x).trans ?_
      rw [← Growth.double_sq h hij]
      exact pow_le_pow_left₀ (Growth.double_pos h hij _).le ((Growth.double_anti h hij hr).trans h3) _
    rw [second_eq]
    have h5 : 0 ≤ amplitude i j ν n := mul_nonneg (by positivity) hg.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 hn _) two_pos.le) h4
      (div_nonneg (Growth.charge_nonneg h hij _ _) (sq_nonneg _)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
