module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Long intervals in the original susceptibility. For each fixed law
and every integer multiplier, arbitrarily large pairs of radii exhibit
its susceptibility exponent up to the same constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2}

private theorem calibration (hν : IsFreeBoundaryState betaChi ν)
    {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ((varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
      (reciprocal n hn)).val * x) ^ 2 * boxSum ν n = x ^ 2 * (n : ℝ) ^ 3 := by
  have h := amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg hn
  change (amplitude ν (meshRadius (reciprocal n hn)) / ((n : ℝ)⁻¹) ^ 3 * x) ^ 2 * _ = _
  rw [reciprocal, meshRadius_reciprocal n hn, inv_pow, div_inv_eq_mul, Threshold.boxSum_eq]
  calc
    _ = ((amplitude ν n) ^ 2 * ((n : ℝ) ^ 3 * susceptibility ν n)) * x ^ 2 * (n : ℝ) ^ 3 := by
      ring
    _ = _ := by rw [h, one_mul]

theorem reciprocal_comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ (n : ℕ → ℕ) (hn : ∀ j, 0 < n j),
      Tendsto n atTop atTop → ∀ᶠ j in atTop,
        let b := probeNorm ν S p (reciprocal (n j) (hn j))
        0 < b ∧ L * boxSum ν (n j) ≤ b ^ 2 * (n j : ℝ) ^ 3 ∧
          b ^ 2 * (n j : ℝ) ^ 3 ≤ U * boxSum ν (n j) := by
  obtain ⟨L, U, hL, hU, hc⟩ := probe_comparable hν hS hp
  refine ⟨L ^ 2, U ^ 2, by positivity, by positivity, fun n hn ht => ?_⟩
  have ha : Vanishing (fun j => reciprocal (n j) (hn j)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hm := Ratio.tendsto_atBot_of_vanishing ha
  filter_upwards [hm.eventually hc, hm.eventually (probe_pos hν hS hp)] with j hj hb
  refine ⟨hb, ?_⟩
  rw [← calibration hν (hn j)]
  have hx := (Threshold.boxSum_pos hν (n j)).le
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le hj.1 2) hx,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hL.le.trans hj.1) hj.2 2) hx⟩

private theorem compare_ratio {L U X Y a b n k : ℝ} (hx : 0 < X) (ha : 0 < a)
    (hs : L * X ≤ a ^ 2 * n ^ 3 ∧ a ^ 2 * n ^ 3 ≤ U * X)
    (ht : L * Y ≤ b ^ 2 * (k * n) ^ 3 ∧ b ^ 2 * (k * n) ^ 3 ≤ U * Y)
    (hk : 0 < k) :
    L * ((b / a) ^ 2 * k ^ 3) ≤ U * (Y / X) ∧
      L * (Y / X) ≤ U * ((b / a) ^ 2 * k ^ 3) := by
  let z := (b / a) ^ 2 * k ^ 3
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z * (a ^ 2 * n ^ 3) = b ^ 2 * (k * n) ^ 3 := by
    unfold z
    field_simp
  constructor
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc U, div_mul_cancel₀ _ hx.ne', mul_comm L, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs.1 hz).trans (he.le.trans ht.2)
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc L, div_mul_cancel₀ _ hx.ne', mul_comm U, mul_assoc]
    exact ht.1.trans (he.ge.trans (mul_le_mul_of_nonneg_left hs.2 hz))

/-- One constant works for all fixed fields. The inner radius may
depend on the field and the requested multiplier. -/
theorem fixed_box_sample (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), ∀ k : ℕ, 0 < k →
      ∃ᶠ n : ℕ in atTop,
        (k : ℝ) ^ (3 - 2 * dimension p μ) ≤ C * (boxSum ν (k*n) / boxSum ν n) ∧
        boxSum ν (k*n) / boxSum ν n ≤ C * (k : ℝ) ^ (3 - 2 * dimension p μ) := by
  obtain ⟨L, U, hL, hU, hc⟩ := reciprocal_comparison hν hS hp
  refine ⟨2 * U / L, by positivity, fun μ hμ k hk => ?_⟩
  obtain ⟨n, hn, ht, hl⟩ := reciprocal_cluster hν hS hp hμ.1
  have hv := reciprocal_ratio hν hS hp hμ hn ht hl hk
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd := Real.rpow_pos_of_pos hk' (3 - 2 * dimension p μ)
  have hkn : Tendsto (fun j => k * n j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ hk) ht
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [hc n hn ht, hc _ (fun j => Nat.mul_pos hk (hn j)) hkn,
    hv.eventually_const_lt (half_lt_self hd), hv.eventually_lt_const (lt_two_mul_self hd)]
    with j hj hj' h₁ h₂
  have hu := hj'.2
  rw [Nat.cast_mul] at hu
  obtain ⟨hs, ht'⟩ := compare_ratio (Threshold.boxSum_pos hν _) hj.1 hj.2 hu hk'
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left h₁.le hL.le, hs]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left h₂.le hU.le, ht']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
