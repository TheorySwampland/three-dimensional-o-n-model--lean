module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Dose

/-! Decay of the fourth pairing on the entire heated band. The estimate
is uniform over all larger admissible doses at a fixed lattice length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter MeasureTheory NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

namespace Ring

theorem Wire.absolute {M E a b : ℝ} (h : Wire M E a b) : Wire M |E| a b := by
  refine ⟨h.first, h.fourth, ?_⟩
  simpa only [abs_abs] using h.comparison

namespace Window

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B K : ℕ} {M A : ℝ}
    (w : Window betaChi m B K M A)

theorem absolute_le {n : ℕ} (hn : Fits B K n) {b : ℝ}
    (hb : b ∈ Set.Icc (betaChi / 2) betaChi) :
    |w.pair n b| ≤ M * (A * patches K)^4 *
      Real.exp (-(2 * ((K : ℝ) - 21) * width B K) * (n * m b)) := by
  have hk : (256 : ℝ) ≤ K := by exact_mod_cast w.size
  have hm := m_nonneg (show b ∈ Set.Ioc 0 betaChi from
    ⟨(half_pos betaChi_pos).trans_le hb.1, hb.2⟩)
  have hr : width B K * n ≤ 2 * (radius B K n : ℝ) := by
    have h : (1 : ℝ) ≤ radius B K n := by exact_mod_cast hn.radius_pos
    have hx : width B K * n < (radius B K n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h, hx]
  refine ((w.wire n hn b hb).absolute.pairing_le_exp w.moment_pos.le
    (w.transfer _ hn.radius_pos _ hb)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg w.moment_pos.le (by positivity))
  have hgap : 0 ≤ 2 * ((K : ℝ) - 21) := by linarith only [hk]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hgap) hm]

theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (hp : Positive betaChi (Unit.T ν) m) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, ∀ q : ℝ,
      ((k : ℝ) + 1)^3 ≤ q → temperature betaChi (Unit.T ν) n q ∈ Set.Icc (betaChi / 2) betaChi →
      |w.pair n (temperature betaChi (Unit.T ν) n q)| ≤
        M * (A * patches K)^4 * Real.exp (-c * k) := by
  obtain ⟨d, hd, hl⟩ := hp.uniform_cubic hν
  let D := 2 * ((K : ℝ) - 21) * width B K
  have hk' : (256 : ℝ) ≤ K := by exact_mod_cast w.size
  have hD : 0 < D := mul_pos (by linarith only [hk']) (width_pos w.collar w.size)
  refine ⟨D * d, mul_pos hD hd, fun k hk => ?_⟩
  filter_upwards [eventually_fits w.collar w.size, hl k hk] with n hn hx q hq hb
  refine (w.absolute_le hn hb).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg w.moment_pos.le (by positivity))
  have he := hx q hq ((half_pos betaChi_pos).trans_le hb.1)
  change -D * rate betaChi (Unit.T ν) m n q ≤ -(D * d) * k
  rw [neg_mul, neg_mul, mul_assoc D d, mul_comm d]
  exact neg_le_neg (mul_le_mul_of_nonneg_left he hD.le)

/-- The lower cutoffs for the dose and the lattice length are independent. -/
theorem small (hν : IsFreeBoundaryState betaChi ν)
    (hp : Positive betaChi (Unit.T ν) m) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q ≥ Q,
      temperature betaChi (Unit.T ν) n q ∈ Set.Icc (betaChi / 2) betaChi →
      |w.pair n (temperature betaChi (Unit.T ν) n q)| < ε := by
  obtain ⟨c, hc, hl⟩ := w.uniform hν hp
  have hx : Tendsto (fun k : ℕ => M * (A * patches K)^4 * Real.exp (-c * k))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using! (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul
        (M * (A * patches K)^4)
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop 0).and (hx.eventually_lt_const hε)).exists
  refine ⟨((k : ℝ) + 1)^3, by positivity, ?_⟩
  exact (hl k hk).mono fun n hn q hq hb => (hn q hq hb).trans_lt h

theorem tends_zero (hν : IsFreeBoundaryState betaChi ν)
    (hp : Positive betaChi (Unit.T ν) m) {ι : Type*} {l : Filter ι} {u : ι → ℕ} {d : ι → ℝ}
    (hu : Tendsto u l atTop) (hd : Tendsto d l atTop)
    (hb : ∀ᶠ i in l, temperature betaChi (Unit.T ν) (u i) (d i) ∈ Set.Icc (betaChi / 2) betaChi) :
    Tendsto (fun i => w.pair (u i) (temperature betaChi (Unit.T ν) (u i) (d i))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨Q, _, hx⟩ := w.small hν hp hε
  filter_upwards [hu.eventually hx, hd.eventually (eventually_ge_atTop Q), hb]
    with i hn hq hi
  simpa only [Real.dist_eq, sub_zero] using hn _ hq hi

end Window

end Ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
