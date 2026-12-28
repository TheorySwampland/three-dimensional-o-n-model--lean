module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Decay
import Mathlib.Algebra.Order.Ring.Abs

/-! Compute the last normalization from the same finite pair table
as the subtraction term. The square root and its integer powers are
uniformly stable on the actual range of the pair variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Normalize

open Critical NonGaussian MeasureTheory Filter
open Tail (scale nodes pairWeight)
open Speed (spacing error)
open Contact (width width_bounds)
open Observation.Lattice (value value_eq)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ξ σ μ R : ℝ}

def reference (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest) (ξ σ t : ℝ) : ℝ :=
  let a := spacing t
  let s := scale ξ σ t
  let m := width ξ σ t
  ∑ x ∈ nodes ν a s p m, pairWeight ν a s p m x * spinMoment ν (fun _ => 0) x

def factor (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest) (t : ℝ) : ℝ :=
  (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg (spacing t)).val *
    probeNorm ν S p (spacing t)

theorem reference_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    {t : ℝ} (hm : 0 < width ξ σ t) :
    reference ν p ξ σ t = Contact.away ν (spacing t) (Tail.probe ξ σ t p)
      (width ξ σ t) (spinMoment ν (fun _ => 0)) := by
  rw [Tail.probe, Tail.away_sum hm]
  simp only [reference, pairWeight, mul_assoc]

theorem factor_sq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest) (t : ℝ) :
    factor hν S p t ^ 2 = value ν (spacing t) (fun _ => 0) (fun _ : Fin 2 => p) := by
  rw [value_eq _ _ hν hS]
  exact (variance_law ν hS _ _ _).symm

theorem reference_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |factor hν S p t ^ 2 - reference ν p ξ σ t| ≤ C * error ξ t ^ σ := by
  obtain ⟨u, V, _, hu, _, hV, _, hr, _⟩ :=
    Record.Axis.both_of_charge_history hν hμ hR hcharge
  obtain ⟨C, hC, hc⟩ := Tail.joint hν p hξ hξ₁ hσ
    (by positivity : 0 < 3 / 2 + u) hV.le (Eventually.of_forall fun _ => hr _)
  have hm : min σ (σ * (3 / 2 + u)) = σ :=
    min_eq_left (le_mul_of_one_le_right hσ.le (by linarith))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, width_bounds hξ hξ₁ hσ] with t ht hw
  rw [factor_sq hν hS, reference_eq _ _ hw.1]
  simpa only [hm] using ht.1

private theorem root_power {x y L U C e : ℝ} (n : ℕ) (hL : 0 < L) (hx : L ≤ x)
    (hu : x ≤ U) (hh : |x ^ 2 - y| ≤ C * e) (he : C * e ≤ min (L ^ 2 / 2) 1) :
    (L / 2) ^ n ≤ Real.sqrt y ^ n ∧
      |x ^ n - Real.sqrt y ^ n| ≤ (C / L * n * (U + 1) ^ (n - 1)) * e := by
  have hl : 0 < x := hL.trans_le hx
  have h₁ : L / 2 ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [pow_le_pow_left₀ hL.le hx 2, sq_nonneg L, (le_abs_self _).trans
      (hh.trans (he.trans (min_le_left _ _)))]
  have h₂ : Real.sqrt y ≤ U + 1 := by
    have hU := hl.trans_le hu
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [hU, pow_le_pow_left₀ hl.le hu 2, (abs_le.mp
      (hh.trans (he.trans (min_le_right _ _)))).1]
  have hy : 0 < y := Real.sqrt_pos.mp ((half_pos hL).trans_le h₁)
  have hs : |x - Real.sqrt y| ≤ C / L * e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    refine (mul_le_mul_of_nonneg_left (hx.trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg y))) (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (add_nonneg hl.le (Real.sqrt_nonneg y)), ← abs_mul,
      mul_comm (x - Real.sqrt y), ← sq_sub_sq, Real.sq_sqrt hy.le]
    exact hh
  have hm : max |x| |Real.sqrt y| ≤ U + 1 := by
    rw [abs_of_pos hl, abs_of_nonneg (Real.sqrt_nonneg y)]
    exact max_le (hu.trans (le_add_of_nonneg_right zero_le_one)) h₂
  refine ⟨pow_le_pow_left₀ (half_pos hL).le h₁ n, (abs_pow_sub_pow_le _ _ _).trans ?_⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
    (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hm _)
    (by positivity) (mul_nonneg ((abs_nonneg _).trans hs) (Nat.cast_nonneg _))).trans_eq (by ring)

theorem power_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (n : ℕ) (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ L D : ℝ, 0 < L ∧ 0 ≤ D ∧ ∀ᶠ t in atTop,
      L ≤ Real.sqrt (reference ν p ξ σ t) ^ n ∧
      |factor hν S p t ^ n - Real.sqrt (reference ν p ξ σ t) ^ n| ≤ D * error ξ t ^ σ := by
  obtain ⟨L, U, hL, hU, ha⟩ := probe_comparable hν hS hp
  obtain ⟨C, hC, hc⟩ := reference_error hν hS p hμ hR hcharge hξ hξ₁ hσ
  have ht := (Contact.tendsto_power hξ hσ).const_mul C
  rw [mul_zero] at ht
  refine ⟨(L / 2) ^ n, C / L * n * (U + 1) ^ (n - 1), by positivity, by positivity, ?_⟩
  filter_upwards [tendsto_spacing.eventually ha, hc,
    ht.eventually_le_const (by positivity : 0 < min (L ^ 2 / 2) 1)] with t hh hh' he
  exact root_power n hL hh.1 hh.2 hh' he

/-! A finite signed velocity, with all four center sums and the
normalizing power computed on the same two finite tables. No test
derivative enters this numerical expression. -/

def slope (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest) (i : Separate.Test)
    (ξ σ t : ℝ) : ℝ := Tail.reading ν p i ξ σ t / Real.sqrt (reference ν p ξ σ t) ^ i.n

theorem measurable_slope (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    (i : Separate.Test) (ξ σ : ℝ) :
    Measurable (slope ν p i ξ σ) := by
  have hm : Measurable (fun t => Contact.away ν (spacing t) (Tail.probe ξ σ t p)
      (Contact.width ξ σ t) (spinMoment ν (fun _ => 0))) :=
    Tail.measurable_away ν p _ ξ σ
  have he : reference ν p ξ σ = fun t => Contact.away ν (spacing t) (Tail.probe ξ σ t p)
      (Contact.width ξ σ t) (spinMoment ν (fun _ => 0)) := by
    funext t
    by_cases hh : 0 < Contact.width ξ σ t
    · exact reference_eq ν p hh
    have h₀ (x) : Contact.retained 0 x = 0 := by norm_num [Contact.retained, Contact.cut]
    simp [reference, Contact.away, Tail.pairWeight, Nat.eq_zero_of_not_pos hh, h₀]
  rw [← he] at hm
  exact (Tail.measurable_reading ν p i ξ σ).div (hm.sqrt.pow_const i.n)

theorem bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop,
      |deriv (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s))) t| ≤ K := by
  let G := fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s))
  by_contra h
  have ha (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ (n : ℝ) < |deriv G t| := by
    by_contra! hn
    exact h ⟨n, Nat.cast_nonneg _, eventually_atTop.mpr ⟨n, hn⟩⟩
  choose t ht he using ha
  have hu : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hu
  obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp hv
  have hb := (tendsto_deriv_read hν hS hp (hu.comp hk.tendsto_atTop) hl.1 i).abs
  have hw : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  obtain ⟨j, hj, hkj⟩ := ((hb.eventually_lt_const (lt_add_one _)).and
    (hw.eventually_ge_atTop (|response i p P| + 1))).exists
  exact (he (k j)).not_ge (hj.le.trans hkj)

private theorem divide {x y d r L D K B e : ℝ} (hL : 0 < L) (hy : L ≤ y)
    (hd : |d| ≤ K) (hx : |x - y| ≤ D * e) (hr : |x * d - r| ≤ B * e) :
    |d - r / y| ≤ (K * D + B) / L * e := by
  have hp := hL.trans_le hy
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  refine (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ?_
  rw [show |d - r / y| * y = |(d - r / y) * y| by rw [abs_mul, abs_of_pos hp],
    sub_mul, div_mul_cancel₀ _ hp.ne',
    show d * y - r = (x * d - r) - d * (x - y) by ring]
  have hh : |d * (x - y)| ≤ K * (D * e) := by
    rw [abs_mul]
    exact mul_le_mul hd hx (abs_nonneg _) ((abs_nonneg _).trans hd)
  exact (abs_sub _ _).trans ((add_le_add hr hh).trans_eq (by ring))

theorem approximation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in atTop,
      |deriv (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s))) t -
        slope ν p i ξ σ t| ≤ D * error ξ t ^ σ := by
  obtain ⟨L, D, hL, hD, hd⟩ := power_error hν hS hp i.n hμ hR hcharge hξ hξ₁ hσ
  obtain ⟨K, hK, hk⟩ := bounded hν hS hp i
  obtain ⟨B, hB, hb⟩ := Tail.reading_error hν hS hp i hμ hR hcharge hξ hξ₁ hσ
  obtain ⟨C, hC, hc⟩ := residual_error hν hS hp i
  refine ⟨(K * D + (C + B)) / L, by positivity, ?_⟩
  filter_upwards [hd, hk, hb, hc, Contact.fine hξ₁ hσ, eventually_pos hν hS hp,
    eventually_ge_atTop (0 : ℝ)] with t ht h ht' he ha hn ht₀
  refine divide hL ht.1 h ht.2 ?_
  have ha' : (spacing t).val ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₀)
  have hu := he.trans (mul_le_mul_of_nonneg_left
    ((sq_le (spacing t).property.le ha').trans ha) hC)
  rw [boxLaw, relative_law hS hn] at hu
  rw [(hasDerivAt_read hS hn i).deriv, add_mul]
  exact (abs_sub_le _ (residual ν (spacing t) p i) _).trans (add_le_add hu ht')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Normalize
end
