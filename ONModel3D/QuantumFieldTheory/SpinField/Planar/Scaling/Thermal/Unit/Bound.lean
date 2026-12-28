module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum
import Mathlib.Tactic.Abel

/-! Bounds on the variance of the sum of parallel centered heat bonds
in a cubic window. The diagonal gives the volume lower bound. For the
upper bound each row costs at most one ordinary magnetic bubble. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics (target)
open QFTInfra.LatticeMaximalCorrelation (covariance_comp)
open NonGaussian (betaChi)
open IntegerCharge.Growth (bubble)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def boxVariance (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  variance (fun σ => ∑ x ∈ box R, U ν x σ) ν.toMeasure

theorem boxVariance_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    boxVariance ν R = ∑ x ∈ box R, ∑ y ∈ box R,
      covariance (bondValue 2 (x,0)) (bondValue 2 (y,0)) ν.toMeasure := by
  have hi (x : Site) : Integrable (bondValue 2 (x,0)) ν.toMeasure :=
    (bondValue 2 (x,0)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [boxVariance, variance_fun_sum' (X := fun x => U ν x)
    (fun x _ => (U ν x).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change covariance (fun σ => bondValue 2 (x,0) σ - readings ν (bondValue 2 (x,0)))
    (fun σ => bondValue 2 (y,0) σ - readings ν (bondValue 2 (y,0))) ν.toMeasure = _
  rw [covariance_sub_const_left (hi x), covariance_sub_const_right (hi y)]

private theorem diagonal (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    covariance (bondValue 2 (x,0)) (bondValue 2 (x,0)) ν.toMeasure = heatCov ν 0 := by
  have he : bondValue 2 (0,0) ∘ QFTInfra.LatticeMaximalCorrelation.translate x =
      bondValue 2 (x,0) := by
    funext σ
    simp [bondValue_apply, QFTInfra.LatticeMaximalCorrelation.translate, target]
  have h := covariance_comp ((NonGaussian.Threshold.reflected hν).1.stationary x)
    (bond_local ν 0).memLp (bond_local ν 0).memLp
  simpa only [he, heatCov, Nat.cast_zero, Pi.single_zero] using h

private theorem row (hν : IsFreeBoundaryState betaChi ν) {R : ℕ} {x : Site} (hx : x ∈ box R) :
    ∑ y ∈ box R, covariance (bondValue 2 (x,0)) (bondValue 2 (y,0)) ν.toMeasure ≤
      bubble ν (2*(R+1)) := by
  let t : Site := Pi.single 0 1
  let g (z : Site) := spinTwoPoint ν z ^ 2
  have hu (z : Site) (hz : z ∈ box (R+1)) :
      ∑ y ∈ box R, g (y-z) ≤ bubble ν (2*(R+1)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => g (y-z)) (Pressure.box_succ R)
      (fun _ _ _ => sq_nonneg _)).trans (Decay.Far.sum_translate g (fun _ => sq_nonneg _) hz)
  have hp (y : Site) :
      covariance (bondValue 2 (x,0)) (bondValue 2 (y,0)) ν.toMeasure ≤
        (g (y-(x-t)) + g (y-(x+t)) + 2 * g (y-x)) / 4 := by
    have ht := (NonGaussian.Threshold.state_of_free hν).stationary
    refine (bond_covariance_le hν (x,0) (y,0)).trans ?_
    change (spinTwoPoint ν (y+t-x) * spinTwoPoint ν (x+t-y) +
      spinTwoPoint ν (y-x) * spinTwoPoint ν (x+t-(y+t))) / 2 ≤ _
    rw [show y+t-x = y-(x-t) by abel, ← neg_sub y (x+t), spinTwoPoint_neg ht,
      add_sub_add_right_eq_sub, ← neg_sub y x, spinTwoPoint_neg ht]
    unfold g
    linarith only [sq_nonneg (spinTwoPoint ν (y-(x-t)) - spinTwoPoint ν (y-(x+t)))]
  refine (Finset.sum_le_sum (s := box R) (fun y _ => hp y)).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨hm,hp'⟩ := Pressure.step_mem_box_succ hx 0
  linarith only [hu (x-t) hp', hu (x+t) hm, hu x (Pressure.box_succ R hx)]

theorem boxVariance_bound (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    ((box R).card : ℝ) * heatCov ν 0 ≤ boxVariance ν R ∧
      boxVariance ν R ≤ ((box R).card : ℝ) * bubble ν (2*(R+1)) := by
  rw [boxVariance_eq]
  constructor
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← diagonal hν x]
    exact Finset.single_le_sum (fun y _ => bond_covariance_nonneg hν (x,0) (y,0)) hx
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun _ hx => row hν hx

/-- The variance is at least of volume order and saves a strict power
over the fourth power of the radius. -/
theorem boxVariance_power (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α c C : ℝ, 0 < α ∧ α < 1 ∧ 0 < c ∧ 0 < C ∧ ∀ R : ℕ,
      c * ((R : ℝ)+1)^3 ≤ boxVariance ν R ∧
      boxVariance ν R ≤ C * ((R : ℝ)+1)^(4-α) := by
  obtain ⟨α,A,ha,hb,hA,hu⟩ := bubble_upper hν
  have hp := heatCov_zero_pos hν
  refine ⟨α, heatCov ν 0, 2^3 * (A * 3^(1-α)), ha, hb, hp, by positivity, fun R => ?_⟩
  obtain ⟨hl,hr⟩ := boxVariance_bound hν R
  rw [Pressure.box_card] at hl hr
  push_cast at hl hr
  have hn := Nat.cast_nonneg (α := ℝ) R
  constructor
  · rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _) hp.le) hl
  have hv := hu (2*(R+1))
  push_cast at hv
  refine hr.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
  calc
    _ ≤ (2 * ((R:ℝ)+1))^3 * (A * (3 * ((R:ℝ)+1))^(1-α)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only) 3)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by linarith only [hn]) (sub_nonneg.mpr hb.le)) hA.le) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, Real.mul_rpow (by norm_num) (by positivity),
        show 4 - α = 3 + (1 - α) by ring, Real.rpow_add (by positivity), Real.rpow_ofNat]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
end
