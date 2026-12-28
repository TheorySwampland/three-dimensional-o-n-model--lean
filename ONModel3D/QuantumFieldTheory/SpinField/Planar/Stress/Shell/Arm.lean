module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Spin

/-!
# One-arm control at the critical temperature

The radius of the inner averaging box can be rounded down. In the
result the susceptibility and the volume use exactly the radius of
the requested prediction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Construction Scaling.Thermal.Dose
open scoped InnerProductSpace

namespace Arm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {k r : ℕ} {x : Site}

open Construction.WallGate (Cost)

variable {C : ℝ}

private theorem ratio {N t u V : ℝ} (hN : 0 < N) (ht : 0 < t)
    (hV : 0 ≤ V) (hs : t ^ 3 ≤ 1024 * N) (hu : u ^ 2 ≤ N * V) :
    u ≤ N * 32 * Real.sqrt (V / t ^ 3) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (N * V) * t ^ 3 := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ (N * V) * (1024 * N) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem estimate (hν : IsFreeBoundaryState betaChi ν)
    (hc : Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C)
    (hC : 0 < C) (hk : 0 < k) (hr : 5 * k ≤ r) (hr' : r ≤ 10 * k) :
    arm betaChi (box (r - 1)) 0 ≤ (32 * C) * Real.sqrt (boxSum ν r / (r : ℝ)^3) := by
  have hcard : (k : ℝ)^3 ≤ (box k).card := by exact_mod_cast cube_le_card_box k
  have hN : 0 < ((box k).card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  have ht : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hs : (r : ℝ)^3 ≤ 1024 * (box k).card := by
    calc
      _ ≤ (10 * (k : ℝ)) ^ 3 := by gcongr; exact_mod_cast hr'
      _ = 1000 * (k : ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul (by norm_num) hcard (by positivity) (by norm_num)
  have hu := ratio hN ht (NonGaussian.Threshold.boxSum_pos hν _).le hs
    (variance hν (show 2 * k ≤ r by omega))
  apply le_of_mul_le_mul_left _ hN
  exact (compare hc hC hk hr).trans ((mul_le_mul_of_nonneg_left hu hC.le).trans_eq (by ring))

/-- Single-radius estimate. No hypothesis at other length scales is needed. -/
theorem density (hν : IsFreeBoundaryState betaChi ν)
    (hc : Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C)
    (hC : 0 < C) (hk : 0 < k) (hr : 5 * k ≤ r) (hr' : r ≤ 10 * k) :
    arm betaChi (box r) 0 ^ 2 ≤ (32 * C)^2 * NonGaussian.Threshold.boxDensity ν r := by
  have hβ := NonGaussian.Threshold.betaChi_pos.le
  have hm (s : ℕ) : (0 : Site) ∈ box s := mem_box_norm.mpr (by simp)
  have ha := (arm_antitone hβ (Cut.box_subset (Nat.sub_le r 1)) (hm _)).trans
    (estimate hν hc hC hk hr hr')
  have hb := pow_le_pow_left₀ (arm_nonneg hβ (hm r)) ha 2
  rwa [mul_pow, Real.sq_sqrt (div_nonneg (NonGaussian.Threshold.boxSum_pos hν r).le
    (by positivity))] at hb

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C) :
    ∀ᶠ r : ℕ in atTop,
      arm betaChi (box (r - 1)) 0 ≤ (32 * C) * Real.sqrt (boxSum ν r / (r : ℝ)^3) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop (5 * (K + 1))] with r hr
  exact estimate hν (hK (r / 5) (by omega)) hC (by omega) (by omega) (by omega)

theorem single_prediction (r : ℕ) (i : Fin 2) :
    prediction (fun σ => (σ 0).val i) r ≤ arm betaChi (box (r - 1)) 0 := by
  have h := coordinate_bounded 0 i
  rw [prediction_wall h.1]
  have hi := (h.gibbsAverage (box (r - 1))).integrable (freeCube r)
  have hm : (0 : Site) ∈ box (r - 1) := mem_box_norm.mpr (by simp)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const _) (fun σ => single hm i σ)

end Arm

open Construction.WallGate (Cost)

theorem oneArmPrediction_of_cost {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4 * k)) (box k) (cubeWall (4 * k)) C) :
    OneArmPrediction ν := by
  refine ⟨32 * C, by positivity, ?_⟩
  filter_upwards [Arm.bound hν hC hc] with r hr i using (Arm.single_prediction r i).trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
