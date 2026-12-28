module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Lower
public import MaximalCorrelation.Displacement

/-! # Displacement control for pinning densities on the coarse grid -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 maximal_correlation_bound_explicit covariance_displacement_le)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ} {C : ℝ}

private theorem displaced_gap (s : ℕ) (i w : Site) (hi : (q:ℝ) ≤ ‖i‖)
    (hw : 20 * ‖w‖ ≤ q) :
    4 * ((8*s*q : ℕ) : ℝ) + 10 * dist (center s w) 0 ≤ dist (center s 0) (center s i) := by
  rw [dist_zero_right,norm_center,dist_center,dist_zero_left]
  push_cast
  have hs := Nat.cast_nonneg (α := ℝ) s
  nlinarith only [mul_le_mul_of_nonneg_left hi hs,mul_le_mul_of_nonneg_left hw hs]

private theorem uniform_factor (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hq : 4 ≤ q) (x y : Site) (hd : ((8*s*q : ℕ) : ℝ) ≤ dist x y)
    (F G : SpinConfiguration 2 → ℝ)
    (hF : IsLocalL2 ν.toMeasure (Metric.closedBall x (5*s : ℕ)) F)
    (hG : IsLocalL2 ν.toMeasure (Metric.closedBall y (5*s : ℕ)) G) :
    |covariance F G ν.toMeasure| ≤ 300 / q *
      Real.sqrt (variance F ν.toMeasure * variance G ν.toMeasure) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hq' : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := by linarith
  have hp := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) s)
  push_cast at hd
  have hg : 4 * (1 + (max (5*s : ℕ) (5*s : ℕ) : ℝ)) ≤ dist x y := by
    rw [max_self]
    push_cast
    nlinarith only [hs',hp,hd]
  have hxy : 0 < dist x y := by nlinarith only [hd,hs',hp]
  refine (maximal_correlation_bound_explicit (Spin 2) ν.toMeasure
    (Threshold.reflected hν).1 _ _ _ _ hg _ _ hF hG).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul_self (by positivity),div_le_div_iff₀ hxy hq₀]
  push_cast
  nlinarith only [hd,mul_le_mul_of_nonneg_right hs' hq₀.le,hq₀]

private theorem factor_le {q s z : ℝ} (hs : 0 < s) (hq : 0 < q) (hz : 0 ≤ z) (C : ℝ) :
    5 * (64 * s * z) * (300 / q / (8*s*q+1)) * C^2 ≤ 12000 * C^2 * z / q^2 := by
  calc
    _ ≤ 5 * (64 * s * z) * (300 / q / (8*s*q)) * C^2 := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = _ := by field_simp; ring

theorem displacement_of_bound (hν : IsFreeBoundaryState betaChi ν)
    (hb : PinBounded ν C) (hs : 1 ≤ s) (hq : 4 ≤ q) (i w : Site) (hi : (q:ℝ) ≤ ‖i‖)
    (hw : 20 * ‖w‖ ≤ q) :
    |D ν s (i+w) - D ν s i| ≤ 12000 * C^2 * ‖w‖ / (q:ℝ)^2 := by
  have hμ := (Threshold.reflected hν).1
  have hsq : 2*(5*s) ≤ 8*s*q := by
    have h := Nat.mul_le_mul_left (8*s) hq
    omega
  have hu := covariance_displacement_le hμ (by positivity : 0 ≤ 300/(q:ℝ))
    hsq (displaced_gap s i w hi hw) (uniform_factor hν hs hq) (H_local ν s 0) (H_local ν s i)
  have he : QFTInfra.LatticeMaximalCorrelation.shift (center s w) (H ν s i) = H ν s (i+w) := by
    funext σ
    rw [add_comm]
    exact H_translate hν s i w σ
  rw [he,← D_covariance,← D_covariance,dist_zero_right,norm_center] at hu
  push_cast at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (covariance_factor_le hb hs 0 i)
    (by positivity)).trans ?_)
  exact factor_le (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr (by omega : 0 < q)) (norm_nonneg _) _

theorem pair_displacement (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s q : ℕ, 1 ≤ s → 4 ≤ q →
      ∀ i w : Site, (q:ℝ) ≤ ‖i‖ → 20 * ‖w‖ ≤ q →
        |D ν s (i+w) - D ν s i| ≤ C * ‖w‖ / (q:ℝ)^2 := by
  obtain ⟨B,hB,hb⟩ := pin_bound hν ht
  exact ⟨12000*B^2, by positivity, fun _ _ hs hq => displacement_of_bound hν hb hs hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
