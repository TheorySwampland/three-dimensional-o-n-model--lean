module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
public import MaximalCorrelation.Bound

/-! # Covariance of two normalized pinning densities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 maximal_correlation_bound_explicit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r : ℕ} {i j c d : Site}
  {S T : Finset Site} {C : ℝ}

/-- A common upper bound for the pin on every admissible block. -/
def PinBounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ (c : Site) (S : Finset Site), S ⊆ move c (box s) →
    ∀ t σ, pin ν s c S t σ ≤ C

theorem dist_one_of_ne (hij : i ≠ j) : 1 ≤ dist i j := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
  refine le_trans ?_ (dist_le_pi_dist i j k)
  rw [Int.dist_eq,← Int.cast_sub]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)

theorem mem_outer {x : Site} : x ∈ outer s c ↔ dist x c ≤ (5*s : ℕ) := by
  rw [outer, mem_move_iff, Critical.mem_box_norm,dist_eq_norm]

theorem outer_disjoint (hd : 5*(s:ℝ) + 5*(r:ℝ) < dist c d) :
    Disjoint (outer s c) (outer r d) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  rw [mem_outer,dist_comm] at hx
  rw [mem_outer] at hy
  push_cast at hx hy
  exact hd.not_ge ((dist_triangle _ x _).trans (add_le_add hx hy))

theorem pin_local (ν : ProbabilityMeasure (SpinConfiguration 2))
    (s : ℕ) (c : Site) (S : Finset Site) (t : Circle) :
    IsLocalL2 ν.toMeasure (Metric.closedBall c (5*s : ℕ)) (pin ν s c S t) := by
  have hc := continuous_pin ν s c S t
  exact ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
    (pin_depends ν s c S t).mono fun _ hx => Metric.mem_closedBall.mpr (mem_outer.mp hx)⟩

theorem H_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) :
    IsLocalL2 ν.toMeasure (Metric.closedBall (center s i) (5*s : ℕ)) (H ν s i) :=
  pin_local _ _ _ _ _

theorem pin_variance_le (hb : PinBounded ν C) (hs : 1 ≤ s) (hS : S ⊆ move c (box s))
    (t : Circle) : variance (pin ν s c S t) ν.toMeasure ≤ C^2 := by
  have hp := (pin_local ν s c S t).memLp
  refine (variance_le_expectation_sq hp.aestronglyMeasurable).trans ?_
  have hh := integral_mono hp.integrable_sq (integrable_const (C^2)) fun σ =>
    pow_le_pow_left₀ (pin_pos ν s c S t σ).le (hb s hs c S hS t σ) 2
  simpa only [Pi.pow_apply,integral_const,probReal_univ,one_smul] using hh

theorem H_variance_le (hb : PinBounded ν C) (hs : 1 ≤ s) (i : Site) :
    variance (H ν s i) ν.toMeasure ≤ C^2 := pin_variance_le hb hs (by exact le_rfl) 1

theorem covariance_pin (ν : ProbabilityMeasure (SpinConfiguration 2))
    (s r : ℕ) (c d : Site) (S T : Finset Site) :
    covariance (pin ν s c S 1) (pin ν r d T 1) ν.toMeasure =
      (∫ σ, pin ν s c S 1 σ * pin ν r d T 1 σ ∂ν.toMeasure) - 1 := by
  rw [covariance_eq_sub (pin_local ν s c S 1).memLp (pin_local ν r d T 1).memLp,
    integral_pin,integral_pin,one_mul]
  rfl

theorem D_covariance (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site) :
    D ν s i = covariance (H ν s 0) (H ν s i) ν.toMeasure := by
  simp only [D,H,covariance,integral_pin]

theorem D_sub_covariance (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i j : Site) :
    D ν s (j-i) = covariance (H ν s i) (H ν s j) ν.toMeasure := by
  rw [D_sub hν]
  simp only [H,covariance,integral_pin]

theorem covariance_factor_le (hb : PinBounded ν C) (hs : 1 ≤ s) (i j : Site) :
    Real.sqrt (variance (H ν s i) ν.toMeasure * variance (H ν s j) ν.toMeasure) ≤ C^2 := by
  exact (Real.sqrt_le_iff.mpr ⟨sq_nonneg _, by
    rw [sq (C^2)]
    exact mul_le_mul (H_variance_le hb hs i) (H_variance_le hb hs j)
      (variance_nonneg _ _) (sq_nonneg _)⟩)

private theorem decay_factor {d s : ℝ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    300 * (1 + 5*s) / (64 * s * d) ≤ 100 / (1 + d) := by
  have hp : 0 < s := by linarith
  have hq : 0 < d := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hd,hs,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hs)]

theorem H_covariance_le (hν : IsFreeBoundaryState betaChi ν)
    (hb : PinBounded ν C) (hs : 1 ≤ s) (i j : Site) :
    |covariance (H ν s i) (H ν s j) ν.toMeasure| ≤ 100 * C^2 / (1 + ‖i-j‖) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  by_cases he : i = j
  · subst j
    rw [covariance_self (H_local ν s i).measurable.aemeasurable, abs_of_nonneg (variance_nonneg _ _),
      sub_self,norm_zero,add_zero,div_one]
    nlinarith only [H_variance_le hb hs i,sq_nonneg C]
  have hd := dist_one_of_ne he
  have hgap : 4 * (1 + (max (5*s : ℕ) (5*s : ℕ) : ℝ)) ≤ dist (center s i) (center s j) := by
    rw [max_self,dist_center]
    push_cast
    nlinarith only [hs',mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) s)]
  have hu := maximal_correlation_bound_explicit (Spin 2) ν.toMeasure
    (Threshold.reflected hν).1 _ _ _ _ hgap _ _ (H_local ν s i) (H_local ν s j)
  rw [Real.sqrt_mul_self (by positivity),dist_center] at hu
  push_cast at hu
  rw [← dist_eq_norm, mul_div_right_comm]
  exact hu.trans (mul_le_mul (decay_factor hd hs') (covariance_factor_le hb hs i j)
    (Real.sqrt_nonneg _) (by positivity))

theorem pair_decay_of_bound (hν : IsFreeBoundaryState betaChi ν)
    (hb : PinBounded ν C) (hs : 1 ≤ s) (i : Site) :
    |D ν s i| ≤ 100 * C^2 / (1 + ‖i‖) := by
  rw [D_covariance]
  simpa only [zero_sub,norm_neg] using H_covariance_le hν hb hs 0 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
