module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Orientation

/-! # Window values and velocities in dimensionless coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation Matrix
open scoped ContDiff

/-- Smooth scalar window, supported inside one unit cell. -/
structure Window where
  value : Point 2 → ℝ
  smooth : ContDiff ℝ ∞ value
  support : tsupport value ⊆ Metric.closedBall 0 (1 / 2)

namespace Window

variable (W : Window)

theorem exists_bound : ∃ C : ℝ, 0 < C ∧ ∀ x : Point 2, ‖x‖ ≤ 1 / 2 →
    |W.value x| ≤ C ∧ ‖fderiv ℝ W.value x‖ ≤ C := by
  have hs := isCompact_closedBall (0 : Point 2) (1 / 2)
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn W.smooth.continuous.continuousOn
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn
    (W.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨1 + |A| + |B|, by positivity, fun x hx => ?_⟩
  have hm : x ∈ Metric.closedBall (0 : Point 2) (1 / 2) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  rw [← Real.norm_eq_abs]
  exact ⟨(hA x hm).trans (by linarith [le_abs_self A, abs_nonneg B]),
    (hB x hm).trans (by linarith [le_abs_self B, abs_nonneg A])⟩

def bound : ℝ := W.exists_bound.choose

theorem bound_pos : 0 < W.bound := W.exists_bound.choose_spec.1

/-- The derivative of the relative coordinate in a moving window. -/
def velocity (k : ℝ) (b : Posterior.Axis) (y : Point 2) : Point 2 :=
  - (k • (Chain.probe b).1 + y ⨯₃ (Chain.probe b).2)

/-- Value or derivative of an individual channel at relative coordinate
`y`. Translations are in units of the net spacing, rotations use the
basis about this particular window center. -/
def profile (k : ℝ) (b : Option Posterior.Axis) (g : SpinGroup 3) (y : Point 2) : ℝ :=
  match b with
  | none => W.value (turn g⁻¹ y)
  | some i => fderiv ℝ W.value (turn g⁻¹ y) (turn g⁻¹ (velocity k i y))

theorem continuous_velocity (k : ℝ) (b : Posterior.Axis) : Continuous (velocity k b) := by
  have h : Continuous fun y : Point 2 => y ⨯₃ (Chain.probe b).2 := by
    apply continuous_pi
    intro i
    simp only [cross_apply]
    fin_cases i <;> dsimp <;> fun_prop
  exact (continuous_const.add h).neg

theorem continuous_profile (k : ℝ) (b : Option Posterior.Axis) :
    Continuous fun p : SpinGroup 3 × Point 2 => W.profile k b p.1 p.2 := by
  have h : Continuous fun p : SpinGroup 3 × Point 2 => turn p.1⁻¹ p.2 :=
    continuous_turn.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
  cases b with
  | none => exact W.smooth.continuous.comp h
  | some b =>
    have hg : Continuous fun p : SpinGroup 3 × Point 2 => turn p.1⁻¹ (velocity k b p.2) :=
      h.comp (continuous_fst.prodMk ((continuous_velocity k b).comp continuous_snd))
    exact ((W.smooth.continuous_fderiv (by simp)).comp h).clm_apply hg

theorem profile_zero (k : ℝ) (b : Option Posterior.Axis) (g : SpinGroup 3) {y : Point 2}
    (hy : 1 / 2 < ‖turn g⁻¹ y‖) :
    W.profile k b g y = 0 := by
  have he : turn g⁻¹ y ∉ tsupport W.value := by
    intro ht
    have hm := W.support ht
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact hy.not_ge hm
  cases b with
  | none =>
    rw [profile]
    exact image_eq_zero_of_notMem_tsupport he
  | some i =>
    rw [profile, fderiv_of_notMem_tsupport ℝ he]
    rfl

theorem profile_support (k : ℝ) (b : Option Posterior.Axis) (g : SpinGroup 3) {y : Point 2}
    (hy : W.profile k b g y ≠ 0) : ‖y‖ ≤ 1 := by
  have hn : ‖turn g⁻¹ y‖ ≤ 1 / 2 := le_of_not_gt fun h => hy (W.profile_zero k b g h)
  linarith [le_turn g⁻¹ y]

theorem velocity_le {k : ℝ} (hk : 1 ≤ k) (b : Posterior.Axis) {y : Point 2}
    (hy : ‖y‖ ≤ 1) : ‖velocity k b y‖ ≤ k + 2 := by
  rw [velocity, norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ k)]
    exact mul_le_of_le_one_right (by linarith) (Chain.probe_bound b).1
  · refine (Chain.cross_bound _ _).trans ?_
    exact (mul_le_of_le_one_right (by positivity) (Chain.probe_bound b).2).trans
      (mul_le_of_le_one_right (by norm_num) hy)

theorem profile_bound {k : ℝ} (hk : 1 ≤ k) (b : Option Posterior.Axis) (g : SpinGroup 3)
    (y : Point 2) : |W.profile k b g y| ≤ W.bound * (2 * (k + 2)) := by
  have hC := W.bound_pos
  by_cases hy : ‖turn g⁻¹ y‖ ≤ 1 / 2
  · have hn : ‖y‖ ≤ 1 := by linarith [le_turn g⁻¹ y]
    have hb := W.exists_bound.choose_spec.2 _ hy
    cases b with
    | none =>
      exact hb.1.trans (le_mul_of_one_le_right hC.le (by linarith))
    | some b =>
      rw [profile, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hb.2 ?_ (norm_nonneg _) hC.le)
      exact (turn_le _ _).trans (mul_le_mul_of_nonneg_left (velocity_le hk b hn) (by norm_num))
  rw [W.profile_zero _ _ _ (lt_of_not_ge hy), abs_zero]
  positivity

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
