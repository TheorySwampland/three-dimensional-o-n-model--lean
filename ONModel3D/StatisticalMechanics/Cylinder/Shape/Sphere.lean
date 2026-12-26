module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Angle
public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Pair
import Mathlib.Tactic

/-! Averaging an arbitrary real spin source over the sphere, and the Lipschitz bound for the logarithmic average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open scoped InnerProductSpace

theorem continuous_Phi (N : ℕ+) : Continuous (Phi N) := by
  have hc : Continuous (Function.uncurry fun t : ℝ => fun x : Spin N => Real.exp (t * x.val 0)) :=
    (continuous_fst.mul ((EuclideanSpace.proj 0).continuous.comp
      (continuous_subtypeVal.comp continuous_snd))).rexp
  unfold Phi
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := sphereLaw N) hc isCompact_univ

theorem integral_spin (v : SpinSpace N) (t : ℝ) :
    (∫ x : Spin N, Real.exp (t * ⟪x.val, v⟫_ℝ) ∂sphereLaw N) = Phi N (t * ‖v‖) := by
  obtain ⟨e,he⟩ := Laplace.factor v
  rw [Phi_eq, ← Laplace.integral_angular _ e, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hi : ⟪x.val, v⟫_ℝ = ‖v‖ * ⟪e.val, x.val⟫_ℝ := by
    rw [real_inner_comm, ← real_inner_smul_left, ← he]
  simp only [Laplace.angular, ← Real.exp_add, hi]
  congr 1
  ring

theorem Phi_le (N : ℕ+) (x y : ℝ) :
    Phi N x ≤ Real.exp |x - y| * Phi N y := by
  have hi (t : ℝ) : Integrable (fun s : Spin N => Real.exp (t * s.val 0)) (sphereLaw N) :=
    FixedCenter.Large.Charge.integrable_of_continuous _
      (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal)).rexp
  rw [Phi, Phi, ← integral_const_mul]
  refine integral_mono (hi x) ((hi y).const_mul _) fun s => ?_
  have hs : |s.val 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le s.val 0).trans_eq (norm_eq_of_mem_sphere s)
  have ht := (le_abs_self ((x-y)*s.val 0)).trans
    ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) hs))
  simp only [← Real.exp_add, Real.exp_le_exp]
  linarith only [ht]

theorem log_Phi_le (N : ℕ+) (x y : ℝ) :
    Real.log (Phi N x) - Real.log (Phi N y) ≤ |x - y| := by
  have h := Real.log_le_log (Phi_pos N x) (Phi_le N x y)
  rw [Real.log_mul (Real.exp_ne_zero _) (Phi_pos N y).ne', Real.log_exp] at h
  exact sub_le_iff_le_add.mpr h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
