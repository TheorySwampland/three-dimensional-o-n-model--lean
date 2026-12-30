module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Near
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transported smooth sensor extends by zero at the missing
pole. The reversed path leaves every compact set there, while its
totalized value is the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open scoped ContDiff
open Equator.Quiet.Profile.Insertion (kernel kernel_smooth kernel_zero)
open Equator.Quiet.Sphere (smooth_radius)

theorem length_smooth (t : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : Point 2) (u : ℝ) :
    ContDiff ℝ ∞ (lengthLog t s x u) := by
  have hd : ContDiff ℝ ∞ (D s) :=
    contDiff_const.add (contDiff_const.mul (smooth_radius.div_const _))
  have hl : ContDiff ℝ ∞ (fun w => log (D s w)) := hd.log fun w => (D_pos hs w).ne'
  exact contDiff_const.add (hl.comp ((contDiff_const_smul _).add contDiff_const))

theorem test_path (q : Point 2) (u : ℝ) {v : Point 2 → ℝ} (hv : ContDiff ℝ ∞ v)
    (h₀ : v 0 = 0) {R : ℝ} (hb : ∀ y, v y ≠ 0 → ‖y‖ ≤ R) :
    ContDiff ℝ ∞ (fun y => v (path q y u)) := by
  have hd : ContDiff ℝ ∞ (fun y => denominator q y u) := by
    simp only [denominator, quadratic_dot, dotProduct]
    fun_prop
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases he : denominator q y u = 0
  · have hy : y ≠ 0 := by
      intro hy
      simp [hy, denominator, quadratic, radius] at he
    have hq : 0 < quadratic y := div_pos (pow_pos (Stress.Geometry.radius_pos hy) 2) (by norm_num)
    have ha : Continuous quadratic := smooth_radius.continuous.div_const _
    have hl : ∀ᶠ p in 𝓝 y, R^2 * denominator q p u < quadratic p :=
      (continuous_const.mul hd.continuous).continuousAt.eventually_lt ha.continuousAt
        (by simpa only [Pi.mul_apply, he, mul_zero] using hq)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hl] with p hp
    rcases (denominator_nonneg q p u).eq_or_lt with hp' | hp'
    · rw [path, ← hp', inv_zero, zero_smul, h₀]
    by_contra hn
    have hh := (quadratic_norm _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb _ hn) 2)
    rw [quadratic_path, div_le_iff₀ hp'] at hh
    exact hp.not_ge hh
  have hh : ContDiff ℝ ∞ (fun p => p + (u * quadratic p) • q) :=
    contDiff_id.add ((contDiff_const.mul (smooth_radius.div_const _)).smul contDiff_const)
  exact hv.contDiffAt.comp y ((hd.contDiffAt.inv he).smul hh.contDiffAt)

theorem direction_smooth (t s : ℝ) (x : Point 2) (u : ℝ) {h : ℝ}
    (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) : ContDiff ℝ ∞ (direction t s h x u) := by
  let q := atPoint s x
  have hv : ContDiff ℝ ∞ (Diagonal.probe h q) :=
    (kernel_smooth h).comp (contDiff_id.sub contDiff_const)
  have h₀ : Diagonal.probe h q 0 = 0 := by
    rw [Diagonal.probe, zero_sub, kernel_zero hh (by rwa [norm_neg])]
  have hb (y : Point 2) (hy : Diagonal.probe h q y ≠ 0) : ‖y‖ ≤ ‖q‖ + h := by
    have hu : ‖y-q‖ < h := lt_of_not_ge fun he => hy (kernel_zero hh he)
    rw [norm_sub_rev] at hu
    exact (norm_le_norm_add_norm_sub q y).trans (add_le_add le_rfl hu.le)
  exact (test_path q (-u) hv h₀ hb).comp (contDiff_const_smul _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
