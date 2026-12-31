module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Physical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The two magnetic powers cancel in the reference ratio and
the cubic scalar power cancels the Jacobian. Thus the change in
the local magnetic calibration requires only dilation covariance
of separated words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Mixed (Table)
open Axis.Purity.Insert (Grid)
open Equator.Quiet.Profile (bump)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable}
    (A : Table u ν t X) {s d h R b : ℝ} {x : Point 2}

def dilation (s : ℝ) (x : Point 2) := exp s • x

theorem leg_scale (s b : ℝ) : dilation s (leg 0 b) = leg s b := by
  funext i
  by_cases hi : i = 0
  · subst i
    rw [dilation, Pi.smul_apply, smul_eq_mul, leg, leg, Pi.single_eq_same, Pi.single_eq_same,
      ← exp_add, ← add_sub_assoc, add_zero]
  simp only [dilation, Pi.smul_apply, leg, Pi.single_eq_of_ne hi, smul_zero]

theorem cut_scale {c : ℝ} (hc : 0 < c) (r : ℝ) (x : Point 2) :
    cut (c*r) (c • x) = cut r x := by
  rw [cut, cut, Stress.Geometry.radius_smul hc.le, mul_pow, mul_pow,
    mul_left_comm (4:ℝ), mul_div_mul_left _ _ (pow_pos hc 2).ne']

structure Calibrates (d s : ℝ) : Prop where
  two_point : ∀ {z : Config 2 2}, Function.Injective z →
    A.H _ two z = (exp s ^ d)^2 * A.H _ two (dilation s ∘ z)
  three_point : ∀ {z : Config 2 3}, Function.Injective z →
    A.H _ three z = (exp s ^ d)^2 * (exp s)^3 * A.H _ three (dilation s ∘ z)

theorem calibrates {hν : IsFreeBoundaryState betaChi ν} (g : Grid hν u t)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) (hs : Mixed.Single A (Equator.Law.dimension g.p g.Q))
    (s : ℝ) : Calibrates A (Equator.Law.dimension g.p g.Q) s := by
  let k : Fin 2 → Fin 2 := fun _ => 0
  constructor
  · intro z hz
    have he : two = some ∘ k := by funext i; fin_cases i <;> rfl
    rw [he]
    exact A.magnetic_scale g hP k hz (exp_pos s)
  intro z hz
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have he : three ∘ p = Mixed.fields k := by
    funext i
    fin_cases i <;> rfl
  have hhi : Function.Injective (dilation s ∘ z) :=
    (smul_right_injective (Point 2) (exp_pos s).ne').comp hz
  rw [← A.permute g.tends three hz p, ← A.permute g.tends three hhi p, he, mul_comm _ ((exp s)^3)]
  exact hs k (hz.comp p.injective) _ (exp_pos s)

variable (hc : Calibrates A d s)
include hc

theorem denominator_scale (b : ℝ) :
    denominator A 0 b = (exp s ^ d)^2 * denominator A s b := by
  have ha : Function.Injective (![0,leg 0 b] : Config 2 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [leg_ne, Ne.symm (leg_ne 0 b)] at hij ⊢
  have he : dilation s ∘ (![0,leg 0 b] : Config 2 2) = ![0,leg s b] := by
    funext i
    fin_cases i
    · exact smul_zero _
    exact leg_scale s b
  unfold denominator
  rw [hc.two_point ha, he]

theorem kernel_scale (hx : x ≠ 0) (hy : x ≠ leg 0 b) :
    kernel A 0 b x = (exp s)^3 * kernel A s b (dilation s x) := by
  have ha : Function.Injective (![0,leg 0 b,x] : Config 2 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [leg_ne, Ne.symm (leg_ne 0 b), hx, Ne.symm hx, hy, Ne.symm hy] at hij ⊢
  have he : dilation s ∘ (![0,leg 0 b,x] : Config 2 3) = ![0,leg s b,dilation s x] := by
    funext i
    fin_cases i
    · exact smul_zero _
    · exact leg_scale s b
    rfl
  have hp := Real.rpow_pos_of_pos (exp_pos s) d
  rw [kernel, kernel, hc.three_point ha, he, denominator_scale A hc,
    mul_assoc, mul_div_mul_left _ _ (pow_pos hp 2).ne', mul_div_assoc]

theorem integrand_scale (hh : 0 < h) (hr : 4*h < exp (0-1)) (hb : |b| ≤ 1)
    (R : ℝ) (x : Point 2) :
    integrand A R h 0 b x = (exp s)^3 *
      integrand A (exp s*R) (exp s*h) s b (exp s • x) := by
  have hg : gates (exp s*h) (leg s b) (exp s • x) = gates h (leg 0 b) x := by
    rw [gates, gates, ← leg_scale s b, dilation, ← smul_sub, cut_scale (exp_pos _),
      cut_scale (exp_pos _)]
  rw [integrand, integrand, hg, cut_scale (exp_pos _)]
  by_cases he : x = 0 ∨ x = leg 0 b
  · rw [gates_zero hh (leg_separated hb hr) he]
    simp
  rw [not_or] at he
  rw [kernel_scale A hc he.1 he.2, dilation, mul_left_comm]

theorem local_scale (hh : 0 < h) (hr : 4*h < exp (0-1)) (hb : |b| ≤ 1) (R : ℝ) :
    localValue A (exp s*R) (exp s*h) s b = localValue A R h 0 b := by
  let f := integrand A (exp s*R) (exp s*h) s b
  have he : (∫ x, f x) = (exp s)^3 * ∫ x, f (exp s • x) := by
    have hh' := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Point 2))
      (fun x => f (exp s • x)) (exp_pos s).le
    simpa only [smul_inv_smul₀ (exp_pos s).ne', show Module.finrank ℝ (Point 2) = 3 by simp [Point],
      smul_eq_mul] using hh'
  rw [localValue, localValue, he, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (integrand_scale A hc hh hr hb R x).symm)

theorem average_scale (hh : 0 < h) (hr : 4*h < exp (0-1)) (R : ℝ) :
    average A (exp s*R) (exp s*h) s = average A R h 0 := by
  rw [average_eq, average_eq]
  refine congrArg (· / 2) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
  rw [local_scale A hc hh hr (abs_le.mpr hb)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
