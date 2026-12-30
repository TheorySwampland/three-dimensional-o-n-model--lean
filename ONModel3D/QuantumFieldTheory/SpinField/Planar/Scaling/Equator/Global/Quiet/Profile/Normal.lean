module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Limits of the normalized lattice field. Along a sequence of lengths
whose law in the probe unit tends to a homogeneous cluster, the field in
the smooth unit tends to that cluster with unit two-point function, and
the source strength tends to the conformal power, uniformly on compact
sets of chords. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open NonGaussian.Threshold (axial)
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {Δ : ℝ} {t : ℕ → ℝ}

theorem bump_centre : ∫ v, bump v * v = 0 := by
  have h := integral_neg_eq_self (fun v => bump v * v) (volume : Measure ℝ)
  simp only [bump_even,mul_neg,integral_neg] at h
  linarith only [h]

/-- The logarithm of the unit is Lipschitz, uniformly in the length. -/
theorem smooth_lipschitz (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, |smooth ν bump a - smooth ν bump b| ≤ C*|a-b| := by
  obtain ⟨C,hC,h⟩ := smooth_zero hν
  let D := C*(∫ v, |deriv bump v|) + 1
  have hD : 0 ≤ C*∫ v, |deriv bump v| := mul_nonneg hC.le (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨D,by dsimp only [D]; linarith only [hD],fun a b => ?_⟩
  have hb := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := smooth ν bump) (f' := smooth ν (deriv bump)) (C := D)
    (fun x _ => (smooth_deriv hν bump_smooth bump_compact x).hasDerivWithinAt)
    (fun x _ => (h (bump_smooth.continuous_deriv (by simp)) bump_compact.deriv
      (fun _ => bump_deriv_support) bump_deriv_zero x).trans (le_add_of_nonneg_right zero_le_one))
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs] using hb

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
include hν hS hp

theorem bump_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P)) (a : ℝ) :
    Tendsto (fun i => smooth ν bump (t i + a) - level ν (t i)) atTop (𝓝 (-(2*Δ*a))) := by
  obtain ⟨C,hC,h⟩ := level_near hν
  have hb := bump_smooth.continuous
  have hi : Integrable bump := hb.integrable_of_hasCompactSupport bump_compact
  have hiv : Integrable fun v => bump v * v :=
    (hb.mul continuous_id).integrable_of_hasCompactSupport bump_compact.mul_right
  have he (i : ℕ) : smooth ν bump (t i + a) - level ν (t i) =
      ∫ v, bump v * (level ν (t i-(v-a)) - level ν (t i)) := by
    simp_rw [mul_sub,sub_sub_eq_add_sub]
    rw [integral_sub (smooth_integrable hν hb bump_compact (t i+a)) (hi.mul_const _),
      integral_mul_const,bump_integral,one_mul]
    rfl
  have hv : -(2*Δ*a) = ∫ v, bump v * (2*Δ*(v-a)) := by
    have hf (v : ℝ) : bump v * (2*Δ*(v-a)) = 2*Δ*(bump v * v) - bump v*(2*Δ*a) := by ring
    simp_rw [hf]
    rw [integral_sub (hiv.const_mul _) (hi.mul_const _),integral_const_mul,integral_mul_const,
      bump_centre,bump_integral]
    ring
  simp_rw [he]
  rw [hv]
  refine tendsto_integral_of_dominated_convergence (fun v => (C+3/2*(1+|a|))*bump v) (fun i => ?_)
    (hi.const_mul _) (fun i => .of_forall fun v => ?_)
    (.of_forall fun v => (level_limit hν hS hp hP hs ht hl (v-a)).const_mul _)
  · exact hb.aestronglyMeasurable.mul (((measurable_level ν).comp
      (measurable_const.sub (measurable_id.sub_const a))).sub_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bump_nonneg v),mul_comm]
    rcases le_or_gt |v| 1 with hv | hv
    · refine mul_le_mul_of_nonneg_right ?_ (bump_nonneg v)
      have hx := h (t i) (-(v-a))
      rw [abs_neg,← sub_eq_add_neg] at hx
      linarith only [hx,hv,abs_sub v a]
    · rw [bump_support hv,mul_zero,mul_zero]

theorem amp_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P)) :
    Tendsto (fun i => (amp ν (t i))⁻¹/(probeUnit ν S p (mesh (width (t i)))).val) atTop
      (𝓝 (√(Rigid.line P 1))⁻¹) := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hP
  have hn (i : ℕ) : 0 < width (t i) := width_pos _
  have hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (width (t i)) (hn i)))
      atTop (𝓝 P) := hl.congr fun i => by rw [Sphere.Barrier.integer_eq (hn i)]
  have h₁ := Rigid.tendsto_axial hν hS hp hn (width_grows ht) hl' one_pos
    (m := fun i => width (t i)) (tendsto_const_nhds.congr fun i =>
      (div_self (Nat.cast_ne_zero.mpr (hn i).ne')).symm)
  have h₂ := (Real.continuous_exp.tendsto _).comp (bump_limit hν hS hp hP hs ht hl 0)
  simp only [mul_zero,neg_zero,exp_zero,add_zero,Function.comp_def] at h₂
  have h₃ := ((h₁.div_const 2).mul h₂).sqrt.inv₀ (by
    rw [mul_one,mul_div_cancel_left₀ _ two_ne_zero]; exact (sqrt_pos.mpr hu).ne')
  rw [mul_one,mul_div_cancel_left₀ _ two_ne_zero] at h₃
  refine h₃.congr fun i => ?_
  have hx : 0 < axial ν (width (t i)) := by
    obtain ⟨a,ha,h⟩ := hg.anchor
    exact (mul_pos ha (div_pos (Threshold.boxSum_pos hν _) (by have := hn i; positivity))).trans_le
      (h _ (hn i))
  have hz := (probeUnit ν S p (reciprocal (width (t i)) (hn i))).property
  have ha := amp_pos ν (t i)
  have hsq : amp ν (t i)^2 = exp (smooth ν bump (t i)) := by
    rw [amp,← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hf : Rigid.factor ν S p (width (t i)) (hn i) * axial ν (width (t i))/2 *
      exp (smooth ν bump (t i) - level ν (t i)) =
      ((probeUnit ν S p (reciprocal (width (t i)) (hn i))).val*amp ν (t i))^2 := by
    rw [exp_sub,← hsq,level,exp_log (by positivity),Rigid.factor,mul_pow]
    field_simp
  rw [hf,sqrt_sq (mul_nonneg hz.le ha.le),Sphere.Barrier.integer_eq (hn i),mul_inv,div_eq_mul_inv,mul_comm]

/-- The lattice field in the smooth unit has the normalized cluster as its limit. -/
theorem actual_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P)) :
    HasFieldLimit atTop (fun i => actual ν S (t i)) (Rigid.normalizedLaw P) := by
  have hv : Vanishing (fun i => mesh (width (t i))) :=
    Stress.Fixed.Construction.Response.mesh_vanishing.comp (width_grows ht)
  have h := fieldLimit_map_smul (Selection.probe_limit_of_tendsto hν hS hp hv hl)
    (amp_limit hν hS hp hP hs ht hl)
  exact cast (congrArg (fun M => HasFieldLimit atTop M (Rigid.normalizedLaw P)) (funext fun i =>
    (law_change ν hS (probeUnit ν S p) (fieldUnit ν (t i)) (mesh (width (t i)))).symm)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
