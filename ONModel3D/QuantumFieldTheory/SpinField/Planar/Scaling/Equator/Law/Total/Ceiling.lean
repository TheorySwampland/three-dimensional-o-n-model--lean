module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Transport

/-! A bounded angular table controls the whole positive-time
deficit. At a fixed finite horizon let the arm shrink first, so that
both the lattice tolerance and the angular error disappear. The
resulting constant is independent of the horizon and the field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set Critical NonGaussian Orbit Potential
open Selection.Speed (spacing)
open Equator.Window (table)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {P : FieldLaw 2} {δ : FieldLaw 2 → ℝ}
  {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x y : Ω → ℝ} {R : ℝ} {F : ℝ × ℝ → ℝ} {z c C D : ℝ}

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (H : Secant ν S p δ)
    (hlat : H.lattice = sample L X) (hx : Measurable x)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Equator.Window.Pulse.Average L X G ρ x y) (hs : Equator.Window.Secant F G z c C)
    (hd : ∀ᶠ k in atTop, ∀ᶠ s in atTop, |table F z k s| ≤ D)
    (hP : P ∈ clusterLaws ν S p) (N n : ℕ) :
    (∫ u in Ioc (0 : ℝ) N, H.field n (timeAct p u P)) ≤ (D + D) / (Real.pi / 2) := by
  obtain ⟨t, ht, hl⟩ := ((probe_trajectory hν hS hp).mem P).mp hP
  have hx' : ∀ᵐ r ∂ρ, |x r| ≤ R := hxy.mono fun _ h => h.1
  obtain ⟨w, hw⟩ := hx'.exists
  have hR := (abs_nonneg _).trans hw
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hj : 0 - R ≤ (N : ℝ) + R := by linarith
  let e (k : ℕ) := Real.exp (-(1 / 2) * k)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hlim : Tendsto (fun k => D + D + ((N : ℝ) + R - (0 - R)) *
      (Real.pi / 2 * (2 * (|H.loss k| + e k)) + C * e k)) atTop (𝓝 (D + D)) := by
    have h := (((H.small.abs.add he).const_mul 2).const_mul (Real.pi / 2)).add (he.const_mul C)
    simpa only [abs_zero, add_zero, mul_zero] using
      (h.const_mul ((N : ℝ) + R - (0 - R))).const_add (D + D)
  have hlow := average_positive hν hS hp H ht hl hlat hx hxy ha (0 - R) ((N : ℝ) + R)
    (e := e) (fun _ => Real.exp_pos _)
  apply (le_div_iff₀' (half_pos Real.pi_pos)).mpr
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n, hlow, hd] with k hnk hk hceil
  obtain ⟨i, hi, h₁, h₂⟩ := (hk.and
    (((tendsto_atTop_add_const_right atTop (0 - R) ht).eventually hceil).and
      ((tendsto_atTop_add_const_right atTop ((N : ℝ) + R) ht).eventually hceil))).exists
  have hcont := continuous_positive hν hS hp H hP k
  have hcmp : (∫ u in Ioc (0 : ℝ) N, H.field n (timeAct p u P)) ≤
      ∫ u in (0 : ℝ)..N, positive H P k u := by
    have hf := (H.continuous_field hν hS hp n).comp_continuous
      (continuous_timeAct hν hS hp hP) (timeAct_mem hν hS hp hP)
    rw [intervalIntegral.integral_of_le hN]
    exact setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun u _ => (H.order _ (timeAct_mem hν hS hp hP u) hnk).trans (le_max_left _ _))
  have hv := hcmp.trans (integral_le_shifted hx hx' hcont (fun _ => le_max_right _ _) hN)
  refine (mul_le_mul_of_nonneg_left hv (half_pos Real.pi_pos).le).trans
    ((integrated_sharp hs hj le_rfl (continuous_shifted hx hx' hcont) hi).trans ?_)
  exact add_le_add (by linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]) le_rfl

theorem remaining_of_ceiling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (H : Secant ν S p δ)
    (hlat : H.lattice = sample L X) (hx : Measurable x)
    (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Equator.Window.Pulse.Average L X G ρ x y) (hs : Equator.Window.Secant F G z c C)
    (hd : ∀ᶠ k in atTop, ∀ᶠ s in atTop, |table F z k s| ≤ D)
    (hP : P ∈ clusterLaws ν S p) :
    remaining (timeAct p) (slope H.field) P ≤ ENNReal.ofReal ((D + D) / (Real.pi / 2)) :=
  remaining_le hν hS hp H hP fun N => Eventually.frequently <|
    Eventually.of_forall (arm_bound hν hS hp H hlat hx hxy ha hs hd hP N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
