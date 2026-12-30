module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Face

/-! One normalized spin of a row reads the boundary of a box only through the
one arm of the box. At a fixed fraction of the scale the arm times the
critical magnetic unit is bounded, for all rows of the band. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity boxSum_mono boxSum_pos)
open StatisticalMechanics.Susceptibility (boxSum)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (freeCube gibbsAverage)
open Dose (OneArm arm)
open Equator.Rigid (factor)
open Exterior (spin)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {β δ : ℝ}

theorem spin_wall (hβ : 0 ≤ β) {R r : ℕ} (hR : 0 < R) (c : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage β (box (r-1)) (spin ν S p R hR c) σ| ≤
      (probeUnit ν S p (reciprocal R hR)).val * arm β (box (r-1)) 0 := by
  let z := probeUnit ν S p (reciprocal R hR)
  have he : gibbsAverage β (box (r-1)) (spin ν S p R hR c) σ =
      z.val * Infrared.Endpoint.face β r 0 c σ := by
    rw [gibbsAverage]
    change ∫ τ : SpinConfiguration 2, z.val * (τ 0).val c ∂(updateLaw β (box (r-1)) σ).toMeasure = _
    rw [integral_const_mul,Infrared.Endpoint.face,← integral_updateLaw]
    have hh : Construction.Visible.Endpoint.hole r 0 = box (r-1) := by
      ext x
      simp [Construction.Visible.Endpoint.hole]
    rw [hh]
    rfl
  rw [he,abs_mul,abs_of_pos z.property]
  exact mul_le_mul_of_nonneg_left (Infrared.Endpoint.face_bound hβ r 0 c σ) z.property.le

/-- The arm at a fraction of the scale in the unit of the scale. -/
theorem arm_fraction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : OneArm ν) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop, ∀ hR : 0 < R, ∀ r : ℕ, δ * R ≤ r →
      factor ν S p R hR * arm betaChi (box (r-1)) 0 ^ 2 ≤ A^2 := by
  obtain ⟨K,hK,hk⟩ := ha
  obtain ⟨_,U,_,hU,he⟩ := Equator.Rigid.calibration hν hS hp
  have hcal := he (· + 1) (fun _ => Nat.succ_pos _) (tendsto_add_atTop_nat 1)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hcal
  have hm : Tendsto (fun R : ℕ => ⌊δ * R⌋₊ - 1) atTop atTop := by
    refine (tendsto_sub_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  let B := K * (4/δ)^3 * U
  refine ⟨Real.sqrt B,Real.sqrt_pos.mpr (by unfold B; positivity),?_⟩
  filter_upwards [hm.eventually hk,eventually_ge_atTop (n₀+1),
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop (4:ℝ)]
    with R h₁ h₂ h₃ hR r hr
  rw [Real.sq_sqrt (by unfold B; positivity)]
  let m := ⌊δ * (R:ℝ)⌋₊ - 1
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hf : 0 < factor ν S p R hR := pow_pos (probeUnit _ _ _ _).property _
  have hfl : δ * (R:ℝ) < ⌊δ * (R:ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
  have hfl' : (⌊δ * (R:ℝ)⌋₊:ℝ) ≤ δ * R := Nat.floor_le (by positivity)
  have hf₄ : 4 ≤ ⌊δ * (R:ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h₃)
  have hmc : (m:ℝ) = ⌊δ * (R:ℝ)⌋₊ - 1 := by
    unfold m
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hm₀ : δ/4 * R ≤ m := by rw [hmc]; linarith only [hfl,h₃]
  have hmr : m ≤ r - 1 := Nat.sub_le_sub_right (Nat.cast_le.mp (hfl'.trans hr)) 1
  have hmR : m ≤ R := by
    have hq : (m:ℝ) ≤ R := by
      rw [hmc]
      linarith only [hfl',mul_le_of_le_one_left hR'.le hδ']
    exact_mod_cast hq
  have hz : (0 : Site) ∈ box m := mem_box_norm.mpr (by rw [norm_zero]; positivity)
  have hz' : (0 : Site) ∈ box (r-1) := Critical.Cut.box_subset hmr hz
  have hb : (0:ℝ) ≤ betaChi := NonGaussian.Threshold.betaChi_pos.le
  have harm : arm betaChi (box (r-1)) 0 ^ 2 ≤ arm betaChi (box m) 0 ^ 2 :=
    pow_le_pow_left₀ (Dose.arm_nonneg hb hz')
      (Dose.arm_antitone hb (Critical.Cut.box_subset hmr) hz) 2
  have hm' : (0:ℝ) < m := (by positivity : 0 < δ/4 * (R:ℝ)).trans_le hm₀
  have hdens : boxDensity ν m ≤ (4/δ)^3 * boxDensity ν R := by
    have hs : boxSum ν m ≤ boxSum ν R := boxSum_mono hν hmR
    have hs₀ : 0 < boxSum ν R := boxSum_pos hν R
    rw [boxDensity,boxDensity,div_le_iff₀ (by positivity)]
    refine hs.trans ?_
    have hq : (R:ℝ) ≤ 4/δ * m := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      linarith only [hm₀]
    have hq' := pow_le_pow_left₀ hR'.le hq 3
    calc
      _ = boxSum ν R / (R:ℝ)^3 * (R:ℝ)^3 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ boxSum ν R / (R:ℝ)^3 * (4/δ * m)^3 := mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = (4/δ)^3 * (boxSum ν R / (R:ℝ)^3) * (m:ℝ)^3 := by ring
  have hcalR := (hn₀ (R-1) (by omega)).2
  have hRe : R - 1 + 1 = R := by omega
  have hcalR' : factor ν S p R hR * boxDensity ν R ≤ U := by
    simpa only [hRe] using hcalR
  calc
    _ ≤ factor ν S p R hR * (K * ((4/δ)^3 * boxDensity ν R)) :=
      mul_le_mul_of_nonneg_left (harm.trans (h₁.trans (mul_le_mul_of_nonneg_left hdens hK.le))) hf.le
    _ = K * (4/δ)^3 * (factor ν S p R hR * boxDensity ν R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcalR' (by positivity)

theorem spin_factor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : OneArm ν) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop, ∀ hR : 0 < R, ∀ β ∈ Set.Icc 0 betaChi,
      ∀ (c : Fin 2) (r : ℕ), δ * R ≤ r → Factor β (spin ν S p R hR c) r A := by
  obtain ⟨A,hA,h⟩ := arm_fraction hν hS hp ha hδ hδ'
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with R hh hR β hβ c r hr
  have hz : (0 : Site) ∈ box (r-1) := mem_box_norm.mpr (by rw [norm_zero]; positivity)
  have hr₀ : 0 < r := Nat.cast_pos.mp ((by positivity : 0 < δ * (R:ℝ)).trans_le hr)
  have hc : Continuous (spin ν S p R hR c) := by
    unfold spin
    fun_prop
  refine ⟨hr₀,hA.le,hc,fun σ τ he => ?_,?_⟩
  · simp only [spin,he 0 (Critical.Cut.box_subset (Nat.sub_le r 1) hz)]
  have hb (σ) : gibbsAverage β (box (r-1)) (spin ν S p R hR c) σ ^ 2 ≤ A^2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (spin_wall hβ.1 hR c σ) 2).trans ?_
    have hm := Dose.arm_mono hβ.1 hβ.2 hz
    have hn := Dose.arm_nonneg hβ.1 hz
    refine le_trans ?_ (hh hR r hr)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2) (sq_nonneg _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (A^2))
    (.of_forall hb)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
