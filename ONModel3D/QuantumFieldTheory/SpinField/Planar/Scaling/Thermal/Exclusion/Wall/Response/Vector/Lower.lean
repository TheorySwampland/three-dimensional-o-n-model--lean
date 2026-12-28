module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold

/-! A spin at the origin probes the opposite direction of the
annulus estimate. Its reflected moment gives the lower bound at
the outer radius and the one-arm estimate gives the upper bound
at the inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Ring.Patch (oneRoot fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left mergedPos center_norm)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {l m N : ℕ} {H : ℝ}


open Critical.Drop (axial)
open Stress.Fixed (prediction IsScalarProbe coordinate_bounded)
open Stress.Fixed.Shell (mirror mirror_le_prediction_bounded)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Prediction (Pin)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}

theorem mirror_spin (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i : Fin 2) :
    mirror ν (fun σ => (σ 0).val i) (10*s) = Real.sqrt (axial ν (20*s) / 2) := by
  have he : axisReflection 2 (2*(↑(10*s : ℕ) : ℤ)) (0 : Site) =
      Pi.single 2 (↑(20*s : ℕ) : ℤ) := by
    funext j
    by_cases hj : j = 2
    · subst j
      simp only [axisReflection, Function.update_self, Pi.zero_apply, sub_zero, Pi.single_eq_same]
      omega
    simp [axisReflection, hj]
  have hr : Critical.Drop.Regular ν := by
    rw [StatisticalMechanics.free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact free_regular ⟨betaChi_pos,le_rfl⟩
  unfold mirror
  simp only [Function.comp_apply, he]
  apply congrArg Real.sqrt
  simpa only [sub_zero, hr.axial_eq, show ((2 : ℕ+) : ℝ) = 2 by norm_num] using
    hr.symmetric.coordinate_pair hr.reflection.stationary i 0 (Pi.single 2 (↑(20*s : ℕ) : ℤ))

theorem axial_lower (hν : IsFreeBoundaryState betaChi ν) (hw : Wire.Input) :
    ∃ c > (0:ℝ), ∀ s : ℕ, 1 ≤ s →
      c * magnet ν s ≤ Real.sqrt (axial ν (20*s) / 2) := by
  have hc := hw.pos
  have hK := hw.bound
  let A := hw.K^2 * (21^3 * 7^3)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨Real.sqrt (hw.c / (2*A)),by positivity, fun s hs => ?_⟩
  have hb : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  have hu := (hw.sum ⟨half_le_self betaChi_pos.le, le_rfl⟩ hs).trans
    (mul_le_mul_of_nonneg_left (Wire.sum_le hb hs) (sq_nonneg _))
  rw [m_betaChi,mul_zero,Real.exp_zero,mul_one,Weak.weight_eq hb hs,level_eq hν] at hu
  rw [← StatisticalMechanics.free_unique hν (XY.freeState_free betaChi_pos.le)] at hu
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_le_div_iff₀
    (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)^6 by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 by norm_num)).trans_eq ?_)
  · exact le_of_eq (by ring)
  · unfold A
    ring

theorem spin_prediction_lower (hν : IsFreeBoundaryState betaChi ν)
    (hw : Wire.Input) (hC : 0 < C) (hp : Pin C) :
    ∃ c > (0:ℝ), ∀ s : ℕ, 1 ≤ s → ∀ i : Fin 2,
      c * magnet ν s ≤ prediction (fun σ => (σ 0).val i) s := by
  obtain ⟨c,hc,ha⟩ := axial_lower hν hw
  refine ⟨c/C,by positivity,fun s hs i => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm _ C]
  refine (ha s hs).trans ?_
  rw [← mirror_spin hν s i]
  apply mirror_le_prediction_bounded hν hs hC (hp s hs) (coordinate_bounded 0 i) _ (by omega)
  intro σ τ e
  exact congrArg (fun x : Spin 2 => x.val i) (e 0 (mem_box_norm.mpr (by simp)))

theorem spin_prediction_upper (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hp : Pin C) :
    ∃ B > (0:ℝ), ∀ s : ℕ, 1 ≤ s → ∀ i : Fin 2,
      prediction (fun σ => (σ 0).val i) s ≤ B * magnet ν s := by
  let f (j : Fin 5 × Fin 2) :=
    prediction (fun σ => (σ 0).val j.2) j.1.val / magnet ν j.1.val
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  refine ⟨max B (32*C),lt_max_of_lt_right (by positivity),fun s hs i => ?_⟩
  rcases lt_or_ge s 5 with h | h
  · apply (div_le_iff₀ (magnet_pos hν hs)).mp
    exact (hB (Set.mem_range_self (f := f) (⟨s,h⟩,i))).trans (le_max_left ..)
  refine (Stress.Fixed.Shell.Arm.single_prediction s i).trans ?_
  have hk : 0 < s/5 := by omega
  exact (Stress.Fixed.Shell.Arm.estimate hν (hp (s/5) hk) hC hk
    (by omega : 5*(s/5) ≤ s) (by omega)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (magnet_pos hν hs).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
