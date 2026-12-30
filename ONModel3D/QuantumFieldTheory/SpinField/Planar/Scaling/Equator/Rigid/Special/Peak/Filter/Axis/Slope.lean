module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Smooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative of finite conjugate heat on an energy layer
has exactly a diagonal part and a lowering part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

theorem one_slope (d : ℝ) :
    Tendsto (fun t : ℝ => ((1+t)^d-1)/t) (𝓝[>] 0) (𝓝 d) := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_add 1).rpow_const
    (p := d) (Or.inl (by norm_num))).tendsto_slope_zero_right
  simpa only [zero_add, add_zero, Real.one_rpow, one_mul, mul_one, smul_eq_mul,
    div_eq_inv_mul] using h

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

private theorem bend_slope_off (hx : x ∈ layer T d) (hf : e ≠ d-1)
    (hy : Tendsto (fun t : ℝ => t⁻¹ • part T e (bend J l p t x)) (𝓝[>] 0)
      (𝓝 (part T e y))) : part T e y = 0 := by
  let r : ℝ := 1/2
  have hr : r ∈ Ioc (0:ℝ) 1 := by norm_num [r]
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun t : ℝ => 1+t*(1-r)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_mul, add_zero] using (h₀.mul_const (1-r)).const_add 1
  have hpos (t : ℝ) (ht : 0 < t) : 0 < 1+t*(1-r) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.le (sub_nonneg.mpr hr.2))
  have hq : Tendsto (fun t : ℝ => r*t/(1+t*(1-r))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero, zero_div] using! (h₀.const_mul r).div hz one_ne_zero
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_pos (mul_pos hr.1 ht) (hpos t ht)
  have hc : Tendsto (fun t : ℝ => (r^(e-d)/(1+t*(1-r))^e)*(r/(1+t*(1-r))))
      (𝓝[>] 0) (𝓝 (r^(e-d)*r)) := by
    simpa only [Real.one_rpow, div_one] using!
      ((tendsto_const_nhds (x := r^(e-d))).div
        (hz.rpow_const (p := e) (Or.inl one_ne_zero)) (by simp)).mul
        ((tendsto_const_nhds (x := r)).div hz one_ne_zero)
  have hu : part T e y = (r^(e-d)*r) • part T e y := by
    refine tendsto_nhds_unique hy ((hc.smul (hy.comp hq)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    have hr₀ := hr.1
    have hz₀ := hpos t ht₀
    dsimp only [Function.comp_apply]
    rw [bend_part_scale hh hs hx e ht₀.le hr, smul_smul, smul_smul]
    congr 1
    field_simp
  by_contra hn
  have hv : r^(e-d)*r = 1 := smul_left_injective ℝ hn (hu.symm.trans (one_smul ℝ _).symm)
  have hw : r^(e-d+1) = r^(0:ℝ) := by
    rw [Real.rpow_add hr.1, Real.rpow_one, Real.rpow_zero, hv]
  exact hf (by linarith [(Real.rpow_right_inj hr.1 (by norm_num [r])).mp hw])

theorem bend_slope (hx : x ∈ layer T d) :
    Tendsto (fun t : ℝ => t⁻¹ • (bend J l p t x - x)) (𝓝[>] 0)
      (𝓝 (lower J l p d x - d • x)) := by
  obtain ⟨y,hy⟩ := bend_slope_exists hh hs hx
  suffices h : y = lower J l p d x - d • x by rwa [← h]
  refine hs.eq_of_part fun e => ?_
  have hv : Tendsto (fun t : ℝ => t⁻¹ • (part T e (bend J l p t x) - part T e x))
      (𝓝[>] 0) (𝓝 (part T e y)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.map_smul_of_tower, map_sub] using
      ((part T e).continuous.tendsto _).comp hy
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
  by_cases he : e = d
  · subst e
    rw [part_other hs.symmetric (lower_mem d x) (by linarith), part_self hx,
      zero_sub, ← neg_smul]
    refine tendsto_nhds_unique hv (((one_slope (-d)).smul_const x).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [bend_part_self hh hs hx (le_of_lt ht), part_self hx, div_eq_inv_mul, mul_smul,
      sub_smul, one_smul]
  rw [part_other hs.symmetric hx he, smul_zero, sub_zero]
  simp only [part_other hs.symmetric hx he, sub_zero] at hv
  by_cases hf : e = d-1
  · subst e
    rw [part_self (lower_mem d x)]
    have hc : Tendsto (fun t : ℝ => (1+t)^(-d)) (𝓝[>] 0) (𝓝 1) := by
      have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h₀.const_add 1).rpow_const (p := -d) (Or.inl (by norm_num))
    have hl := hc.smul_const (lower J l p d x)
    rw [one_smul] at hl
    refine tendsto_nhds_unique hv (hl.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
    exact (bend_adjacent hh hs hx ⟨ht.1,ht.2.le⟩).symm
  rw [part_other hs.symmetric (lower_mem d x) hf, bend_slope_off hh hs hx hf hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
