module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Heat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite conjugate heat on labels is upper triangular in the radial
energy. Each diagonal block is a power of the dilation factor. -/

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

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

theorem bend_part_scale (hx : x ∈ layer T d) (e : ℝ) (ht : 0 ≤ t) (hr : r ∈ Ioc (0:ℝ) 1) :
    part T e (bend J l p t x) =
      (r^(e-d)/(1+t*(1-r))^e) • part T e (bend J l p (r*t/(1+t*(1-r))) x) := by
  have hz : 0 < 1+t*(1-r) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (sub_nonneg.mpr hr.2))
  have he := congrArg (part T e) (bend_radial hh ht hr x)
  rw [layer_power hh hx hr, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, part_radial hh hs (radius_valid hr ht),
    Real.div_rpow hr.1.le hz.le] at he
  rw [Real.rpow_sub hr.1, div_right_comm, div_eq_inv_mul, mul_smul, ← he,
    inv_smul_smul₀ (Real.rpow_pos_of_pos hr.1 d).ne']

private theorem bend_part_limit (hx : x ∈ layer T d) (he : d ≤ e) (ht : 0 < t) :
    part T e (bend J l p t x) = ((0:ℝ)^(e-d)/(1+t)^e) • part T e x := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun r : ℝ => 1+t*(1-r)) (𝓝[>] 0) (𝓝 (1+t)) := by
    simpa only [sub_zero, mul_one] using (((hr.const_sub 1).const_mul t).const_add 1)
  have ht' : Tendsto (fun r : ℝ => r*t/(1+t*(1-r))) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_mul, zero_div] using! (hr.mul_const t).div hz (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r hr
    exact div_pos (mul_pos hr.1 ht)
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.le (sub_nonneg.mpr hr.2.le)))
  have ha := (hr.rpow_const (Or.inr (sub_nonneg.mpr he))).div
    (hz.rpow_const (p := e) (Or.inl (by positivity))) (by positivity)
  have hb := ((part T e).continuous.tendsto _).comp ((bend_strong hh x).comp ht')
  refine tendsto_nhds_unique (f := fun _ : ℝ => part T e (bend J l p t x))
    (tendsto_const_nhds (f := 𝓝[>] (0:ℝ))) ((ha.smul hb).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r hr
  exact (bend_part_scale hh hs hx e ht.le ⟨hr.1,hr.2.le⟩).symm

theorem bend_part_above (hx : x ∈ layer T d) (he : d < e) (ht : 0 ≤ t) :
    part T e (bend J l p t x) = 0 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [bend_zero hh, part_other hs.symmetric hx he.ne']
  rw [bend_part_limit hh hs hx he.le ht, Real.zero_rpow (sub_pos.mpr he).ne',
    zero_div, zero_smul]

theorem bend_part_self (hx : x ∈ layer T d) (ht : 0 ≤ t) :
    part T d (bend J l p t x) = (1+t)^(-d) • x := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [bend_zero hh, part_self hx, add_zero, Real.one_rpow, one_smul]
  rw [bend_part_limit hh hs hx le_rfl ht, sub_self, Real.rpow_zero,
    one_div, Real.rpow_neg (by positivity), part_self hx]

theorem bend_part_reduce (hx : x ∈ layer T d) (e : ℝ) (ha : 0 < a) (hat : a ≤ t) :
    part T e (bend J l p a x) =
      ((a*(1+t)/(t*(1+a)))^(d-e)*((1+t)/(1+a))^e) • part T e (bend J l p t x) := by
  have ht := ha.trans_le hat
  let r := a*(1+t)/(t*(1+a))
  have hr : r ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold r; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hz : 1+t*(1-r) = (1+t)/(1+a) := by
    unfold r
    field_simp
    ring
  have he := bend_part_scale hh hs hx e ht.le hr
  rw [hz, show r*t/((1+t)/(1+a))=a by unfold r; field_simp] at he
  change part T e (bend J l p a x) =
    (r^(d-e)*((1+t)/(1+a))^e) • part T e (bend J l p t x)
  rw [he, smul_smul, mul_assoc, mul_div_cancel₀ _ (by positivity),
    ← Real.rpow_add hr.1, show d-e+(e-d)=0 by ring, Real.rpow_zero, one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
