module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An eigenvector of the radial contraction at one radius is an
eigenvector at every radius, with the corresponding power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Conjugation E}
    {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E}

namespace Heats

variable (h : Heats J l p)
include h

/-- The contraction tends to the identity at the unit radius. -/
theorem radial_strong (x : E) : Tendsto (fun r => radial J l p r x) (𝓝[<] 1) (𝓝 x) := by
  let q (r : ℝ) := (1 - r) / (1 + r)
  let d (r : ℝ) := log ((1 + r) ^ 2 / (4 * r))
  have hq : Tendsto q (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt q 1 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have he := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [show q 1 = 0 by simp [q]] at he
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
      exact div_pos (by linarith [hr.2]) (by linarith [hr.1])
  have hd : Tendsto d (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt d 1 := by
      refine ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
        (by norm_num)
    have he := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [show d 1 = 0 by norm_num [d]] at he
  have h₁ := ((h.strong x).comp hq).sub_const x
  have h₂ := (((h.dilation x).tendsto 0).comp hd).sub_const x
  have h₃ := (J.act.continuous.tendsto _).comp ((h.strong (J.act x)).comp hq) |>.sub_const x
  rw [sub_self] at h₁
  rw [l.zero, show (1 : Motion E) x = x from rfl, sub_self] at h₂
  rw [J.twice, sub_self] at h₃
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [norm_zero, add_zero] using (h₁.norm.add h₂.norm).add h₃.norm))
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  have hn : 0 ≤ q r := div_nonneg (by linarith [hr.2]) (by linarith [hr.1])
  have hc (y : E) : ‖J.push (p (q r)) y‖ ≤ ‖y‖ := by
    rw [J.push_apply, J.act.norm_map]
    exact (h.contract _ hn _).trans_eq (J.act.norm_map y)
  have he : radial J l p r x - x = J.push (p (q r)) (l (d r) (p (q r) x - x)) +
      J.push (p (q r)) (l (d r) x - x) + (J.push (p (q r)) x - x) := by
    rw [radial_apply, map_sub, map_sub, map_sub]
    abel
  rw [he]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ (hc _)) le_rfl)
  exact (hc _).trans_eq ((l _).norm_map _)

private theorem root {r c : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hc : 0 < c) {x : E}
    (hx : radial J l p (r * r) x = (c * c : ℝ) • x) : radial J l p r x = c • x := by
  rw [← h.radial_mul hr hr] at hx
  rw [← sub_eq_zero]
  by_contra hn
  have hy : radial J l p r (radial J l p r x - c • x) = (-c) • (radial J l p r x - c • x) := by
    rw [map_sub, hx, ContinuousLinearMap.map_smul_of_tower]
    module
  have hp := h.radial_positive hr hn
  rw [hy, ← Complex.coe_smul (-c), inner_smul_right, inner_self_eq_norm_sq_to_K,
    Complex.re_ofReal_mul] at hp
  have he : ((‖radial J l p r x - c • x‖ : ℂ) ^ 2).re = ‖radial J l p r x - c • x‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have := mul_nonneg hc.le (sq_nonneg ‖radial J l p r x - c • x‖)
  change 0 < -c * ((‖radial J l p r x - c • x‖ : ℂ) ^ 2).re at hp
  rw [he] at hp
  linarith

theorem radial_one (x : E) : radial J l p 1 x = x := by
  have hm : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos, le_rfl⟩
  have he := h.radial_mul hm hm x
  rw [one_mul] at he
  exact sub_eq_zero.mp (h.radial_injective hm (x := radial J l p 1 x - x) (by
    rw [map_sub, he, sub_self]))

/-- Every radius acts on an eigenvector by a power. -/
theorem radial_power {e : ℝ} {x : E} (hx : radial J l p (exp (-1)) x = exp (-e) • x)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) : radial J l p r x = r ^ e • x := by
  let f (t : ℝ) := radial J l p (exp (-t)) x
  have hm (t : ℝ) (ht : 0 ≤ t) : exp (-t) ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hs (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : E) :
      radial J l p (exp (-(s + t))) y = radial J l p (exp (-s)) (radial J l p (exp (-t)) y) := by
    rw [h.radial_mul (hm s hs) (hm t ht), ← Real.exp_add, neg_add]
  have hd (n : ℕ) : f (1 / 2 ^ n) = exp (-(e * (1 / 2 ^ n))) • x := by
    induction n with
    | zero => simpa [f] using hx
    | succ n hi =>
      have hp : (0:ℝ) ≤ 1 / 2 ^ (n + 1) := by positivity
      have hh : (1:ℝ) / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) = 1 / 2 ^ n := by
        rw [pow_succ]
        field_simp
        ring
      refine h.root (hm _ hp) (Real.exp_pos _) ?_
      rw [← Real.exp_add, ← Real.exp_add, ← neg_add, hh, ← neg_add, ← mul_add, hh]
      exact hi
  have hk (n k : ℕ) : f (k * (1 / 2 ^ n)) = exp (-(e * (k * (1 / 2 ^ n)))) • x := by
    induction k with
    | zero => simpa [f] using h.radial_one x
    | succ k hi =>
      have he := hs (k * (1 / 2 ^ n)) (1 / 2 ^ n) (by positivity) (by positivity) x
      change f _ = _ at he
      rw [Nat.cast_succ, add_mul, one_mul, he, show radial J l p (exp (-(1 / 2 ^ n))) x = _ from hd n,
        ContinuousLinearMap.map_smul_of_tower, show radial J l p (exp (-(k * (1 / 2 ^ n)))) x = _ from hi, smul_smul,
        ← Real.exp_add, mul_add]
      congr 2
      ring
  let t := -log r
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)
  let k (n : ℕ) := ⌊t * 2 ^ n⌋₊
  let s (n : ℕ) : ℝ := k n * (1 / 2 ^ n)
  have hl (n : ℕ) : s n ≤ t := by
    have := Nat.floor_le (show 0 ≤ t * 2 ^ n by positivity)
    change (k n : ℝ) * (1 / 2 ^ n) ≤ t
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact this
  have hu (n : ℕ) : t - s n ≤ 1 / 2 ^ n := by
    have := (Nat.lt_floor_add_one (t * 2 ^ n)).le
    change t - (k n : ℝ) * (1 / 2 ^ n) ≤ _
    rw [sub_le_iff_le_add, ← one_add_mul, mul_one_div, le_div_iff₀ (by positivity), add_comm]
    exact this
  have h₀ : Tendsto (fun n => t - s n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr (hl n)) hu ?_
    simpa only [one_div, ← inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have hst : Tendsto s atTop (𝓝 t) := by
    simpa only [sub_sub_cancel, sub_zero] using h₀.const_sub t
  have h₁ : Tendsto (fun n => exp (-(t - s n))) atTop (𝓝[≤] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n => (hm _ (sub_nonneg.mpr (hl n))).2⟩
    simpa only [neg_zero, Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp h₀.neg
  have h₂ : Tendsto (fun r => radial J l p r x) (𝓝[≤] 1) (𝓝 x) := by
    rw [← insert_Iio, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_left.mpr fun U hU => ?_, h.radial_strong x⟩
    rw [h.radial_one]
    exact mem_of_mem_nhds hU
  have h₃ : Tendsto (fun n => f (s n)) atTop (𝓝 (f t)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (h₂.comp h₁)))
    have he := hs (s n) (t - s n) (by positivity) (sub_nonneg.mpr (hl n)) x
    rw [add_sub_cancel] at he
    change ‖radial J l p (exp (-(s n))) x - radial J l p (exp (-t)) x‖ ≤
      ‖radial J l p (exp (-(t - s n))) x - x‖
    rw [he, ← map_sub, norm_sub_rev]
    exact h.radial_contract (hm _ (by positivity)) _
  have h₄ : Tendsto (fun n => f (s n)) atTop (𝓝 (exp (-(e * t)) • x)) := by
    have hc : Continuous fun a : ℝ => exp (-(e * a)) • x := by fun_prop
    exact ((hc.tendsto t).comp hst).congr fun n => (hk n (k n)).symm
  have he := tendsto_nhds_unique h₃ h₄
  change radial J l p (exp (- -log r)) x = exp (-(e * -log r)) • x at he
  rw [neg_neg, Real.exp_log hr.1, mul_neg, neg_neg] at he
  rw [he, Real.rpow_def_of_pos hr.1, mul_comm]

end Heats

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
