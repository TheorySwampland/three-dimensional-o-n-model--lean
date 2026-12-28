module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Corridor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform powers for the two lattice radius units. The initial
power is independent of the number and the width of the shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Filter
open Stress.Fixed.Construction.Displacement.Report


variable {ν : Channel.State} {d : Rate} {l n B p : ℕ} {M δ m C N : ℝ}

structure Power (d : Rate) (l : ℕ) : Prop where
  large : 4 * d.p ≤ l
  small : 2 ≤ (l:ℝ) * d.α

theorem power_exists (d : Rate) : ∃ l : ℕ, Power d l := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2 / d.α)
  exact ⟨max k (4*d.p), ⟨le_max_right _ _, (div_le_iff₀ d.pos).mp
    (hk.trans (Nat.cast_le.mpr (le_max_left _ _)))⟩⟩

structure Range (d : Rate) (l : ℕ) (M δ m : ℝ) : Prop extends Power d l where
  two : 2 ≤ m
  fixed : 1 ≤ M
  bound : M ≤ m
  positive : 0 < δ
  radius : 1 / δ ≤ m
  sides : (8 / δ) ^ d.p ≤ m
  threshold : d.H ≤ m
  normal : 4 * slidingConstant ≤ m


theorem range_eventually (h : Power d l) (hM : 1 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ m : ℝ in atTop, Range d l M δ m := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop M, eventually_ge_atTop (1 / δ),
    eventually_ge_atTop ((8 / δ) ^ d.p), eventually_ge_atTop d.H,
    eventually_ge_atTop (4 * slidingConstant)] with m ha hb hc hd he hf
  exact ⟨h, ha, hM, hb, hδ, hc, hd, he, hf⟩

namespace Range

variable (h : Range d l M δ m)

include h

theorem one : 1 ≤ m := by linarith [h.two]

theorem base : m ≤ M * m ^ 3 :=
  (le_self_pow₀ h.one (by decide : (3:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ h.one)) h.fixed)

theorem lower : M * m ^ 3 ≤ (M * m ^ 3) ^ d.p :=
  le_self_pow₀ (h.one.trans h.base) (by have := d.degree; omega)

theorem upper : (M * m ^ 3) ^ d.p ≤ m ^ l := by
  have hm : 0 < m := by linarith [h.one]
  have hM : 0 < M := by linarith [h.fixed]
  have hk : M * m ^ 3 ≤ m ^ 4 := by
    rw [pow_succ' m 3]
    exact mul_le_mul_of_nonneg_right h.bound (by positivity)
  exact (pow_le_pow_left₀ (by positivity) hk d.p).trans
    ((pow_mul _ _ _).symm.trans_le (pow_le_pow_right₀ h.one h.large))

theorem unit_bound : m ≤ m ^ l := h.base.trans (h.lower.trans h.upper)

theorem error (hc : 2048 * d.C ^ 2 ≤ C) : d.limit (m ^ l) ≤ C / m ^ 2 := by
  have hp : 0 < m := by linarith [h.two]
  have ha : m ^ 2 ≤ (m ^ l) ^ d.α := by
    rw [← Real.rpow_natCast_mul hp.le, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h.one h.small

  exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1024 * d.C ^ 2)
    (by positivity) ha).trans (div_le_div_of_nonneg_right
      (by linarith [sq_nonneg d.C]) (sq_nonneg _))

theorem initial (hc : 2048 * d.C ^ 2 ≤ C) :
    d.C * (2 * m ^ l) + d.limit (m ^ l) ≤ C * m ^ l := by
  have hc' := d.constant
  have hm := h.one.trans h.unit_bound
  have ha := d.decay.trans (Real.rpow_le_rpow
    (by linarith [d.two] : 0 ≤ d.H) (h.threshold.trans h.unit_bound) d.pos.le)
  have hb : d.limit (m ^ l) ≤ 1024 * d.C ^ 2 :=
    div_le_self (by positivity) (by linarith)
  calc
    _ ≤ d.C * (2 * m ^ l) + 1024 * d.C ^ 2 * m ^ l :=
      add_le_add le_rfl (hb.trans (le_mul_of_one_le_right (by positivity) hm))
    _ = (2 * d.C + 1024 * d.C ^ 2) * m ^ l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (zero_le_one.trans hm)

theorem table : M * m ^ 3 ≤ (2 * m ^ l) ^ (32 * d.p) := by
  have ha := h.lower.trans h.upper
  have hb := h.one.trans h.unit_bound
  exact (ha.trans (show m ^ l ≤ 2 * m ^ l by linarith)).trans
    (le_self_pow₀ (by linarith) (by have := d.degree; omega))

theorem cap : (2 * m ^ l) ^ (32 * d.p) ≤ m ^ (96 * (l * d.p)) := by
  have hm := h.one.trans h.unit_bound
  have hh : 2 * m ^ l ≤ (m ^ l) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h.two.trans h.unit_bound) (by linarith)
  apply (pow_le_pow_left₀ (by linarith) hh (32*d.p)).trans
  rw [← pow_mul, ← pow_mul]
  apply pow_le_pow_right₀ h.one
  rw [show l * (2 * (32*d.p)) = 64 * (l*d.p) by ring]
  omega


theorem local_cap (hz : (M * m ^ 3) ^ d.p ≤ N) :
    M * m ^ 3 + N ^ d.p ≤ N ^ (96*d.p) := by
  have hn := h.two.trans (h.base.trans (h.lower.trans hz))
  have hp : 1 ≤ N := by linarith
  have he := le_self_pow₀ hp (show d.p ≠ 0 by have := d.degree; omega)
  calc
    _ ≤ 2 * N ^ d.p := by linarith [h.lower.trans hz]
    _ ≤ N * N ^ d.p := mul_le_mul_of_nonneg_right hn (by linarith)
    _ = N ^ (d.p + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hp (by have := d.degree; omega)

end Range

namespace Problem

variable (g : Problem n M δ m B)

theorem scale (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B) :
    boxSum ν g.R ≤ 4 * slidingConstant * boxSum ν B := by
  have hr := hb.trans_le g.unit_le
  have ha := NonGaussian.Threshold.boxSum_scale hν hb g.unit_le
  have he := (div_le_iff₀ (by positivity : 0 < (g.R:ℝ) ^ 2)).mp ha
  have hu : (g.R : ℝ) ≤ 2 * B := by exact_mod_cast g.unit_ge
  have hc := slidingConstant_pos
  have hx := NonGaussian.Threshold.boxSum_pos hν B
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (by positivity : 0 ≤ slidingConstant * (boxSum ν B / (B:ℝ)^2))).trans
  rw [mul_pow, ← mul_assoc, mul_right_comm _ ((2 : ℝ) ^ 2),
    mul_assoc slidingConstant _ ((B : ℝ) ^ 2), div_mul_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)


theorem normalize (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B)
    {T : ℝ} (hT : T ≤ N ^ (96*p)) (hp : 1 ≤ N) (hc : 4 * slidingConstant ≤ N) :
    T / boxSum ν B ≤ N ^ (96*(p+1)) / boxSum ν g.R := by
  have hx := NonGaussian.Threshold.boxSum_pos hν B
  have hy := NonGaussian.Threshold.boxSum_pos hν g.R
  have hu := (g.scale hν hb).trans (mul_le_mul_of_nonneg_right hc hx.le)
  apply (div_le_div_iff₀ hx hy).mpr
  calc
    _ ≤ N ^ (96*p) * (N * boxSum ν B) :=
      mul_le_mul hT hu hy.le (pow_nonneg (zero_le_one.trans hp) _)
    _ = N ^ (96*p+1) * boxSum ν B := by rw [pow_succ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) hx.le

end Problem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
