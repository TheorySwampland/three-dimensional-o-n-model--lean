module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slow variation of the rounded report mesh

Changing the physical scale by a bounded positive factor changes the
twice-rounded report size by a bounded additive amount. Raising the
result to a power strictly between zero and one makes this increment
tend uniformly to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {α κ : ℝ}

private theorem floor_increment {p x y c : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hle : y ≤ x + c) :
    (⌊y ^ p⌋₊ : ℝ) ≤ (⌊x ^ p⌋₊ : ℝ) + (c ^ p + 1) := by
  refine (Nat.floor_le (Real.rpow_nonneg hy p)).trans ?_
  refine (Real.rpow_le_rpow hy hle hp.le).trans ?_
  refine (Real.rpow_add_le_add_rpow hx hc hp.le hp').trans ?_
  linarith only [Nat.lt_floor_add_one (x ^ p)]

theorem report_increment (hα : 0 < α) (hα' : α ≤ 1) {d : ℝ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n → 0 < m → (m : ℝ) ≤ d * n →
      (reportSize α m : ℝ) ≤ (reportSize α n : ℝ) + C := by
  have hlog := Real.log_nonneg hd
  refine ⟨(Real.log d ^ (1 / 200 : ℝ) + 1) ^ (α / 20) + 1, by positivity, ?_⟩
  intro n m hn hm hmn
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have he := Real.log_le_log (by positivity) hmn
  rw [Real.log_mul hd'.ne' (by positivity), add_comm] at he
  exact floor_increment (by positivity) (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity) (floor_increment (by norm_num) (by norm_num)
      (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_nonneg (by exact_mod_cast hm)) hlog he)

theorem tendsto_size (hα : 0 < α) : Tendsto (reportSize α) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity : 0 < α / 20)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))))

private theorem rpow_increment {x y c : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hle : y ≤ x + c) (hκ : 0 < κ) (hκ' : κ < 1) :
    y ^ κ - x ^ κ ≤ c * x ^ (-(1 - κ)) := by
  have hx' : 0 < x + c := by positivity
  have hd := Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_right hc)
    (neg_nonpos.mpr (sub_nonneg.mpr hκ'.le))
  have he (t : ℝ) (ht : 0 < t) : t ^ κ = t ^ (-(1 - κ)) * t := by
    rw [← Real.rpow_add_one ht.ne', show -(1 - κ) + 1 = κ by ring]
  refine (sub_le_sub_right (Real.rpow_le_rpow hy hle hκ.le) _).trans ?_
  rw [he _ hx', he _ hx]
  linarith only [mul_le_mul_of_nonneg_right hd hx'.le]

private theorem small_increase (hα : 0 < α) (hα' : α ≤ 1) (hκ : 0 < κ) (hκ' : κ < 1)
    {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ d * n →
      (reportSize α m : ℝ) ^ κ - (reportSize α n : ℝ) ^ κ < ε := by
  obtain ⟨C, hC, hc⟩ := report_increment hα hα' hd
  have hs := tendsto_size hα
  have hh := ((tendsto_rpow_neg_atTop (sub_pos.mpr hκ')).comp
    (tendsto_natCast_atTop_atTop.comp hs)).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const hε, hs.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hn h₁ h₂ m hm hmn
  exact lt_of_le_of_lt (rpow_increment (Nat.cast_pos.mpr h₁) (Nat.cast_nonneg _)
    hC.le (hc n m h₂ hm hmn) hκ hκ') hn

theorem slow (hα : 0 < α) (hα' : α ≤ 1) (hκ : 0 < κ) (hκ' : κ < 1) :
    Slow (reportScale α κ) := by
  intro b d hb _ ε hε
  obtain ⟨δ, hδ, he⟩ :=
    (Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := 0))) ε hε
  let D := max 1 (max d (1 / b))
  have hd : 1 ≤ D := le_max_left _ _
  have hu := small_increase hα hα' hκ hκ' hd hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  have ht : Tendsto (fun n : ℕ => b * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  filter_upwards [hu, ht.eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn' hn₀ m hm hm'
  have hm₀ : 0 < m := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hm)
  have hm₁ : (m : ℝ) ≤ D * n :=
    hm'.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _))
  have hn₁ : (n : ℝ) ≤ D * m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 1 / b ≤ D from (le_max_right _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hb, mul_comm]
    exact hm
  have hmN : N ≤ m := by exact_mod_cast (show (N : ℝ) ≤ m from hn'.trans hm)
  have hrel : dist (-((reportSize α m : ℝ) ^ κ) - -((reportSize α n : ℝ) ^ κ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith only [hn m hm₀ hm₁, hN m hmN n hn₀ hn₁]
  simpa only [Real.dist_eq, Real.exp_zero, Real.exp_sub, reportScale] using he hrel

theorem decreasing (hα : 0 < α) (hκ : 0 < κ) {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ m) :
    reportScale α κ m ≤ reportScale α κ n := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) hκ.le
  apply Nat.floor_mono
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) (by positivity)
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hn))
    (Real.log_le_log (by positivity) (by exact_mod_cast hnm)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
