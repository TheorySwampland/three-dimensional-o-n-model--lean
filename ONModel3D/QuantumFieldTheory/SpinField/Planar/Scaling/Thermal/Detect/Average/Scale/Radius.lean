module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find

/-! The same rounded radius is used for both correlations, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Scale

section

variable {β : ℝ} {T : ℕ}

open Filter NonGaussian Threshold Qualification

variable {ν : State} {α C N x y h : ℝ} {r R : ℕ}

private theorem log_change {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (i j : ℕ) :
    Real.logb N (g r / g j) - Real.logb N (g r / g i) = Real.logb N (g i / g j) := by
  rw [Real.logb_div (hg r).ne' (hg j).ne',Real.logb_div (hg r).ne' (hg i).ne',
    Real.logb_div (hg i).ne' (hg j).ne']
  ring

theorem Q_change (hν : Row β ν) (r : ℕ) (N x y : ℝ) :
    Q ν r N y - Q ν r N x = Real.logb N (Threshold.axial ν (Scale.radius r N x) / Threshold.axial ν (Scale.radius r N y)) :=
  log_change (hν.axial_pos) _ _

theorem D_change (hν : Row β ν) (r : ℕ) (N x y : ℝ) :
    D ν r N y - D ν r N x =
      Real.logb N (Qualification.amplitude ν (Scale.radius r N x) / Qualification.amplitude ν (Scale.radius r N y)) :=
  log_change (hν.amplitude_pos) _ _

namespace Growth
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth

variable (a : Growth β ν α C T)
include a

theorem increment (hr : 1 ≤ r) (hn : 1 < N) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hT : Scale.radius r N y ≤ T) :
    Scale.Increment α (Real.logb N (4*C)) (Q ν r N) (D ν r N) x y := by
  let i := Scale.radius r N x
  let j := Scale.radius r N y
  have hi : 1 ≤ i := radius_pos hr hn.le hx
  have hij : i ≤ j := radius_mono r hn.le hxy
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (hi.trans hij)
  have ht := div_pos hj' hi'
  have hb := div_pos (Row.amplitude_pos a.free i) (Row.amplitude_pos a.free j)
  have hg := div_pos (Row.axial_pos a.free i) (Row.axial_pos a.free j)
  have hc := a.constant_pos
  have h₁ := Real.logb_le_logb_of_le hn (Real.rpow_pos_of_pos ht _) (a.magnetic i j hi hij hT)
  have h₂ := Real.logb_le_logb_of_le hn (Real.rpow_pos_of_pos ht _) (a.gain i j hi hij hT)
  have h₃ := Real.logb_le_logb_of_le hn hb (a.harmonic i j hi hij hT)
  rw [Real.logb_rpow_eq_mul_logb_of_pos ht,Real.logb_mul hc.ne' hg.ne'] at h₁
  rw [Real.logb_rpow_eq_mul_logb_of_pos ht,relative_ratio,
    Real.logb_mul hc.ne' (div_pos hb hg).ne',Real.logb_div hb.ne' hg.ne'] at h₂
  rw [Real.logb_mul hc.ne' (by positivity),Real.logb_rpow_eq_mul_logb_of_pos ht] at h₃
  have hl : y-x - Real.logb N 2 ≤ Real.logb N ((j:ℝ)/i) := by
    rw [Real.logb_div hj'.ne' hi'.ne']
    exact (by linarith only [(radius_log hr hn (hx.trans hxy)).1,(radius_log hr hn hx).2] :
      y-x - Real.logb N 2 ≤ Real.logb N (Scale.radius r N y) - Real.logb N (Scale.radius r N x))
  have hu : Real.logb N ((j:ℝ)/i) ≤ y-x + Real.logb N 2 := by
    rw [Real.logb_div hj'.ne' hi'.ne']
    exact (by linarith only [(radius_log hr hn (hx.trans hxy)).2,(radius_log hr hn hx).1] :
      Real.logb N (Scale.radius r N y) - Real.logb N (Scale.radius r N x) ≤ y-x + Real.logb N 2)
  have he : Real.logb N (4*C) = 2 * Real.logb N 2 + Real.logb N C := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.logb_mul (by norm_num) hc.ne',Real.logb_pow,
      Nat.cast_two]
  have h₄ := Real.logb_nonneg hn (by norm_num : (1:ℝ) ≤ 2)
  have h₅ := mul_le_mul_of_nonneg_right a.small h₄
  have h₆ := mul_nonneg a.pos.le h₄
  constructor
  · rw [Q_change a.free,he]
    change _ ≤ Real.logb N (Threshold.axial ν i / Threshold.axial ν j)
    linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left hl (by linarith only [a.pos] : 0 ≤ 1+α)]
  · rw [Q_change a.free,D_change a.free,he]
    change Real.logb N (Threshold.axial ν i / Threshold.axial ν j) + _ - _ ≤
      Real.logb N (Qualification.amplitude ν i / Qualification.amplitude ν j)
    linarith only [h₂,h₄,h₅,mul_le_mul_of_nonneg_left hl a.pos.le]
  · rw [D_change a.free,he]
    change Real.logb N (Qualification.amplitude ν i / Qualification.amplitude ν j) ≤ _
    linarith only [h₃,h₄,h₆,mul_le_mul_of_nonneg_left hu
      (by linarith only [a.small] : 0 ≤ 3/2-α)]

theorem profile (hr : 1 ≤ r) (hn : 1 < N) (hh : 0 < h) (hf : h ≤ epsilon α)
    (hT : Scale.radius r N 1 ≤ T) (hc : 4*C ≤ N^(slack α h)) : Profile α h (Q ν r N) (D ν r N) := by
  refine ⟨a.pos,a.small,hh,hf,?_,?_,fun hx hxy hy => ?_⟩
  · rw [Q,radius_zero,div_self (Row.axial_pos a.free _).ne',Real.logb_one]
  · rw [D,radius_zero,div_self (Row.amplitude_pos a.free _).ne',Real.logb_one]
  · have h₀ := (Real.logb_le_iff_le_rpow hn (mul_pos (by norm_num) a.constant_pos)).mpr hc
    have b := a.increment hr hn hx hxy ((radius_mono r hn.le hy).trans hT)
    exact ⟨(sub_le_sub_left h₀ _).trans b.magnetic,
      (sub_le_sub_left h₀ _).trans b.relative,b.harmonic.trans (add_le_add le_rfl h₀)⟩

omit a in
/-- The threshold on N is common to all rows. -/
theorem eventual_profile (ha : 0 < α) (hh : 0 < h) (hf : h ≤ epsilon α) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) (T : ℕ), Growth β ν α C T →
      ∀ r : ℕ, 1 ≤ r → Scale.radius r N 1 ≤ T → Profile α h (Q ν r N) (D ν r N) := by
  have hs : 0 < slack α h := div_pos (mul_pos ha hh) (by norm_num)
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop hs).eventually_ge_atTop (4*C)]
    with N hn hc β ν T a r hr hT
  exact a.profile hr hn hh hf hT hc

end Growth

end

section

variable {β : ℝ} {T : ℕ}

open Filter

variable {ν : State} {α C L : ℝ} {R j p : ℕ}

namespace Growth
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth

variable (a : Growth β ν α C T)
include a

private theorem greatest (hR : 1 ≤ R) (hT : R ≤ T) (hr : C * L ≤ (R:ℝ)^α) :
    ∃ j : ℕ, 2^j ≤ R ∧ L ≤ precision α ν R (2^j) ∧
      ∀ i : ℕ, j < i → 2^i ≤ R → precision α ν R (2^i) < L := by
  classical
  let P (i : ℕ) := 2^i ≤ R ∧ L ≤ precision α ν R (2^i)
  have h₀ : P 0 := by
    have hh := (a.precision_bound le_rfl hR hT).1
    rw [Nat.cast_one,div_one] at hh
    rw [show P 0 = (2^0 ≤ R ∧ L ≤ precision α ν R (2^0)) from rfl,pow_zero]
    exact ⟨hR,le_of_mul_le_mul_left (hr.trans hh) a.constant_pos⟩
  let j := Nat.findGreatest P R
  have hj : P j := Nat.findGreatest_spec (Nat.zero_le R) h₀
  refine ⟨j,hj.1,hj.2,fun i hi hi' => lt_of_not_ge fun h => ?_⟩
  exact Nat.findGreatest_is_greatest hi ((Nat.lt_two_pow_self (n := i)).le.trans hi') ⟨hi',h⟩

omit a in
/-- The outer threshold is explicit once the target precision has
absorbed all fixed constants. It is common to all rows. -/
theorem select (ha : 0 < α) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (β : ℝ) (ν : State) (T : ℕ), Growth β ν α C T →
      ∀ R : ℕ, 1 ≤ R → R ≤ T → C * L ≤ (R:ℝ)^α → ∃ j, Selected ν α C L R j := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp (eventual_profile ha (epsilon_pos ha) le_rfl C)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (C^2 * max 2 z)]
    with L hL ht β ν T a R hR hT hr
  obtain ⟨j,hj,hp,hfirst⟩ := a.greatest hR hT hr
  have hj' : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hu := (a.precision_bound hj' hj hT).2
  rw [← ratio_eq] at hu
  have hm := le_of_mul_le_mul_left (ht.trans (hp.trans hu)) (sq_pos_of_pos a.constant_pos)
  have hn : 2 ≤ ratio R j := (le_max_left ..).trans hm
  have hn' := one_lt_two.trans_le hn
  have hd : 2^(j+1) ≤ R := by
    rw [ratio_eq,le_div_iff₀ (by positivity)] at hn
    rw [pow_succ']
    exact_mod_cast hn
  have ho : Scale.radius (2^j) (ratio R j) 1 ≤ T := by
    rw [ratio_eq,radius_one hj']
    exact hT
  have hb := (hz _ ((le_max_right ..).trans hm) β ν T a _ hj' ho).m_bound
  have he := precision_dyadic a.free α hn'
  have hprice : precision α ν R (2^j) ≤ 2 * C^2 * L := by
    have hf := hfirst (j+1) (by omega) hd
    rw [pow_succ'] at hd hf
    rw [← precision_mul a.free α (show 1 ≤ 2*2^j by omega) R, mul_comm _ L]
    exact mul_le_mul hf.le (a.double hj' (hd.trans hT))
      (precision_pos a.free α hj' (hj'.trans (by omega))).le (by linarith only [hL])
  refine ⟨j,⟨hL,hd,hp,hfirst,hprice,?_,?_⟩⟩
  · exact hp.trans (he.trans_le (Real.rpow_le_self_of_one_le hn'.le hb.2))
  · exact (Real.rpow_le_rpow_of_exponent_le hn'.le hb.1).trans (he.symm.trans_le hprice)

end Growth

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
end
