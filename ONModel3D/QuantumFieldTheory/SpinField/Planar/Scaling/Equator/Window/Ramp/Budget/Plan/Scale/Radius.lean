module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Profile
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same rounded radius is used for both correlations. Ratios
therefore telescope even when the mesh misses a lattice scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter NonGaussian Threshold Qualification

def radius (r : ℕ) (N x : ℝ) := ⌊(r:ℝ) * N^x⌋₊

def Q (ν : State) (r : ℕ) (N x : ℝ) := Real.logb N (axial ν r / axial ν (radius r N x))

def D (ν : State) (r : ℕ) (N x : ℝ) :=
  Real.logb N (amplitude ν r / amplitude ν (radius r N x))

variable {ν : State} {α C N x y h : ℝ} {r R : ℕ}

theorem radius_zero (r : ℕ) (N : ℝ) : radius r N 0 = r := by simp [radius]

theorem radius_one (hr : 1 ≤ r) (R : ℕ) : radius r ((R:ℝ)/r) 1 = R := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [radius,Real.rpow_one,mul_div_cancel₀ _ hp.ne',Nat.floor_natCast]

theorem radius_mono (r : ℕ) (hn : 1 ≤ N) : Monotone (radius r N) :=
  fun _ _ hxy => Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn hxy) (Nat.cast_nonneg _))

theorem radius_pos (hr : 1 ≤ r) (hn : 1 ≤ N) (hx : 0 ≤ x) : 1 ≤ radius r N x :=
  hr.trans ((radius_zero r N).symm.trans_le (radius_mono r hn hx))

theorem radius_bound (hr : 1 ≤ r) (hn : 1 ≤ N) (hx : 0 ≤ x) :
    (r:ℝ) * N^x / 2 < radius r N x ∧ (radius r N x : ℝ) ≤ (r:ℝ) * N^x := by
  have ht := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hr : 1 ≤ (r:ℝ))
    (Real.one_le_rpow hn hx)
  exact ⟨Nat.div_two_lt_floor ht,Nat.floor_le (zero_le_one.trans ht)⟩

theorem radius_log (hr : 1 ≤ r) (hn : 1 < N) (hx : 0 ≤ x) :
    Real.logb N r + x - Real.logb N 2 ≤ Real.logb N (radius r N x) ∧
    Real.logb N (radius r N x) ≤ Real.logb N r + x := by
  obtain ⟨hl,hu⟩ := radius_bound hr hn.le hx
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have ht := zero_lt_one.trans hn
  have h₁ := Real.logb_le_logb_of_le hn (by positivity) hl.le
  have h₂ := Real.logb_le_logb_of_le hn (Nat.cast_pos.mpr (radius_pos hr hn.le hx)) hu
  rw [Real.logb_div (by positivity) (by norm_num)] at h₁
  rw [Real.logb_mul hp.ne' (by positivity),Real.logb_rpow ht hn.ne'] at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem log_change {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (i j : ℕ) :
    Real.logb N (g r / g j) - Real.logb N (g r / g i) = Real.logb N (g i / g j) := by
  rw [Real.logb_div (hg r).ne' (hg j).ne',Real.logb_div (hg r).ne' (hg i).ne',
    Real.logb_div (hg i).ne' (hg j).ne']
  ring

theorem Q_change (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) (N x y : ℝ) :
    Q ν r N y - Q ν r N x = Real.logb N (axial ν (radius r N x) / axial ν (radius r N y)) :=
  log_change (axial_pos hν) _ _

theorem D_change (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) (N x y : ℝ) :
    D ν r N y - D ν r N x =
      Real.logb N (amplitude ν (radius r N x) / amplitude ν (radius r N y)) :=
  log_change (amplitude_pos hν) _ _

namespace Growth

variable (a : Growth ν α C)
include a

theorem increment (hr : 1 ≤ r) (hn : 1 < N) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Increment α (Real.logb N (4*C)) (Q ν r N) (D ν r N) x y := by
  let i := radius r N x
  let j := radius r N y
  have hi : 1 ≤ i := radius_pos hr hn.le hx
  have hij : i ≤ j := radius_mono r hn.le hxy
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (hi.trans hij)
  have ht := div_pos hj' hi'
  have hb := div_pos (amplitude_pos a.free i) (amplitude_pos a.free j)
  have hg := div_pos (axial_pos a.free i) (axial_pos a.free j)
  have hc := a.constant_pos
  have h₁ := Real.logb_le_logb_of_le hn (Real.rpow_pos_of_pos ht _) (a.magnetic i j hi hij)
  have h₂ := Real.logb_le_logb_of_le hn (Real.rpow_pos_of_pos ht _) (a.gain i j hi hij)
  have h₃ := Real.logb_le_logb_of_le hn hb (a.harmonic i j hi hij)
  rw [Real.logb_rpow_eq_mul_logb_of_pos ht,Real.logb_mul hc.ne' hg.ne'] at h₁
  rw [Real.logb_rpow_eq_mul_logb_of_pos ht,relative_ratio,
    Real.logb_mul hc.ne' (div_pos hb hg).ne',Real.logb_div hb.ne' hg.ne'] at h₂
  rw [Real.logb_mul hc.ne' (by positivity),Real.logb_rpow_eq_mul_logb_of_pos ht] at h₃
  have hl : y-x - Real.logb N 2 ≤ Real.logb N ((j:ℝ)/i) := by
    rw [Real.logb_div hj'.ne' hi'.ne']
    exact (by linarith only [(radius_log hr hn (hx.trans hxy)).1,(radius_log hr hn hx).2] :
      y-x - Real.logb N 2 ≤ Real.logb N (radius r N y) - Real.logb N (radius r N x))
  have hu : Real.logb N ((j:ℝ)/i) ≤ y-x + Real.logb N 2 := by
    rw [Real.logb_div hj'.ne' hi'.ne']
    exact (by linarith only [(radius_log hr hn (hx.trans hxy)).2,(radius_log hr hn hx).1] :
      Real.logb N (radius r N y) - Real.logb N (radius r N x) ≤ y-x + Real.logb N 2)
  have he : Real.logb N (4*C) = 2 * Real.logb N 2 + Real.logb N C := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.logb_mul (by norm_num) hc.ne',Real.logb_pow,
      Nat.cast_two]
  have h₄ := Real.logb_nonneg hn (by norm_num : (1:ℝ) ≤ 2)
  have h₅ := mul_le_mul_of_nonneg_right a.small h₄
  have h₆ := mul_nonneg a.pos.le h₄
  constructor
  · rw [Q_change a.free,he]
    change _ ≤ Real.logb N (axial ν i / axial ν j)
    linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left hl (by linarith only [a.pos] : 0 ≤ 1+α)]
  · rw [Q_change a.free,D_change a.free,he]
    change Real.logb N (axial ν i / axial ν j) + _ - _ ≤
      Real.logb N (amplitude ν i / amplitude ν j)
    linarith only [h₂,h₄,h₅,mul_le_mul_of_nonneg_left hl a.pos.le]
  · rw [D_change a.free,he]
    change Real.logb N (amplitude ν i / amplitude ν j) ≤ _
    linarith only [h₃,h₄,h₆,mul_le_mul_of_nonneg_left hu
      (by linarith only [a.small] : 0 ≤ 3/2-α)]

theorem profile (hr : 1 ≤ r) (hn : 1 < N) (hh : 0 < h) (hf : h ≤ epsilon α)
    (hc : 4*C ≤ N^(slack α h)) : Profile α h (Q ν r N) (D ν r N) := by
  refine ⟨a.pos,a.small,hh,hf,?_,?_,fun hx hxy _ => ?_⟩
  · rw [Q,radius_zero,div_self (axial_pos a.free _).ne',Real.logb_one]
  · rw [D,radius_zero,div_self (amplitude_pos a.free _).ne',Real.logb_one]
  · have h₀ := (Real.logb_le_iff_le_rpow hn (mul_pos (by norm_num) a.constant_pos)).mpr hc
    have b := a.increment hr hn hx hxy
    exact ⟨(sub_le_sub_left h₀ _).trans b.magnetic,
      (sub_le_sub_left h₀ _).trans b.relative,b.harmonic.trans (add_le_add le_rfl h₀)⟩

theorem eventual_profile (hh : 0 < h) (hf : h ≤ epsilon α) :
    ∀ᶠ N : ℝ in atTop, ∀ r : ℕ, 1 ≤ r → Profile α h (Q ν r N) (D ν r N) := by
  have hs : 0 < slack α h := div_pos (mul_pos a.pos hh) (by norm_num)
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop hs).eventually_ge_atTop (4*C)]
    with N hn hc r hr
  exact a.profile hr hn hh hf hc

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
