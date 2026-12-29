module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite row at fixed temperature

The same integer radius is used for both harmonics. The mesh only
has to stay below the given cap in this row.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

open Equator.Window.Ramp.Budget.Plan
open NonGaussian NonGaussian.Threshold NonGaussian.Qualification
open Thermal.Length.Return (Active)

/-- Each comparison is confined to the same row up to radius R. -/
structure Row (ν : Scale.State) (α C : ℝ) (R : ℕ) : Prop where
  free : Active ν
  pos : 0 < α
  small : α ≤ 1/8
  constant : 1 ≤ C
  density : ∀ r : ℕ, 1 ≤ r → r ≤ R →
    axial ν r ≤ C * boxDensity ν r ∧ boxDensity ν r ≤ C * axial ν r
  magnetic : ∀ r j : ℕ, 1 ≤ r → r ≤ j → j ≤ R →
    ((j:ℝ)/r)^(1+α) ≤ C * (axial ν r / axial ν j)
  gain : ∀ r j : ℕ, 1 ≤ r → r ≤ j → j ≤ R →
    ((j:ℝ)/r)^α ≤ C * (Scale.relative ν r / Scale.relative ν j)
  harmonic : ∀ r j : ℕ, 1 ≤ r → r ≤ j → j ≤ R →
    amplitude ν r / amplitude ν j ≤ C * ((j:ℝ)/r)^(3/2-α)

variable {ν : Scale.State} {α C N x y w : ℝ} {r R : ℕ}

theorem Profile.increment {e : ℝ} {Q D : ℝ → ℝ} (h : Profile α e Q D)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Scale.Increment α e Q D x y :=
  ⟨h.qLower _ _ hx hxy hy, h.dLower _ _ hx hxy hy, h.dUpper _ _ hx hxy hy⟩

theorem Profile.calibrate {e : ℝ} {Q D : ℝ → ℝ} (h : Profile α e Q D)
    (ha : 0 < α) (ha' : α ≤ 1/8) (hw : 0 < w) (hw' : w ≤ Scale.epsilon α)
    (ht : e ≤ Scale.slack α w) : Scale.Profile α w Q D := by
  refine ⟨ha,ha',hw,hw',h.q0,h.d0,fun hx hxy hy => ?_⟩
  have g := h.increment hx hxy hy
  exact ⟨(sub_le_sub_left ht _).trans g.magnetic, (sub_le_sub_left ht _).trans g.relative,
    g.harmonic.trans (add_le_add le_rfl ht)⟩

namespace Row

open Scale

private theorem log_change {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (i j : ℕ) :
    Real.logb N (g r / g j) - Real.logb N (g r / g i) = Real.logb N (g i / g j) := by
  rw [Real.logb_div (hg r).ne' (hg j).ne',Real.logb_div (hg r).ne' (hg i).ne',
    Real.logb_div (hg i).ne' (hg j).ne']
  ring

private theorem magnetic_log (hν : Active ν) (r : ℕ) (N x y : ℝ) :
    Q ν r N y - Q ν r N x = Real.logb N (axial ν (radius r N x) / axial ν (radius r N y)) :=
  log_change hν.axial_pos _ _

private theorem harmonic_log (hν : Active ν) (r : ℕ) (N x y : ℝ) :
    D ν r N y - D ν r N x =
      Real.logb N (amplitude ν (radius r N x) / amplitude ν (radius r N y)) :=
  log_change hν.amplitude_pos _ _

variable (a : Row ν α C R)
include a

theorem constant_pos : 0 < C := zero_lt_one.trans_le a.constant

theorem increment (hr : 1 ≤ r) (hn : 1 < N) (hR : radius r N 1 ≤ R)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Increment α (Real.logb N (4*C)) (Q ν r N) (D ν r N) x y := by
  let i := radius r N x
  let j := radius r N y
  have hi : 1 ≤ i := radius_pos hr hn.le hx
  have hij : i ≤ j := radius_mono r hn.le hxy
  have hj : j ≤ R := (radius_mono r hn.le hy).trans hR
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (hi.trans hij)
  have ht := div_pos hj' hi'
  have hb := div_pos (a.free.amplitude_pos i) (a.free.amplitude_pos j)
  have hg := div_pos (a.free.axial_pos i) (a.free.axial_pos j)
  have hc := a.constant_pos
  have h₁ := Real.logb_le_logb_of_le hn (Real.rpow_pos_of_pos ht _) (a.magnetic i j hi hij hj)
  have h₂ := Real.logb_le_logb_of_le hn (Real.rpow_pos_of_pos ht _) (a.gain i j hi hij hj)
  have h₃ := Real.logb_le_logb_of_le hn hb (a.harmonic i j hi hij hj)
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
  · rw [magnetic_log a.free,he]
    change _ ≤ Real.logb N (axial ν i / axial ν j)
    linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left hl (by linarith only [a.pos] : 0 ≤ 1+α)]
  · rw [magnetic_log a.free,harmonic_log a.free,he]
    change Real.logb N (axial ν i / axial ν j) + _ - _ ≤
      Real.logb N (amplitude ν i / amplitude ν j)
    linarith only [h₂,h₄,h₅,mul_le_mul_of_nonneg_left hl a.pos.le]
  · rw [harmonic_log a.free,he]
    change Real.logb N (amplitude ν i / amplitude ν j) ≤ _
    linarith only [h₃,h₄,h₆,mul_le_mul_of_nonneg_left hu
      (by linarith only [a.small] : 0 ≤ 3/2-α)]

theorem profile (hr : 1 ≤ r) (hn : 1 < N) (hR : radius r N 1 ≤ R) :
    Power.Profile α (Real.logb N (4*C)) (Q ν r N) (D ν r N) := by
  have hi {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ 1) := a.increment hr hn hR hu hv hw
  refine ⟨?_, ?_, fun _ _ hu hv hw => (hi hu hv hw).magnetic,
    fun _ _ hu hv hw => (hi hu hv hw).relative, fun _ _ hu hv hw => (hi hu hv hw).harmonic⟩
  · rw [Q,radius_zero,div_self (a.free.axial_pos _).ne',Real.logb_one]
  · rw [D,radius_zero,div_self (a.free.amplitude_pos _).ne',Real.logb_one]

theorem calibrate (hr : 1 ≤ r) (hn : 1 < N) (hR : radius r N 1 ≤ R)
    (hw : 0 < w) (hw' : w ≤ epsilon α) (hc : 4*C ≤ N^(slack α w)) :
    Scale.Profile α w (Q ν r N) (D ν r N) :=
  (a.profile hr hn hR).calibrate a.pos a.small hw hw'
    ((Real.logb_le_iff_le_rpow hn (mul_pos (by norm_num) a.constant_pos)).mpr hc)

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
