module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A trial and its outer wall lie strictly between consecutive levels,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Scale

section

variable {β : ℝ} {T : ℕ}

open Filter

variable (β) in
structure Resolution (ν : State) (α C N h : ℝ) (r : ℕ) : Prop where
  growth : Growth β ν α C (Scale.radius r N 1)
  inner : 1 ≤ r
  large : 1 < N
  width : 0 < h
  fine : h ≤ epsilon α
  room : 4*C ≤ N^(sigma α h / 100)

variable (β) in
structure Level (ν : State) (α C N h : ℝ) (r : ℕ) (x : ℝ) : Prop
    extends Resolution β ν α C N h r where
  start : 0 ≤ x
  finish : x+h ≤ 1

variable {ν : State} {α C N h x y : ℝ} {r J f i : ℕ}

/-- The threshold on N is common to all rows. -/
theorem Growth.eventual_resolution (ha : 0 < α) (hh : 0 < h) (hf : h ≤ epsilon α) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) (r : ℕ), Growth β ν α C (Scale.radius r N 1) →
      1 ≤ r → Resolution β ν α C N h r := by
  have ht : 0 < sigma α h / 100 := div_pos (sigma_pos ha hh) (by norm_num)
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop ht).eventually_ge_atTop (4*C)]
    with N hn hc β ν r a hr
  exact ⟨a,hr,hn,hh,hf,hc⟩

namespace Resolution
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution

variable (t : Resolution β ν α C N h r)
include t

theorem pos : 0 < N := zero_lt_one.trans t.large

theorem reserve : 0 < sigma α h := sigma_pos t.growth.pos t.width

theorem narrow : 100 * sigma α h < h := by
  rw [sigma_eq]
  exact mul_lt_of_lt_one_left t.width (by
    linarith only [epsilon_le t.growth.pos t.growth.small,t.growth.small])

theorem tolerance : Real.logb N (4*C) ≤ sigma α h / 100 :=
  (Real.logb_le_iff_le_rpow t.large (mul_pos (by norm_num) t.growth.constant_pos)).mpr t.room

theorem profile : Profile α h (Q ν r N) (D ν r N) := by
  have ha := mul_le_mul_of_nonneg_right (epsilon_le t.growth.pos t.growth.small) t.width.le
  have h₀ : sigma α h / 100 ≤ slack α h := by
    unfold slack
    linarith only [ha,sigma_eq α h,t.reserve]
  exact t.growth.profile t.inner t.large t.width t.fine le_rfl
    (t.room.trans (Real.rpow_le_rpow_of_exponent_le t.large.le h₀))

theorem increment (hx : 0 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1) :
    Scale.Increment α (sigma α h / 100) (Q ν r N) (D ν r N) x y := by
  have b := t.growth.increment t.inner t.large hx hy (radius_mono r t.large.le hy')
  exact ⟨(sub_le_sub_left t.tolerance _).trans b.magnetic,
    (sub_le_sub_left t.tolerance _).trans b.relative,
    b.harmonic.trans (add_le_add le_rfl t.tolerance)⟩

theorem two : 2 ≤ N^(sigma α h) := by
  exact (show 2 ≤ 4*C by linarith only [t.growth.constant]).trans
    (t.room.trans (Real.rpow_le_rpow_of_exponent_le t.large.le
      (by linarith only [t.reserve])))

theorem strict (hx : 0 ≤ x) (hy : x + sigma α h ≤ y) :
    Scale.radius r N x < Scale.radius r N y := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr t.inner
  have hn := t.pos
  have he := Real.rpow_le_rpow_of_exponent_le t.large.le hy
  rw [Real.rpow_add hn] at he
  have h₁ := (mul_le_mul_of_nonneg_left t.two (Real.rpow_nonneg hn.le x)).trans he
  have h₂ := (radius_bound t.inner t.large.le
    ((add_nonneg hx t.reserve.le).trans hy)).1
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine (radius_bound t.inner t.large.le hx).2.trans_lt ?_
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hr.le]

end Resolution

theorem Resolution.level (t : Resolution β ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f) (hi : i < f) :
    Level β ν α C N (step J) r (i * step J) :=
  ⟨t,(s.active hi).1,((s.active hi).2.trans s.unit)⟩

namespace Level
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Level

variable (t : Level β ν α C N h r x)
include t

theorem order : x < x + sigma α h ∧ x + sigma α h < x+h-sigma α h ∧ x+h-sigma α h < x+h :=
  ⟨lt_add_of_pos_right _ t.reserve,by linarith only [t.narrow,t.reserve],
    sub_lt_self _ t.reserve⟩

/-- The trial radius stays inside the row. -/
theorem half : x + sigma α h ≤ 1 := t.order.2.1.le.trans (t.order.2.2.le.trans t.finish)

theorem radii :
    Scale.radius r N x < Scale.radius r N (x+sigma α h) ∧
    Scale.radius r N (x+sigma α h) < Scale.radius r N (x+h-sigma α h) ∧
    Scale.radius r N (x+h-sigma α h) < Scale.radius r N (x+h) := by
  have hv := t.start.trans t.order.1.le
  exact ⟨t.strict t.start le_rfl,t.strict hv (by linarith only [t.narrow,t.reserve]),
    t.strict (hv.trans t.order.2.1.le) (by linarith only)⟩

theorem wall_le_one : x + h - sigma α h ≤ 1 := t.order.2.2.le.trans t.finish

theorem start_le_one : x ≤ 1 := t.order.1.le.trans t.half

/-- Eight times the wall radius still lies in the row. -/
theorem outer : 8 * wallRadius r N α h x ≤ Scale.radius r N 1 := by
  have hh : 0 ≤ x + h - sigma α h := t.start.trans (t.order.1.le.trans t.order.2.1.le)
  have h₁ := (radius_bound t.inner t.large.le hh).2
  have h₂ : (8:ℝ) ≤ N^(sigma α h) := by
    have h₃ : (4:ℝ) ≤ N^(sigma α h / 100) :=
      le_trans (by linarith only [t.growth.constant]) t.room
    calc
      (8:ℝ) ≤ N^(sigma α h / 100) * N^(sigma α h / 100) := by nlinarith only [h₃]
      _ = N^(sigma α h / 100 + sigma α h / 100) := (Real.rpow_add t.pos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le t.large.le (by linarith only [t.reserve])
  have h₄ := Real.rpow_le_rpow_of_exponent_le t.large.le t.finish
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul h₂ h₁ (Nat.cast_nonneg _) (Real.rpow_nonneg t.pos.le _)).trans ?_
  rw [mul_left_comm,← Real.rpow_add t.pos,add_sub_cancel]
  exact mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)

theorem wall : wallRadius r N α h x ≤ Scale.radius r N 1 := by
  have := t.outer
  omega

end Level

/-- The outer radius is the last radius of the row. -/
theorem outer_radius {R : ℕ} (hr : 1 ≤ r) (he : (R:ℝ)/r = N) : Scale.radius r N 1 = R := by
  rw [← he,radius_one hr]

end

section

variable {β : ℝ} {T : ℕ}

open NonGaussian Threshold Qualification

variable {ν : State} {α C N h x y : ℝ} {r : ℕ}

theorem leg_pos (hν : Row β ν) (s : ℕ) :
    0 < leg ν s := Real.sqrt_pos.mpr (hν.axial_pos _)

theorem leg_sq (hν : Row β ν) (s : ℕ) :
    leg ν s ^ 2 = Threshold.axial ν s := Real.sq_sqrt (hν.axial_pos _).le

theorem Q_power (hν : Row β ν) (hn : 1 < N) (r : ℕ) (x y : ℝ) :
    N^(Q ν r N y - Q ν r N x) = Threshold.axial ν (Scale.radius r N x) / Threshold.axial ν (Scale.radius r N y) := by
  rw [Q_change hν,Real.rpow_logb (zero_lt_one.trans hn) hn.ne'
    (div_pos (hν.axial_pos _) (hν.axial_pos _))]

namespace Level
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Level

variable (t : Level β ν α C N h r x)
include t

theorem read_bound :
    Threshold.axial ν (trialRadius r N α h x) / Threshold.axial ν (Scale.radius r N x) / omega α h N ^ 2 ≤
      N^(-sigma α h / 4) := by
  rw [trialRadius,← Q_power t.growth.free t.large,omega,← Real.rpow_mul_natCast t.pos.le,
    ← Real.rpow_sub t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  push_cast
  linarith only [(t.increment t.start t.order.1.le t.half).magnetic,t.reserve,
    mul_pos t.growth.pos t.reserve]

/-- Both coefficients use exactly the same outer amplitude. -/
theorem coefficient {A b B c : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 ≤ B)
    (hu : B ≤ A * leg ν (wallRadius r N α h x) / leg ν (Scale.radius r N x))
    (hl : b * omega α h N * leg ν (wallRadius r N α h x) / leg ν (trialRadius r N α h x) ≤ c) :
    (B / c)^2 ≤ (A / b)^2 * N^(-sigma α h / 4) := by
  have hs := leg_pos t.growth.free (Scale.radius r N x)
  have hw := leg_pos t.growth.free (wallRadius r N α h x)
  have hy := leg_pos t.growth.free (trialRadius r N α h x)
  have hf := omega_pos t.pos α h
  have he := div_le_div₀ (by positivity) hu (by positivity) hl
  have hc := lt_of_lt_of_le (by positivity) hl
  refine (pow_le_pow_left₀ (div_nonneg hB hc.le) he 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t.read_bound (sq_nonneg (A/b)))
  rw [← leg_sq t.growth.free (trialRadius ..),← leg_sq t.growth.free (Scale.radius ..)]
  exact le_of_eq (by field_simp)

end Level

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
end
