module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A trial and its outer wall lie strictly between consecutive
levels. Reserve a hundredth of the designed saving at each end, then
make the logarithmic rounding error smaller than these two reserves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Filter

def zeta (α : ℝ) := epsilon α / 100

def sigma (α h : ℝ) := zeta α * h

def omega (α h N : ℝ) := N^(-sigma α h / 4)

structure Resolution (ν : State) (α C N h : ℝ) (r : ℕ) : Prop where
  growth : Growth ν α C
  inner : 1 ≤ r
  large : 1 < N
  width : 0 < h
  fine : h ≤ epsilon α
  room : 4*C ≤ N^(sigma α h / 100)

structure Level (ν : State) (α C N h : ℝ) (r : ℕ) (x : ℝ) : Prop
    extends Resolution ν α C N h r where
  start : 0 ≤ x
  finish : x+h ≤ 1

variable {ν : State} {α C N h x y : ℝ} {r J f i : ℕ}

theorem sigma_pos (ha : 0 < α) (hh : 0 < h) : 0 < sigma α h :=
  mul_pos (div_pos (epsilon_pos ha) (by norm_num)) hh

theorem sigma_eq (α h : ℝ) : 100 * sigma α h = epsilon α * h := by
  unfold sigma zeta
  ring

theorem omega_pos (hn : 0 < N) (α h : ℝ) : 0 < omega α h N := Real.rpow_pos_of_pos hn _

theorem Growth.eventual_resolution (a : Growth ν α C) (hh : 0 < h) (hf : h ≤ epsilon α) :
    ∀ᶠ N : ℝ in atTop, ∀ r : ℕ, 1 ≤ r → Resolution ν α C N h r := by
  have ht : 0 < sigma α h / 100 := div_pos (sigma_pos a.pos hh) (by norm_num)
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop ht).eventually_ge_atTop (4*C)]
    with N hn hc r hr
  exact ⟨a,hr,hn,hh,hf,hc⟩

namespace Resolution

variable (t : Resolution ν α C N h r)
include t

theorem pos : 0 < N := zero_lt_one.trans t.large

theorem reserve : 0 < sigma α h := sigma_pos t.growth.pos t.width

theorem narrow : 100 * sigma α h < h := by
  rw [sigma_eq]
  exact mul_lt_of_lt_one_left t.width (by
    linarith only [epsilon_le t.growth.pos t.growth.small,t.growth.small])

theorem separate : sigma α h < (1-zeta α)*h := by
  rw [sub_mul,one_mul,← sigma]
  linarith only [t.narrow,t.reserve]

theorem tolerance : Real.logb N (4*C) ≤ sigma α h / 100 :=
  (Real.logb_le_iff_le_rpow t.large (mul_pos (by norm_num) t.growth.constant_pos)).mpr t.room

theorem profile : Profile α h (Q ν r N) (D ν r N) := by
  have ha := mul_le_mul_of_nonneg_right (epsilon_le t.growth.pos t.growth.small) t.width.le
  have h₀ : sigma α h / 100 ≤ slack α h := by
    unfold slack
    linarith only [ha,sigma_eq α h,t.reserve]
  exact t.growth.profile t.inner t.large t.width t.fine
    (t.room.trans (Real.rpow_le_rpow_of_exponent_le t.large.le h₀))

theorem increment (hx : 0 ≤ x) (hy : x ≤ y) :
    Increment α (sigma α h / 100) (Q ν r N) (D ν r N) x y := by
  have b := t.growth.increment t.inner t.large hx hy
  exact ⟨(sub_le_sub_left t.tolerance _).trans b.magnetic,
    (sub_le_sub_left t.tolerance _).trans b.relative,
    b.harmonic.trans (add_le_add le_rfl t.tolerance)⟩

theorem two : 2 ≤ N^(sigma α h) := by
  exact (show 2 ≤ 4*C by linarith only [t.growth.constant]).trans
    (t.room.trans (Real.rpow_le_rpow_of_exponent_le t.large.le
      (by linarith only [t.reserve])))

theorem strict (hx : 0 ≤ x) (hy : x + sigma α h ≤ y) :
    radius r N x < radius r N y := by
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

theorem Resolution.level (t : Resolution ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f) (hi : i < f) :
    Level ν α C N (step J) r (i * step J) :=
  ⟨t,(s.active hi).1,((s.active hi).2.trans s.unit)⟩

namespace Level

variable (t : Level ν α C N h r x)
include t

theorem order : x < x + sigma α h ∧ x + sigma α h < x+h-sigma α h ∧ x+h-sigma α h < x+h :=
  ⟨lt_add_of_pos_right _ t.reserve,by linarith only [t.narrow,t.reserve],
    sub_lt_self _ t.reserve⟩

theorem radii :
    radius r N x < radius r N (x+sigma α h) ∧
    radius r N (x+sigma α h) < radius r N (x+h-sigma α h) ∧
    radius r N (x+h-sigma α h) < radius r N (x+h) := by
  have hv := t.start.trans t.order.1.le
  exact ⟨t.strict t.start le_rfl,t.strict hv (by linarith only [t.narrow,t.reserve]),
    t.strict (hv.trans t.order.2.1.le) (by linarith only)⟩

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
