module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The open box near a wall uses a fixed fraction of the clearance, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Scale

section

variable {β : ℝ}

open NonGaussian Threshold

variable {ν : State} {α C N h K x : ℝ} {r R : ℕ}

namespace Resolution
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution

variable (t : Resolution β ν α C N h r)
include t

theorem inner_room {p : ℕ} (hp : 1 ≤ p) (he : (R:ℝ)/r = N)
    (hr : N^(4*p) ≤ R) (hk : K ≤ N) : K * N^(sigma α h) ≤ r := by
  have h₁ : sigma α h ≤ 1 := by
    linarith only [t.narrow,t.fine,epsilon_le t.growth.pos t.growth.small,t.growth.small]
  have h₂ := mul_le_mul hk (Real.rpow_le_self_of_one_le t.large.le h₁)
    (Real.rpow_nonneg t.pos.le _) t.pos.le
  refine h₂.trans (le_of_mul_le_mul_right ?_ t.pos)
  rw [← outer_eq t.inner he,← sq,← pow_succ]
  exact (pow_le_pow_right₀ t.large.le (by omega : 2+1 ≤ 4*p)).trans hr

theorem near (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r) (hx : 0 ≤ x) :
    let i := nearRadius r N α h K x
    1 ≤ i ∧ i ≤ Scale.radius r N x ∧ (Scale.radius r N x : ℝ) / i ≤ 2*K * N^(sigma α h) := by
  let i := nearRadius r N α h K x
  have hp := zero_lt_one.trans_le hk
  have hs := Real.rpow_pos_of_pos t.pos (sigma α h)
  have h₁ : 1 ≤ (r:ℝ) * N^(x-sigma α h) / K := by
    rw [Real.rpow_sub t.pos,← mul_div_assoc,one_le_div hp,le_div_iff₀ hs]
    exact hr.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow t.large.le hx))
  have hi : 1 ≤ i := (Nat.one_le_floor_iff _).mpr h₁
  refine ⟨hi,Nat.floor_mono ?_,?_⟩
  · refine (div_le_self (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.pos.le _)) hk).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.large.le
      (sub_le_self _ t.reserve.le)) (Nat.cast_nonneg _)
  · have h₂ : (r:ℝ) * N^(x-sigma α h) / K / 2 < i := Nat.div_two_lt_floor h₁
    rw [Real.rpow_sub t.pos,← mul_div_assoc,div_lt_iff₀ (by norm_num),
      div_lt_iff₀ hp,div_lt_iff₀ hs] at h₂
    rw [div_le_iff₀ (Nat.cast_pos.mpr hi)]
    exact (radius_bound t.inner t.large.le hx).2.trans (h₂.le.trans_eq (by ring))

theorem near_magnetic (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Threshold.axial ν (nearRadius r N α h K x) ≤
      C^2 * (2*K)^2 * N^(2*sigma α h) * Threshold.axial ν (Scale.radius r N x) := by
  obtain ⟨hi,hi',hi''⟩ := t.near hk hr hx
  have ha := t.growth.magnetic_upper hi hi' (radius_mono r t.large.le hx')
  have hb := (one_le_div (Nat.cast_pos.mpr hi : 0 < (nearRadius r N α h K x : ℝ))).mpr
    (Nat.cast_le.mpr hi')
  have hc := Real.rpow_le_rpow_of_exponent_le hb
    (show 3/2-2*α ≤ 2 by linarith only [t.growth.pos])
  rw [Real.rpow_two] at hc
  rw [← div_le_iff₀ (Row.axial_pos t.growth.free _)]
  refine ha.trans ((mul_le_mul_of_nonneg_left (hc.trans
    (pow_le_pow_left₀ (zero_le_one.trans hb) hi'' 2)) (sq_nonneg C)).trans_eq ?_)
  rw [mul_pow,← Real.rpow_mul_natCast t.pos.le,Nat.cast_two,mul_comm (sigma α h),mul_assoc]

end Resolution

theorem Level.gaussian (t : Level β ν α C N h r x) (he : (R:ℝ)/r = N)
    (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r) :
    whiteCost ν R r N α h K x ≤ C^3 * (2*K)^2 *
      N^(d α (D ν r N) - 3 + 2*epsilon α + 3*x - Q ν r N x + 3*h + 2*sigma α h) := by
  have hn := t.pos
  have hw := density_pos t.growth.free α t.inner (outer_pos t.inner he t.large.le)
  let M := C^2 * (2*K)^2 * N^(2*sigma α h)
  have hm : 0 ≤ M := by unfold M; positivity
  calc
    _ ≤ whitePrice ν α R r * (((r:ℝ)*N^(x+h))^3 * (M * Threshold.axial ν (Scale.radius r N x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (t.near_magnetic hk hr t.start t.start_le_one) (by positivity)) hw.le
    _ = M * (whitePrice ν α R r * (((r:ℝ)*N^(x+h))^3 * Threshold.axial ν (Scale.radius r N x))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (t.growth.density_bound t.inner he t.large (outer_radius t.inner he).ge (x+h) x) hm).trans_eq (by
        unfold M
        rw [mul_mul_mul_comm,← Real.rpow_add hn]
        ring_nf)

end

section

variable {β : ℝ}

open Finset

variable {ν : State} {α C N x K : ℝ} {r R J f : ℕ}

theorem Level.discounted (t : Level β ν α C N (step J) r x)
    (s : Stop α J (Q ν r N) (D ν r N) f) (hx : x ≤ f * step J)
    (he : (R:ℝ)/r = N) (hk : 1 ≤ K) (hr : K * N^(sigma α (step J)) ≤ r) :
    whiteCost ν R r N α (step J) K x ≤ allowance α C K N ∧
    N^(d α (D ν r N) - k α (Q ν r N) (D ν r N) x) *
      whiteCost ν R r N α (step J) K x ≤ allowance α C K N := by
  have hg := t.gaussian he hk hr
  have hC := t.growth.constant_pos
  have hm := s.margin_bound t.start hx
  have hs : 3 * step J + 2 * sigma α (step J) ≤ margin α / 2 := by
    have hf := t.fine
    unfold margin
    unfold epsilon at hf
    linarith only [hf,t.narrow,t.width]
  unfold allowance
  constructor
  · exact hg.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      t.large.le (by linarith only [hm.1,hs])) (by positivity))
  · refine (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg t.pos.le _)).trans ?_
    rw [mul_left_comm,← Real.rpow_add t.pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      t.large.le (by linarith only [hm.2.1,hs])) (by positivity)

theorem Resolution.restore_sum (t : Resolution β ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f)
    (he : (R:ℝ)/r = N) (hk : 1 ≤ K) (hr : K * N^(sigma α (step J)) ≤ r) :
    (∑ i ∈ range f, N^(d α (D ν r N)) * survive α (step J) (Q ν r N) (D ν r N) N i *
      whiteCost ν R r N α (step J) K (i * step J)) ≤ J * allowance α C K N := by
  have hC := t.growth.constant_pos
  have hn := t.pos
  have hp : 0 ≤ allowance α C K N := by unfold allowance; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.index) hp)
  rw [show (f:ℝ) * allowance α C K N = ∑ _i ∈ range f, allowance α C K N by
    rw [sum_const,card_range,nsmul_eq_mul]]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hx := (le_add_of_nonneg_right t.width.le).trans (s.active hi').2
  rw [survive,← Real.rpow_add hn,← sub_eq_add_neg]
  exact ((t.level s hi').discounted s hx he hk hr).2

end

section

variable {β : ℝ}

open Filter

variable {ν : State} {α C N h x A K B c δ e : ℝ} {r : ℕ}

namespace Level
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Level

variable (t : Level β ν α C N h r x)
include t

theorem keep_half : keep α h (Q ν r N) (D ν r N) N x ≤ 1/2 := by
  refine (t.profile.keep_bound t.large.le t.start t.finish).2.trans ?_
  rw [Real.rpow_neg t.pos.le,one_div]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos t.pos _) two_pos).mpr
    (t.two.trans (Real.rpow_le_rpow_of_exponent_le t.large.le
      (by linarith only [t.narrow,t.reserve])))

theorem promote (hu : ResponseThreshold α h A K N)
    (hb : (B/c)^2 ≤ A * N^(-sigma α h / 4))
    (hl : δ ≤ K * keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/4))
    (he : e^2 ≤ K * keep α h (Q ν r N) (D ν r N) N x * N^(-(epsilon α*h)/4)) :
    128 * (B/c)^2 ≤ 1 - keep α h (Q ν r N) (D ν r N) N x ∧
    100 * δ + 128 * (B/c)^2 * e^2 ≤ keep α h (Q ν r N) (D ν r N) N x := by
  let p := keep α h (Q ν r N) (D ν r N) N x
  have hp := keep_pos t.pos α h (Q ν r N) (D ν r N) x
  have hs : 0 < N^(sigma α h/4) := Real.rpow_pos_of_pos t.pos _
  have ht : 0 < N^(epsilon α*h/4) := Real.rpow_pos_of_pos t.pos _
  have h₁ : 128 * (B/c)^2 ≤ 1/2 := by
    rw [neg_div,Real.rpow_neg t.pos.le,← div_eq_mul_inv] at hb
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 128)).trans
      (by rw [← mul_div_assoc,div_le_iff₀ hs]; linarith only [hu.trial])
  have h₂ : K * p * N^(-(epsilon α*h)/4) ≤ p/200 := by
    rw [neg_div,Real.rpow_neg t.pos.le,← div_eq_mul_inv,div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right hu.wall (show 0 ≤ p from hp.le)]
  refine ⟨by linarith only [h₁,t.keep_half],?_⟩
  have h₃ := mul_le_mul h₁ (he.trans h₂) (sq_nonneg e) (by norm_num)
  change 100 * δ + _ ≤ p
  linarith only [h₃,hl.trans h₂,show 0 < p from hp]

end Level

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
end
