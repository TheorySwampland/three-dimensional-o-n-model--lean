module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Fisher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The trial strength at the first failed level is charged by the
probability of reaching that level, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Scale

section

variable {β : ℝ} {T : ℕ}

open Finset NonGaussian Threshold

variable {ν : State} {α C N h x : ℝ} {r R J f : ℕ}

theorem Level.weighted (t : Level β ν α C N h r x) :
    N^(-k α (Q ν r N) (D ν r N) x) * trialWeight ν r N α h x ^ 2 ≤
      N^(epsilon α/3) / Threshold.axial ν r := by
  have hg := Row.axial_pos t.growth.free
  have ht : trialWeight ν r N α h x ^ 2 * Threshold.axial ν r =
      omega α h N ^ 2 * N^(Q ν r N (x+sigma α h)) := by
    rw [trialWeight,div_pow,leg_sq t.growth.free,trialRadius,Q,
      Real.rpow_logb t.pos t.large.ne' (div_pos (hg _) (hg _))]
    ring
  rw [le_div_iff₀ (hg r),mul_assoc,ht,omega,← Real.rpow_mul_natCast t.pos.le,
    ← Real.rpow_add t.pos,← Real.rpow_add t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  have hd := (t.increment le_rfl t.start t.start_le_one).relative
  rw [t.profile.start,t.profile.base] at hd
  have hl := t.increment t.start t.order.1.le t.half
  have h₁ := mul_nonneg t.growth.pos.le t.reserve.le
  have h₂ := mul_le_mul_of_nonneg_right (epsilon_le t.growth.pos t.growth.small) t.start
  have h₃ : h ≤ 1 := by linarith only [t.start,t.finish]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (epsilon_pos t.growth.pos).le
  unfold k
  push_cast
  linarith only [hd,hl.relative,hl.harmonic,h₁,h₂,h₄,sigma_eq α h,t.reserve,
    mul_nonneg t.growth.pos.le t.start]

namespace Resolution
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution

variable (t : Resolution β ν α C N (step J) r)
include t

theorem moment_inner (s : Stop α J (Q ν r N) (D ν r N) f) :
    moment ν r N α (step J) f ≤ J * (N^(epsilon α/3) / Threshold.axial ν r) := by
  have hn := t.pos
  have ha := Row.axial_pos t.growth.free r
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.index) (by positivity))
  rw [show (f:ℝ) * (N^(epsilon α/3) / Threshold.axial ν r) =
    ∑ _i ∈ range f, N^(epsilon α/3) / Threshold.axial ν r by rw [sum_const,card_range,nsmul_eq_mul]]
  apply sum_le_sum
  intro i hi
  refine le_trans ?_ (t.level s (mem_range.mp hi)).weighted
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_of_le_one_right (survive_pos t.pos ..).le
    (sub_le_self _ (keep_pos t.pos ..).le)

theorem moment_outer (s : Stop α J (Q ν r N) (D ν r N) f) (he : (R:ℝ)/r = N) :
    moment ν r N α (step J) f ≤ J * (N^(-Q ν r N 1 + epsilon α/3) / Threshold.axial ν R) := by
  have h₁ : Scale.radius r N 1 = R := by rw [← he,radius_one t.inner]
  have hg := Row.axial_pos t.growth.free R
  have hr := Row.axial_pos t.growth.free r
  refine (t.moment_inner s).trans_eq ?_
  rw [Real.rpow_add t.pos,Real.rpow_neg t.pos.le,Q,h₁,
    Real.rpow_logb t.pos t.large.ne' (div_pos hr hg)]
  field_simp

end Resolution

end

section

variable {β : ℝ} {T : ℕ}

open Finset NonGaussian Threshold

variable {ν : State} {α C N : ℝ} {r R J f n : ℕ}

theorem Resolution.factor_bound (t : Resolution β ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f) (he : (R:ℝ)/r = N) :
    factor ν R r N α J f ≤ J * C * N^(-(2*epsilon α)/3) := by
  have hR := outer_pos t.inner he t.large.le
  have hR' := (Nat.cast_pos.mpr hR : 0 < (R:ℝ))
  have ha := Row.axial_pos t.growth.free R
  have hp := precision_pos t.growth.free α t.inner hR
  have hb := Row.boxSum_pos t.growth.free R
  have hn := t.pos
  have hu := mul_le_mul_of_nonneg_left (t.moment_outer s he)
    (by positivity : 0 ≤ N^(d α (D ν r N)) / (R:ℝ)^3)
  have hv := div_le_div_of_nonneg_right (t.growth.volume hR (outer_radius t.inner he).ge).2 hp.le
  refine (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq ?_
  have hq := precision_eq t.growth.free α t.inner (t.large.trans_eq he.symm)
  rw [he] at hq
  rw [hq]
  calc
    _ = J * C * (N^(d α (D ν r N)) * N^(-Q ν r N 1 + epsilon α / 3) /
          N^(Scale.m α (Q ν r N) (D ν r N))) := by field_simp
    _ = _ := by
      rw [← Real.rpow_add hn,← Real.rpow_sub hn,Scale.m]
      ring_nf

theorem Resolution.permutation (t : Resolution β ν α C N (step J) r)
    (s : Stop α J (Q ν r N) (D ν r N) f) (he : (R:ℝ)/r = N)
    (hm : (n:ℝ) ≤ N^3) :
    (∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ * factor ν R r N α J f) ≤
      (1 + 18/epsilon α) * J * C * N^(-epsilon α/2) := by
  rw [← sum_mul]
  have hn := t.pos
  have hC := t.growth.constant_pos
  refine (mul_le_mul_of_nonneg_left (t.factor_bound s he)
    (sum_nonneg fun i _ => inv_nonneg.mpr (Nat.cast_nonneg i))).trans ?_
  refine (mul_le_mul_of_nonneg_right (harmonic_bound t.growth.pos t.large.le hm)
    (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hn]
  ring_nf

end

section

variable {β : ℝ} {T : ℕ}

open NonGaussian Threshold Filter

variable {ν : State} {α C N h x K U : ℝ} {r R J f : ℕ}

theorem Growth.local_volume (a : Growth β ν α C T) (hr : 1 ≤ r) (hT : r ≤ T) :
    boxSum ν r / ((r:ℝ)+1)^3 ≤ C * Threshold.axial ν r := by
  rw [div_le_iff₀ (by positivity)]
  refine (a.volume hr hT).2.trans ?_
  rw [mul_comm _ (Threshold.axial ν r),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_add_of_nonneg_right zero_le_one) 3) (mul_nonneg a.constant_pos.le (Row.axial_pos a.free _).le)

theorem Level.local_price (t : Level β ν α C N h r x)
    (hk : 1 ≤ K) (hr : K * N^(sigma α h) ≤ r)
    (he : (R:ℝ)/r = N) (hU : 0 ≤ U) :
    U * whitePrice ν α R r * boxSum ν (nearRadius r N α h K x) ≤
      U * C * whiteCost ν R r N α h K x := by
  obtain ⟨hi,hj,_⟩ := t.near hk hr t.start
  have hu := (Nat.cast_le.mpr hj : (nearRadius r N α h K x : ℝ) ≤ Scale.radius r N x).trans
    ((radius_bound t.inner t.large.le t.start).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le t.large.le (le_add_of_nonneg_right t.width.le))
      (Nat.cast_nonneg _)))
  have hz := density_pos t.growth.free α t.inner (outer_pos t.inner he t.large.le)
  have hT := hj.trans (radius_mono r t.large.le t.start_le_one)
  have hm := (t.growth.volume hi hT).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3)
      (Row.axial_pos t.growth.free _).le) t.growth.constant_pos.le)
  exact (mul_le_mul_of_nonneg_left hm (mul_nonneg hU hz.le)).trans_eq (by unfold whiteCost; ring)

/-- Here u is the pointwise precision and W the cardinality of the
omitted panel. F contains the fixed prediction constant. -/
theorem Level.fisher (t : Level β ν α C N (step J) r x)
    (s : Stop α J (Q ν r N) (D ν r N) f) (hx : x ≤ f * step J)
    (he : (R:ℝ)/r = N) (hk : 1 ≤ K) (hr : K * N^(sigma α (step J)) ≤ r)
    {u W M F : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M) (hF : 0 ≤ F) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν α R r) (hw : W ≤ M * ((r:ℝ)*N^(x+step J))^3)
    (hc : U * C * allowance α C K N ≤ 1) :
    let i := nearRadius r N α (step J) K x
    u ≤ 1 / boxSum ν i ∧
    W * u * (F * (boxSum ν i / ((i:ℝ)+1)^3)) ≤
      M * U * F * C * whiteCost ν R r N α (step J) K x := by
  let i := nearRadius r N α (step J) K x
  have hC := t.growth.constant_pos
  have hp := Row.boxSum_pos t.growth.free i
  have hn := t.pos
  constructor
  · rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hz hp.le).trans ((t.local_price hk hr he hU).trans
      ((mul_le_mul_of_nonneg_left (t.discounted s hx he hk hr).1
        (mul_nonneg hU hC.le)).trans hc))
  · have hi : 1 ≤ i := (t.near hk hr t.start).1
    have hT : i ≤ Scale.radius r N 1 :=
      (t.near hk hr t.start).2.1.trans (radius_mono r t.large.le t.start_le_one)
    have hy := mul_le_mul hw hz hu (by positivity)
    have hy' := mul_le_mul_of_nonneg_left (t.growth.local_volume hi hT) hF
    exact (mul_le_mul hy hy' (by positivity) ((mul_nonneg (by positivity : 0 ≤ M *
      ((r:ℝ)*N^(x+step J))^3) (hu.trans hz)))).trans_eq (by unfold i whiteCost; ring)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Scale
end
