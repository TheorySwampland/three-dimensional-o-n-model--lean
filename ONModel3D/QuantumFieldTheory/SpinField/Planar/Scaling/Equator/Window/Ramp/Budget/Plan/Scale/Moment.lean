module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Precision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trial strength at the first failed level is charged by the
probability of reaching that level. The terminal branch has no reading.
The strength is expressed in the same outer magnetic unit as the panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Finset NonGaussian Threshold

def trialWeight (ν : State) (r : ℕ) (N α h x : ℝ) :=
  omega α h N / leg ν (trialRadius r N α h x)

def moment (ν : State) (r : ℕ) (N α h : ℝ) (f : ℕ) :=
  ∑ i ∈ range f, exitMass α h (Q ν r N) (D ν r N) N i * trialWeight ν r N α h (i*h)^2

variable {ν : State} {α C N h x : ℝ} {r R J f : ℕ}

theorem Level.weighted (t : Level ν α C N h r x) :
    N^(-k α (Q ν r N) (D ν r N) x) * trialWeight ν r N α h x ^ 2 ≤
      N^(epsilon α/3) / axial ν r := by
  have hg := axial_pos t.growth.free
  have ht : trialWeight ν r N α h x ^ 2 * axial ν r =
      omega α h N ^ 2 * N^(Q ν r N (x+sigma α h)) := by
    rw [trialWeight,div_pow,leg_sq t.growth.free,trialRadius,Q,
      Real.rpow_logb t.pos t.large.ne' (div_pos (hg _) (hg _))]
    ring
  rw [le_div_iff₀ (hg r),mul_assoc,ht,omega,← Real.rpow_mul_natCast t.pos.le,
    ← Real.rpow_add t.pos,← Real.rpow_add t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  have hd := (t.increment le_rfl t.start).relative
  rw [t.profile.start,t.profile.base] at hd
  have hl := t.increment t.start t.order.1.le
  have h₁ := mul_nonneg t.growth.pos.le t.reserve.le
  have h₂ := mul_le_mul_of_nonneg_right (epsilon_le t.growth.pos t.growth.small) t.start
  have h₃ : h ≤ 1 := by linarith only [t.start,t.finish]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (epsilon_pos t.growth.pos).le
  unfold k
  push_cast
  linarith only [hd,hl.relative,hl.harmonic,h₁,h₂,h₄,sigma_eq α h,t.reserve,
    mul_nonneg t.growth.pos.le t.start]

namespace Resolution

variable (t : Resolution ν α C N (step J) r)
include t

theorem moment_inner (s : Stop α J (Q ν r N) (D ν r N) f) :
    moment ν r N α (step J) f ≤ J * (N^(epsilon α/3) / axial ν r) := by
  have hn := t.pos
  have ha := axial_pos t.growth.free r
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.index) (by positivity))
  rw [show (f:ℝ) * (N^(epsilon α/3) / axial ν r) =
    ∑ _i ∈ range f, N^(epsilon α/3) / axial ν r by rw [sum_const,card_range,nsmul_eq_mul]]
  apply sum_le_sum
  intro i hi
  refine le_trans ?_ (t.level s (mem_range.mp hi)).weighted
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_of_le_one_right (survive_pos t.pos ..).le
    (sub_le_self _ (keep_pos t.pos ..).le)

theorem moment_outer (s : Stop α J (Q ν r N) (D ν r N) f) (he : (R:ℝ)/r = N) :
    moment ν r N α (step J) f ≤ J * (N^(-Q ν r N 1 + epsilon α/3) / axial ν R) := by
  have h₁ : radius r N 1 = R := by rw [← he,radius_one t.inner]
  have hg := axial_pos t.growth.free R
  have hr := axial_pos t.growth.free r
  refine (t.moment_inner s).trans_eq ?_
  rw [Real.rpow_add t.pos,Real.rpow_neg t.pos.le,Q,h₁,
    Real.rpow_logb t.pos t.large.ne' (div_pos hr hg)]
  field_simp

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
