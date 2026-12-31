module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Increment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise clipping converts a first moment comparison into a uniform
budget for any prescribed finite number of moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

open Reflect (partialField)
open Reflect.Trial (payment_mono payment_scale payment_sum)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {L M m n R N r k : ℕ} {c d D κ η : ℝ}
    {t : Tariff} {F : LocalArray A} {v : Site}

private theorem powers (hD : 1 ≤ D) (d : ℝ) (k r : ℕ) :
    (2 * exp (d*r))^k * (D*exp (-(d*(k+1:ℕ)*r))) ≤
      (2*D*exp (-(d/(k+1:ℕ)*r)))^(k+1) := by
  have h : 2^k * D ≤ (2*D)^(k+1) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      (le_self_pow₀ hD (Nat.succ_ne_zero _)) (zero_le_one.trans hD) (by positivity)
  rw [mul_pow,mul_pow _ (exp _) (k+1),← Real.exp_natCast_mul,← Real.exp_natCast_mul,
    mul_mul_mul_comm,← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  congr 2
  push_cast
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {q : ι → Table A} {Y : ι → LocalArray A}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Stable.moments (hs : Stable l q Y k d D) (hk : 0 < k) (hD : 1 ≤ D) :
    Moments l q (fun i => increments (Y i)) k (d/k) (2*D) := by
  obtain _|k := k
  · omega
  intro v r
  filter_upwards [hs v r] with i hi
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hi.2.2
    (by positivity : 0 ≤ (2*exp (d*r))^k)).trans (powers hD d k r))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (hi.1 x).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,mul_zero]
  rw [pow_succ,mul_left_comm (q i v r x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hi.2.1 x h) k)
    (mul_nonneg h.le (abs_nonneg _))

theorem Stable.initial [l.NeBot] (hs : Stable l q Y k d D) (hq : Arrives l q p)
    (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k) (hd : 0 < d) (hD : 1 ≤ D)
    (ht : Trials l q (fun i => increments (Y i)) t) :
    ∃ f, Trial.Whole p f t.M t.core t.start t.K t.k t.c ∧
      Decays p k (d/k/2) (2*D*(1-exp (-(d/k/2)))⁻¹) f := by
  have hD' : 0 < D := zero_lt_one.trans_le hD
  exact Seed.initial hq hp hk (by positivity : 0 < d/(k:ℝ)) (by positivity)
    (hs.moments hk hD) ht

end Seed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
