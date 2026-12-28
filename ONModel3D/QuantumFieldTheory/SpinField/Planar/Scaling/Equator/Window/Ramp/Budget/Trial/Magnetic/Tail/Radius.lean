module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Small
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous large readings via signed coordinate sums

The absolute product on a prescribed set of windows is bounded by
an even moment of one signed sum, followed by a sum over the four
possible pairs of signs at each window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

def radius (j : Tag) (σ : Channel.Field) : ℝ := |leg j 0 σ| + |leg j 1 σ|

theorem continuous_radius (j : Tag) : Continuous (radius j) :=
  (continuous_leg j 0).abs.add (continuous_leg j 1).abs

theorem radius_nonneg (j : Tag) (σ : Channel.Field) : 0 ≤ radius j σ :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem norm_le_radius (j : Tag) (σ : Channel.Field) :
    ‖Relay.reading j.2.1 j.2.2 σ‖ ≤ radius j σ := by
  let u : EuclideanSpace ℝ (Fin 2) := Relay.reading j.2.1 j.2.2 σ
  have h : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change ‖u‖ ≤ |u 0| + |u 1|
  nlinarith [norm_nonneg u,abs_nonneg (u 0),abs_nonneg (u 1),
    mul_nonneg (abs_nonneg (u 0)) (abs_nonneg (u 1)),sq_abs (u 0),sq_abs (u 1)]

def direction (j : Tag) (σ : Channel.Field) : Relay.Bit :=
  fun i => decide (0 ≤ leg j i σ)

theorem direction_mul (j : Tag) (σ : Channel.Field) (i : Fin 2) :
    Relay.answer (direction j σ) i * leg j i σ = |leg j i σ| := by
  by_cases h : 0 ≤ leg j i σ
  · simp [direction,Relay.answer,Relay.sign,h,abs_of_nonneg h]
  · simp [direction,Relay.answer,Relay.sign,h,abs_of_neg (lt_of_not_ge h)]

def signed (S : Finset Tag) (y : ↥S → Relay.Bit) (σ : Channel.Field) : ℝ :=
  (4 / S.card) * ∑ x : Index S, Relay.answer (y x.1) x.2 * leg (source S x) x.2 σ

theorem continuous_signed (S : Finset Tag) (y : ↥S → Relay.Bit) : Continuous (signed S y) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_leg _ _))

theorem signed_direction (S : Finset Tag) (σ : Channel.Field) :
    signed S (fun j => direction j.val σ) σ = (∑ j ∈ S, 4 * radius j σ) / S.card := by
  simp only [signed,Fintype.sum_prod_type,source,direction_mul,Fin.sum_univ_two,
    ← mul_sum]
  rw [div_mul_eq_mul_div]
  exact congrArg (fun t : ℝ => 4 * t / S.card) (sum_coe_sort S (fun j => radius j σ))

def large (S : Finset Tag) (q : ℕ) (σ : Channel.Field) : ℝ :=
  ∏ j ∈ S, (4 * radius j σ) ^ q

theorem continuous_large (S : Finset Tag) (q : ℕ) : Continuous (large S q) :=
  continuous_finsetProd S fun j _ => (continuous_const.mul (continuous_radius j)).pow q

theorem large_nonneg (S : Finset Tag) (q : ℕ) (σ : Channel.Field) : 0 ≤ large S q σ :=
  prod_nonneg fun _ _ => pow_nonneg (mul_nonneg (by norm_num) (radius_nonneg ..)) _

theorem large_le {S : Finset Tag} (hne : S.Nonempty) (q : ℕ) (hq : Even q)
    (σ : Channel.Field) :
    large S q σ ≤ ∑ y : ↥S → Relay.Bit, signed S y σ ^ (q * S.card) := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have ht (j : Tag) : 0 ≤ 4 * radius j σ := mul_nonneg (by norm_num) (radius_nonneg ..)
  have h := Real.geom_mean_le_arith_mean S (fun _ => 1) (fun j => 4 * radius j σ)
    (fun _ _ => zero_le_one) (by simpa using hn) (fun j _ => ht j)
  simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul] at h
  have hp : 0 ≤ ∏ j ∈ S, 4 * radius j σ := prod_nonneg fun j _ => ht j
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h S.card
  rw [Real.rpow_inv_natCast_pow hp (card_pos.mpr hne).ne'] at h'
  refine le_trans ?_ (single_le_sum (f := fun y => signed S y σ ^ (q * S.card))
    (fun _ _ => (hq.mul_right _).pow_nonneg _) (mem_univ fun j => direction j.val σ))
  rw [signed_direction,large,prod_pow,Nat.mul_comm q,pow_mul]
  exact pow_le_pow_left₀ hp h' q

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
