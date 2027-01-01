module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.ShellPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer once at the square root radius and divide by the mass of the full source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N P R T U a b d k p q s u v w ε : ℝ}

namespace Core

open Source.Tail.Outer (field)
open Source.Tail.Center (signal)
variable {B₀ W : ℝ} {n m v₀ : ℕ}
    (h : Core F R z f X Y B C H M P)
    (e : Center.Chain F (field F R z f) X Y z B₀ M (F.mass f) L P p W D R T n m v₀)
include h e

theorem start (ht : T ≤ R^(1/2:ℝ)) :
    |signal F (field F R z f) X Y z (R^(1/2:ℝ))| ≤
      W * 20000^p * M * P * R^(-(1/2:ℝ)) * F.mass f := by
  have hR := zero_lt_one.trans_le h.big
  have hs := one_le_rpow h.big (by norm_num : (0:ℝ) ≤ 1/2)
  have hu : R^(1/2:ℝ) ≤ R / T := by
    rw [le_div_iff₀ (zero_lt_one.trans_le e.setting.pos)]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
    rw [← rpow_add hR]
    norm_num
  have hx := e.extend hs hu (e.center.basic ⟨e.setting.length,hs,e.setting.smooth⟩)
  have hm := h.charged.here.nonneg
  have hy := (prediction_nonneg ..).trans h.price
  have hw := e.cost
  have hj := h.unit_mass
  have hb : (R^(1/2:ℝ))^p * R^(-p) ≤ R^(-(1/2:ℝ)) := by
    rw [← rpow_mul hR.le,← rpow_add hR]
    exact rpow_le_rpow_of_exponent_le h.big (by linarith only [e.exponent.1])
  exact hx.trans ((le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ W * 20000^p * M * P * F.mass f)).trans_eq (by ring)))

theorem compare (ha : Price.Rate A) (hc : 1 ≤ C) (ht : T ≤ R^(1/2:ℝ)) :
    |F.mean f (X * F.mask (Outer.hole R) z f (shift z Y))| ≤
      (Center.total*D*A*C + W*20000^p)*M*P*R^(-(1/2:ℝ)) := by
  have hm := zero_lt_one.trans_le h.unit_mass
  have hh := h.shell_sum e ha hc
  have hb := h.start e ht
  change |Expansion.raw F f _ / F.mass f| ≤ _
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_comm X,
    Expansion.remove_left h.smooth.1 h.source.toCompactSource,mul_comm _ X]
  have hu := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hh)
  exact (hu.trans (add_le_add le_rfl hb)).trans_eq (by ring)

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
