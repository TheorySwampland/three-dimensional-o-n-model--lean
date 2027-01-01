module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the annular increment is tested in a small dose. At radii beyond A its volume times the source height is at most one, even for a large source core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}

theorem dose (hA : 1 ≤ A) (hk : A ≤ k) : A*k^(-5/4:ℝ) ∈ Ioc (0:ℝ) 1 := by
  have ha := zero_lt_one.trans_le hA
  have hp := ha.trans_le hk
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right hk (by positivity :
    0 ≤ k^(-5/4:ℝ))).trans ?_⟩
  have ht := rpow_le_rpow_of_exponent_le (hA.trans hk) (by norm_num : (-5/4:ℝ) ≤ -1)
  exact (mul_le_mul_of_nonneg_left ht hp.le).trans_eq (by rw [rpow_neg_one,mul_inv_cancel₀ hp.ne'])

variable (h : Setup F f A B C D J R p n d)
include h

theorem Setup.band (hk : A ≤ k) (hw : w ∈ Icc k (2*k)) :
    Paid (box (screen F k-1)) (F.site (F.removed k 0 f)) (extra F f k w)
      (D * (A*k^(-5/4:ℝ))) := by
  have e : Window F k := ⟨h.setting.length,h.unit.trans hk,h.setting.smooth⟩
  have hp := zero_lt_one.trans_le e.scale
  have hg := h.source.band F 0 hp hw.1
  have hd := Frame.band_sites hp hw (by linarith only [e.large]) e.tolerance 0 f
  have hh : F.CoversField (F.band k w 0 f) (box (screen F k-1)) := hd.mono e.enclosed
  apply Paid.direct ((Frame.covered_weight e.smooth.1 hg.toCompactSource).sub
    (.of_continuous continuous_const))
  · intro σ τ he
    exact congrArg (fun x => x-1) (hh.weight_support e.smooth.1 hg.integrable he)
  intro Ω hΩ
  have ha := zero_lt_one.trans_le h.unit
  have ht : 0 ≤ F.t := one_le_exp_iff.mp (le_trans (by norm_num) e.length)
  have hs : F.ρ ∈ Ioc (0:ℝ) 1 := ⟨e.smooth.1,e.smooth.2.trans (by norm_num)⟩
  have hb := h.floor
  refine h.allow rfl ht hs (h.source.removed F k 0) hg.toCompactSource hg.nonneg k e.scale _
    (dose h.unit hk) ?_ 0 (fun y hy => (Band.placement hp hw _ _ _ y hy).2) Ω (hh.mono hΩ)
  intro y
  by_cases hy : F.band k w 0 f y = 0
  · rw [hy,mul_zero]; positivity
  have he := (Band.placement hp hw F f 0 y hy).1
  rw [Frame.position_zero,dist_zero_right] at he
  have hl := rpow_le_rpow_of_nonpos hp (he.trans (le_add_of_nonneg_left zero_le_one))
    (by norm_num : -(17/4:ℝ) ≤ 0)
  refine (mul_le_mul_of_nonneg_left ((Band.upper h.source F 0 k w y).trans
    ((h.thin y).trans (mul_le_mul_of_nonneg_left hl ha.le))) (pow_nonneg hp.le 3)).trans ?_
  rw [mul_left_comm (k^3),← rpow_natCast,← rpow_add hp]
  norm_num
  exact le_mul_of_one_le_left (by positivity) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel
end
