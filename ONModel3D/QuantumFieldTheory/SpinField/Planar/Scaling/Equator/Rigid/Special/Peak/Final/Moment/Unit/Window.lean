module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transfer the actual two-hole window, including the logarithmic count, to the new unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Selection.Speed (spacing)
open scoped Topology

namespace Unit

variable {F : Frame} {B : ℝ}


open Equator.Quiet.Profile.Insertion (Rate dyadicCost dyadicCost_ge)
open Rigid.Special.WallFilter (Reading Polar)

variable {C a p q M u l v b x : ℝ} {T : Rate F.ν}


open Equator.Quiet.Profile.Insertion (Pricing)
open Equator.Quiet.Profile.Insertion.Frame (Shell chain_of_primitive)

variable {g : Primitive.Control} {D L : ℝ} {S : Shell F.ν D g}


theorem pair_window (w : Margin F g M a q p l u B)
    (h : F.PairWindow S M a q l C p L) (hp : 0 < p) (hC : 0 < C)
    (hs : Primitive F.ν F.V (exp F.t) M g.c g.cost q a F.A) (ht : Polar F.V)
    (hv : ∀ i, Reading F.ν (l/64*exp F.t/2) (F.V i)) :
    (frame F B).PairWindow S (M/2) (a*stretch B (2*p)) q (u/B)
      (C + budget S.T g.cost p) p L := by
  have hb := w.positive
  have ha := (exp_pos _).trans_le h.signal
  have hp' := primitive hb w.scaled ha.le g.cost_pos.le hs
  have h₁ := w.chain S.T h.time hp' (mul_pos ha (positive hb q)).le ht hv
  have h₂ : a * distortion B q ≤ a * stretch B (2*p) :=
    mul_le_mul_of_nonneg_left ((distortion_le hb w.power).trans (stretch_double B hp.le)) ha.le
  have h₃ := primitive_more (F := frame F B) hp' g.cost_pos.le h₂
  have h₄ := le_mul_of_one_le_right ha.le (stretch_ge B (show 0 ≤ 2*p by positivity))
  refine ⟨w.ready h.ready,w.chain S.T h.time h₃ (ha.le.trans h₄) ht hv,
    h.slow,div_nonneg h.time zero_le_two,w.signal.trans h₄,w.inner,?_,?_,?_,
    hs.scalar.smul _,?_,?_⟩
  · change F.ρ/B ≤ (u/B)^2
    rw [div_pow,div_le_div_iff₀ hb (sq_pos_of_pos hb)]
    linarith only [mul_le_mul_of_nonneg_right h.smooth (sq_nonneg B),
      mul_le_mul_of_nonneg_right w.smooth hb.le]
  · rw [time hb]
    refine h.large.trans ?_
    rw [← mul_assoc,show Shell.δ*(u/B)*exp F.t*B = Shell.δ*u*exp F.t by field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w.next
      (by norm_num [Shell.δ])) (exp_pos _).le
  · rw [time hb,Count.inner,show u/B/64*(exp F.t*B) = u/64*exp F.t by field_simp]
    exact h.start.trans (Frame.inner_mono F.t w.next)
  · change exp (L-(F.t+log B)) ≤ _
    rw [← sub_sub,exp_sub,exp_log hb]
    exact div_le_div_of_nonneg_right (h.initial.trans w.next) hb.le
  have hm := mul_nonneg g.rate.le h.time
  have he : exp (-(g.c*M)) ≤ a :=
    (exp_le_exp.mpr (by linarith only [hm])).trans h.signal
  have he' : exp (-(g.c*(M/2))) ≤ a :=
    (exp_le_exp.mpr (by linarith only [hm])).trans h.signal
  intro s h₀
  exact calibrated hb h.chain h₁ g.cost_pos hp w.power he he' w.first w.last hC
    w.length h.count s (by linarith only [h₀])

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
