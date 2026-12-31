module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One bound for both holes and all sites sampled by the
logarithmic test. The outer flux has its own budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Reference (threshold)
open Rigid.Special.Source.Reference renaming spread → spanBound

variable {F : Frame} {T : Rate F.ν} {ν : State} {B C D K P L u s v r x a H b : ℝ}

def tracePrice (F : Frame) (T : Rate F.ν) (B C D K H a x u b L : ℝ) :=
  let d := traceRadius (-B)
  let J := traceBudget K B d
  F.innerCost T D J d H (traceBudget K B 1 * 64^2 / u^2 * (C*exp (-x))) u L +
    D^2*T.E.B*J*F.traceFee T C a x d*dyadicCost (T.E.α/2)*b^(T.E.α/2)

theorem WindowPrice.uniform (p : WindowPrice ν K) (hF : F.ν = ν)
    (ht : threshold 64 (-B) ≤ F.t) (hs : |s| ≤ B) (hv : |v| ≤ 1)
    (h : F.Chain T C a r x u b) (hu : 0 < u) (hb : u ≤ b)
    (hm : 64*(T.E.c:ℝ)*b ≤ traceRadius (-B)) (hr : r ≤ T.E.α/2)
    (he : exp (-(x/2)) ≤ u) (hD : 0 < D) (hc : Gap.Compact.ProductControl F.ν D)
    (hf : Count.Local F.ν T.E.α (4096*Count.inner (exp F.t) u) (F.flux u) H)
    (hL : spanBound B + 32*b ≤ L) (ho : |F.traceRatio (F.tracePoint s v) (F.flux L)| ≤ P) :
    |F.traceError L b (F.tracePoint s v) + F.traceVelocity u (F.tracePoint s v) / 2| ≤
      P + F.tracePrice T B C D K H a x u b L := by
  let d := traceRadius (-B)
  have hd := traceRadius_pos (-B)
  have hh := h u ⟨le_rfl,hb⟩ u ⟨le_rfl,by linarith only [hu]⟩
  have hc' := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 64*(T.E.c:ℝ))).trans hm
  have hu' : u ≤ d := (le_mul_of_one_le_left hu.le (show 1 ≤ 64*(T.E.c:ℝ) by
    have hi : (16:ℝ) ≤ T.E.c := by exact_mod_cast T.E.size
    linarith only [hi])).trans hc'
  have hR := hh.prepared.room
  have hR' : 2 ≤ d*exp F.t := (le_trans (by norm_num : (2:ℝ) ≤ 128) hR).trans
    (mul_le_mul_of_nonneg_right hu' (exp_pos _).le)
  obtain ⟨hw,hl,hh'⟩ := p.interval hF ht hs hv hd le_rfl hR'
  have hi := (p.interval hF ht hs hv (show 0 < u/64 by positivity)
    ((div_le_self hu.le (by norm_num)).trans hu') (by linarith only [hR])).1
  have hd' : 8*u ≤ ‖F.position (F.tracePoint s v)‖ := by
    unfold d at hu'
    linarith only [hl,hu',hu]
  have ht' := traceEquation hD hc hh hf hd hc' hw hi (traceBudget_nonneg ..) hd'
    (by linarith only [hh',hL,hu,hb]) ho
  rw [traceBudget_inner hu] at ht'
  exact (h.calibrate hu hb hd hm hr he hc hw (traceBudget_nonneg ..)
    (by linarith only [hh',hL]) ht').trans_eq (add_assoc ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
