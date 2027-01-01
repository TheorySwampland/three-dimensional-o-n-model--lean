module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Sample.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Prepare the center and the distant scalar on the same sample. Every lower threshold is fixed before choosing an active direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Lattice (ChartData chartDecay chartDecay_pos)
open Source.Insertion (driveTest)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Sampling

variable {g : Primitive.Control} {u : Ultrafilter ℕ} {F : ℕ → Frame} {w : ℕ → Lattice.Window}
    {m q a : ℕ → ℝ} {A c d B b ε J r U C D p t s l : ℝ} {n : ℕ}
    {S : Schedule ν B}


namespace Trial

variable (h : Trial u ν F w a q m g A d)
include h

theorem prepared (P : Pricing ν B) :
    ∀ᶠ i in u, Cloud.Prepared P (F i) (w i).v := by
  have ht := h.right.const_mul P.U
  rw [mul_zero] at ht
  filter_upwards [h.setup.top.eventually_ge_atTop 0,h.setup.smooth,
    h.fine.eventually (eventually_ge_atTop (P.size:ℝ)),ht.eventually_le_const one_pos,
    h.right.eventually_le_const (by norm_num : (0:ℝ)<1/8),h.slice] with i hi hi' hj hk hl hs
  refine ⟨h.setup.state i,hi,hi',hj,?_,by linarith only [hl]⟩
  have hp := (exp_pos _).trans_le hs.scale
  refine (mul_le_mul_of_nonneg_left hs.small (by linarith only [P.spin.size] : 0 ≤ P.U)).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left hp.le hk

theorem fit (hC : S.C = g.cost) (hb : 0 < b) (n : ℕ) (J : ℝ) :
    ∀ᶠ i in u, Scale.Fit S n (F i) (w i) b (a i) (q i) (g.c*m i) J := by
  have ht := tendsto_exp_atTop.comp h.setup.top
  have he := mul_pos (show 0 < S.T.margin by linarith only [S.T.margin_ge]) hb
  filter_upwards [h.slice,h.prepared S.P,h.small.eventually_le_const (half_pos S.exponent.1),
    h.left.eventually_le_const hb,h.order,(ht.const_mul_atTop he).eventually_ge_atTop
      (max 1 (n:ℝ)),h.setup.limit.eventually_le_const (by norm_num : (0:ℝ)<1/10^10),
    ht.eventually_ge_atTop (S.P.n:ℝ),ht.eventually_ge_atTop J] with i hi hp hs hu hv hx hf hn hj
  refine ⟨by rw [hC]; exact hi,hp,hs,h.smooth i,⟨hv,hu⟩,hv.trans hu,hx,hf,?_,hj⟩
  rw [one_mul]
  exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil _))



theorem watch (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ R ∈ Icc (1:ℝ) (4*(w i).L), 10^8 ≤ R → g.cost*10^33 ≤ R^ε →
      Remove.Watch (F i) (a i) R ε ∧ (w i).v ≤ R^(-A) := by
  have ht := tendsto_exp_atTop.comp h.setup.top
  have hm := tendsto_exp_neg_atTop_nhds_zero.comp (h.top.const_mul_atTop g.rate)
  filter_upwards [h.slice,h.primitive,h.range,h.small.eventually_le_const hε,
    ht.eventually_ge_atTop (10^8),hm.eventually_le_const (by norm_num : (0:ℝ)<1/100000)]
    with i hi hp hr hs he hl R hR hb hc
  exact ⟨Remove.Observer.watch ⟨hp,he,hl,hb,(hr _ hR).1,hi.size,g.cost_pos.le,
    ⟨h.sign i,hs⟩,hc⟩,(hr _ hR).2⟩

end Trial


end Sampling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
