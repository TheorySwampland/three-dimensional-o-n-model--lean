module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Macroscopic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The microscopic constant grows quadratically in the calibration price even when the two apertures differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


variable {U D p R E t n ε A : ℝ} {W : Source.Lattice.Window}

variable {L : ℝ}
variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K) (y : Range F S f ω a d H r)

def Growth {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (K : ℝ) :=
  ∀ H ≥ (1:ℝ), cost S g.cost H ≤ K*H^2

theorem growth {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) :
    ∃ K > (0:ℝ), Growth S K := by
  obtain ⟨K,hK,h⟩ := S.joint_growth g.cost 1
  refine ⟨K,hK,fun H hH => ?_⟩
  have he := h H hH 1 H ((abs_one).trans_le hH) (abs_of_nonneg (zero_le_one.trans hH)).le
  simp only [one_mul] at he
  refine le_trans ?_ ((le_abs_self _).trans he)
  dsimp only [cost,Shell.joint,joinCost]
  exact add_le_add le_rfl ((zero_mul _).trans_le (mul_self_nonneg _))

include s y

theorem small_range (hr : W.a ≤ r) (hw : S.W*r ≤ 1/8) :
    F.Near S g.cost a q (g.c*M) l W.u W.v r 1 H f ω := by
  obtain ⟨_,hL,-⟩ := s.common
  have hu := s.outer.trans (mul_le_mul_of_nonneg_left hr S.fraction.1.le)
  have hl := s.aperture.trans s.inner
  have hi := hL.interior hl hu
  have hp := pos_of_mul_pos_right (hL.ready.positive.trans_le hi.second) S.fraction.1.le
  have hw' := (mul_le_mul_of_nonneg_right S.wide.2 hp.le).trans hw

  refine ⟨hL.chain,hL.ready,by linarith only [hL.slow,S.reserve,S.holder.1],hL.slow,
    mul_nonneg g.rate.le hL.time,hL.inner,hL.signal,hL.smooth,y.source,zero_le_one,?_,
    y.count,⟨hp,by linarith only [hw']⟩,⟨hl,hu⟩,⟨s.aperture,s.inner.trans hu⟩,
    hw,hi.large,hi.start⟩
  intro j hj x hx
  have hh : 34*S.μ ≤ 1 := by
    have hm := S.fraction.2
    unfold δ at hm
    linarith only [hm]
  exact (y.slope j hj x (hx.trans hh)).trans
    (mul_le_mul_of_nonneg_right y.size.2 (by positivity))

theorem microscopic (hr : W.a ≤ r) (hw : S.W*r ≤ 1/8)
    (hz : ‖F.position z‖ ∈ Icc r (2*r)) (hK : Growth S L) :
    |F.mean f (F.insert W.u 0 f ω * F.insert W.v z f ω) -
        F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| ≤
      d*(L*H^2*a^2*r^(-(15/4+2*S.η))) := by
  have hv : 6 ≤ outer S r := by linarith only [(bound_outer S r).1,le_max_left 1 r]
  have hp := (small_range s y hr hw).radius.1
  refine (small (small_range s y hr hw) s.cap y.size hz
    (fun _ hx => y.inside _ (hx.trans hv)) y.slope).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hK H y.height) (sq_nonneg _)) (by positivity)) y.size.1.le

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
