module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Guard
import Mathlib.Tactic.Linarith

/-! After multiplying by volume and displacement the macroscopic removal costs just over one power. -/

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

variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K) (y : Range F S f ω a d H r)

include s h y

theorem macroscopic (hr : 0 < r) (hw : r ≤ 8*W.L) (hg : 1 ≤ 8*S.W*r)
    (hz : ‖F.position z‖ ∈ Icc r (2*r))
    (hn : (S.N:ℝ) ≤ S.T.margin*b*exp F.t)
    (hn' : 1 ≤ S.T.margin*b*exp F.t) :
    |F.mean f (F.insert W.u 0 f ω * F.insert W.v z f ω) -
        F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| ≤
      d*((3*(S.D+1) + U*(8*S.W)^3)*K^2*H^2*a^2*(max 1 r)^(-3+4*ε)) := by
  obtain ⟨m,n,hc,hm,hb,hj,ha,h₁⟩ := guards s h y hr hw hg hz.1 hn hn'
  have ho := bound_outer S r
  have hx : 1 ≤ outer S r := by linarith only [ho.1,le_max_left 1 r]
  have hw' : ‖F.position z‖ + 4*m ≤ S.W*r := by
    linarith only [hm,hz.2,hr,mul_le_mul_of_nonneg_right S.wide.2 hr.le]
  refine le_trans (hc.compare s.fixed.ready y.source s.cap s.control s.unit hx
    (by linarith only [ho.2,hx]) y.size y.bound (fun _ hy => y.inside _ (hy.trans ho.2))
    (by linarith only [hm,hz.1,hr]) hw' ha
    (scale (le_max_left ..) (volume y) (zero_le_one.trans h.size) (zero_le_one.trans y.height)
      s.slice.size.le) hb hj
    (h₁ 0 (by rw [Frame.position_zero,norm_zero]; linarith only [hr]) W.u
      ⟨s.aperture.trans s.inner,le_rfl⟩)
    (h₁ z hz.2 W.v ⟨s.aperture,s.inner⟩)) ?_
  exact le_of_eq (expense_eq (le_max_left ..))

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
