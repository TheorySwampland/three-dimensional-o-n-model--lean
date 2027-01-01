module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The shell estimate uses the same volume and calibration factors for both admissible multipliers. -/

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

variable {L T₀ : ℝ}
variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K)

open Asymmetric (vacuum)
open Transport (Last Wall terminal power)
variable {i : Fin 3} {c : Point 2} {J : Site → ℝ}

def rawPair (F : Frame) (w : Source.Lattice.Window) (f ω : Point 2 → ℝ) (z : Site) :=
  F.mean f (F.insert w.u 0 f ω * F.insert w.v z f ω) - vacuum F z

def full {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (U K L d H a R T : ℝ) :=
  2*Count.volumeCost*(loss S U K L * d * H^2 * a^2 * R^(1+3*S.η)) +
    |Transport.rate S U d R T| *(Transport.constant S * a^2 * R^(-2+S.η))

theorem full_nonneg {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hR : 0 ≤ R) : 0 ≤ full S U K L d H a R T₀ := by
  have hc := Count.volumeCost_pos
  have hx : 0 ≤ loss S U K L := hL.trans (le_max_left ..)
  unfold full Transport.constant
  positivity

include s h

theorem measure (hr : W.a ≤ r) (hw : r ≤ 8*W.L) (he : ε ≤ S.η)
    (hR : R ≤ exp (g.c*M)) (hd : S.W*r ≤ R)
    (hn : (S.N:ℝ) ≤ S.T.margin*b*exp F.t)
    (hn' : 1 ≤ S.T.margin*b*exp F.t)
    (hL : Growth S L) (hL' : 0 ≤ L)
    (ha : Transport.Local F S.P f l R d U) (hT : 0 ≤ T₀) (ht : Last F f R T₀)
    (y : Range F S f ω a d H r)
    (hJ : J = 1 ∨ ∀ z, ‖F.position z‖ ∈ Icc r (2*r) → |J z| ≤ r/R)
    {Z : Site → ℝ} (hz : F.Radial r Z) (i : Fin 3) :
    |∑ z ∈ Count.annulus (Count.inner (exp F.t) r),
      F.ringMoment Z i z * (J z * rawPair F W f ω z)| ≤ full S U K L d H a R T₀*r^S.η := by

  let Y z := F.mean f (F.insert W.u 0 f ω * F.insert W.v z f ω)
  let Q := (loss S U K L * d * H^2 * a^2 * R^(1+3*S.η)) * r^S.η / r^4
  have hp := Transport.build s.toPacket hr hd hR
  have hv := hp.positive
  have hr' := hp.last_pos
  have hh := y.size.1
  have hu : 0 ≤ loss S U K L := hL'.trans (le_max_left ..)
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hl := (Transport.lower s.toPacket hr).2.1
  have hs := hp.ring hz i ha ((by linarith only [hl,hv] : l ≤ r).trans hp.grow)
    hT ht hq (Y := Y)
    (fun _ hi => joined s h y hr hw he ha.range (hp.grow.trans hd) hn hn' hL hL' hi) hJ
  refine hs.trans ?_
  rw [full,add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold Q
    field_simp
  have hc := hp.terminal_nonneg
  have hm := Transport.scalar_cost s.toPacket hr hd hR ha.range
  exact (mul_le_mul (le_abs_self _) hm (by positivity) (abs_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
