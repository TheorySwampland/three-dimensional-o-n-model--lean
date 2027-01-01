module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Opening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive field of small local amplitude can be removed up to
the distant guard. Neither the counterterm nor the source transfer
uses the size of the full partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

open Source.Distant
open Source.Tail.Band (Guard Allow)
variable {R U N τ δ : ℝ}

open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
variable {ν : Construction.Mesh.Grid.Law} {c : Primitive.Control} {D p η : ℝ}

variable {S : Shell F.ν B c} {W : Window}

theorem charge (hA : 1 ≤ B) (h : Packet F S W M a q p D l)
    (hu : Allow F.ν B U) (hU : 1 ≤ U) (hb : Opening S b)
    (ht : exp (-(c.c*M)) ≤ b/64 ∧ 5 ≤ b/64*exp M) (hs : W.u ≤ b)
    (hη : η ∈ Ioc (0:ℝ) 1) (he : η ≤ δ) (hp : p ≤ η)
    (hK : totalCost S b U η ≤ K) (hr : 10^10 ≤ R) (hw : R ≤ 8*W.L)
    (hd : d ∈ Ioc (0:ℝ) 1) (hx : d*R^3 ≤ 1)
    (hf : PositiveSource f B) (hv : ∀ y, dist y (F.position z) ≤ R/10^5 → f y ≤ d)
    (hh : ∀ y, dist y (F.position z) ≤ 1 →
      |f y - f (F.position z)| ≤ d * dist y (F.position z)^S.σ)
    (hH : 1 ≤ H) (hc : |F.correction 1 z ω| ≤ H*a) (hi : u ∈ Icc l W.u) :
    Paid (F.region z (R/10^7)) (F.site f)
      (F.insert u z f ω - F.mask (R/10^8) z f (shift z F.A)) (K*H*a*d*R^δ) := by
  obtain ⟨_,hpw,_⟩ := h.common
  have hp' := hpw.ready
  have hl : l ≤ b := hi.1.trans (hi.2.trans hs)
  have hj := small h.slice hp' hb.small rfl (by linarith only [hb.inner]) S.holder hpw.slow
    S.edge S.edge_pos ⟨hi.1,hi.2.trans hs⟩ hA hf hd
    (fun y hy => hv y (by linarith only [hy,hr])) hh hH hc
  have h₁ := exp_le_exp.mpr h.time
  have h₂ := zero_le_one.trans (by linarith only [hr] : (1:ℝ) ≤ R)
  have h₃ : R/10^8 ≤ exp (c.c*M) := by
    have hv := mul_nonneg c.rate.le h.depth
    linarith only [h.large,hw,h₂,exp_le_exp.mpr (by linarith only [hv] : c.c*M/4 ≤ c.c*M)]
  have hk := enlarge h.primitive hb.unit ht.1 (ht.2.trans
    (mul_le_mul_of_nonneg_left h₁ (by linarith only [hb.unit.1]))) h.slice.size c.cost_pos.le
    ⟨h.small.1,h.small.2.trans hp⟩ hη hu hp'.time
    ⟨hp'.smooth,by linarith only [hp'.radius,hp'.room,hp'.small]⟩ hp'.large
    (hp'.resolution.trans (by linarith only [hl])) hf hA hd
    (by linarith only [hr] : (10:ℝ)^8 ≤ R) h₃ hx hv S.P.wall hU
  have hl' := hj.extend (F.region_mono z (by linarith only [hb.inner,hr] : S.T.margin*b ≤ R/10^7))
  have hr' := hk.extend (F.region_mono z (by linarith only [hr] : R/10^8 ≤ R/10^7))
  exact (hl'.trans hr').mono (total_le h.slice.size hd.1 (by linarith only [hr]) hH
    hK ⟨hη.1.le,he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
