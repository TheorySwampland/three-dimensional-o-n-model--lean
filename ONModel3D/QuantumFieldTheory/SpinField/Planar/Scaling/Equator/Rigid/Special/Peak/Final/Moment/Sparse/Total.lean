module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Dominate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Flat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sum the uncentered, vacuum-subtracted moment before the field center enters the aperture. -/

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


variable {j β F₀ : ℝ}

include s h

theorem total (e : Flat F S c f A R) (he : ε ≤ S.η)
    (hr : W.a ≤ r) (hw : r ≤ 8*W.L) (hR : R ≤ exp (g.c*M)) (hd : S.W*r ≤ R)
    (hL : Growth S L) (hL' : 0 ≤ L)
    (hH : 1 ≤ H) (hm : ∀ m : Site, ‖F.position m‖ ≤ 2*R → |F.correction 1 m ω| ≤ H*a)
    (hk : Kernel.Remote.Target F.ν B j F₀ C)
    (h₀ : 1 ≤ F₀) (hC : 1 ≤ C) (h₁ : F₀*A^C ≤ R) (h₂ : F₀ ≤ exp F.t)
    (hj : β ≤ j) (hβ : β ≤ 1/4) (hJ : Suitable F 1 c J) (i : Fin 3) :
    |∑ z ∈ box (F.extent W.L), F.ringMoment (Near.cap F W r J) i z *
      rawPair F W f ω z| ≤
        fee S U K L * H^2 * a^2 * (F₀*A^C) * R^(-3-β+4*S.η) := by
  have ht := last hk s.fine h₂ S.P.free e.positive e.size e.decay.size h₁ e.center e.one h₀
  have h₃ := Transport.build s.toPacket hr hd hR
  obtain ⟨_,hV,-⟩ := s.common
  have hv := s.aperture.trans (s.inner.trans (s.small_sensor.trans s.fixed.margin))
  have hg : δ*l ≤ S.T.margin*b :=
    (mul_le_of_le_one_left hV.ready.positive.le (by unfold δ; norm_num)).trans hv

  have hn := hV.large.trans (mul_le_mul_of_nonneg_right hg (exp_pos _).le)
  have hn' := hV.ready.large.trans (mul_le_mul_of_nonneg_right
    (hV.ready.radius.trans (hV.ready.room.trans hv)) (exp_pos _).le)
  have hh (u) (hu : u ∈ Icc W.a r) : Range F S f ω a (thin A R) H u := by
    have hx := (Transport.build s.toPacket hu.1
      ((mul_le_mul_of_nonneg_left hu.2 (by linarith only [S.wide.2])).trans hd) hR).positive
    exact e.inner hx ((mul_le_mul_of_nonneg_left hu.2 (by linarith only [S.wide.2])).trans hd) hH hm
  have hp := e.size
  have hd' := e.one
  exact (first_moment s h (e.local_field s) (by positivity) ht hr hw he hR hd hn hn'
    hL hL' hh e.center hJ i).trans (finish S s.unit hL' hp hd' hH hC h₀ h₃.positive
      (h₃.grow.trans hd) hj hβ)

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
