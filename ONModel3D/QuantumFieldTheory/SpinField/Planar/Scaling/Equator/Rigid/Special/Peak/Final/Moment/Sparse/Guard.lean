module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the guard according to separation, with one price in both regimes. -/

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

include h

theorem Plan.aperture (hr : 1 ≤ 8*S.W*r) : 10^7*(S.T.margin*b) ≤ r := by
  have hp : 0 < 8*S.W := by linarith only [S.wide.2]
  apply le_of_mul_le_mul_left _ hp
  exact le_trans (le_of_eq (by ring)) (h.gap.trans hr)

include s

theorem distant_price (ht : t ≤ r) (hw : r ≤ 8*W.L) (hH : 1 ≤ H) :
    Common F (r/10^8) ∧
      S.P.A * prediction F.A (Count.inner (exp F.t) (r/10^8)) ≤
        priceAt K H a (max 1 r) ε := by
  have hp := h.start.trans ht
  have hr : 1 ≤ r := by linarith only [hp]
  have h₀ := s.margin.1
  obtain ⟨hv,hj⟩ := distant s hp hw
    (h.turn.trans (rpow_le_rpow (by linarith only [h.start]) ht h₀.le))
  refine ⟨hv,?_⟩
  rw [priceAt,costAt,max_eq_right hr]
  have ha := s.slice.size
  have hk := h.wall.trans (le_mul_of_one_le_right (zero_le_one.trans h.size) hH)
  refine (mul_le_mul_of_nonneg_left hj S.P.wall.pos.le).trans ?_
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ a * (r^(2*ε)*(r^3)⁻¹))

include y

theorem guards (hr : 0 < r) (hw : r ≤ 8*W.L) (hg : 1 ≤ 8*S.W*r)
    (hz : r ≤ ‖F.position z‖)
    (hn : (S.N:ℝ) ≤ S.T.margin*b*exp F.t)
    (hn' : 1 ≤ S.T.margin*b*exp F.t) :
    ∃ m n : ℝ, Common F m ∧ 10^7*m ≤ r ∧ m ≤ n ∧ F.Pairing f z n n S.D ∧
      S.P.A * prediction F.A (Count.inner (exp F.t) m) ≤ priceAt K H a (max 1 r) ε ∧
      ∀ j : Site, ‖F.position j‖ ≤ 2*r → ∀ u ∈ Icc l W.u,
        Paid (F.region j n) (F.site f)
          (F.insert u j f ω - F.mask m j f (shift j F.A)) (d*costAt K H a (max 1 r) ε) := by

  rcases le_total t r with ht|ht
  · obtain ⟨he,hp⟩ := distant_price s h ht hw y.height
    exact ⟨r/10^8,r/10^7,he,by linarith only [hr],by linarith only [hr],
      Fee.pair s.toPacket y.source s.separation (by linarith only [h.start,ht]) hz,hp,
      fun _ hj _ hu => long s h y ht hw hj hu⟩
  have he := h.aperture hg
  have hd := s.fixed.margin
  exact ⟨b,S.T.margin*b,(fixed_guard s).1,by linarith only [he,hd],hd,
    Frame.pairing S.P.free s.fixed.ready.smooth y.source.toCompactSource y.source.nonneg
      S.separate hn hn' (by linarith only [he,hz]),
    fixed_price s (by linarith only [h.start]) ht (zero_le_one.trans h.size) h.first y.height,
    fun _ hj _ hu => short s h y hr hj hu⟩

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
