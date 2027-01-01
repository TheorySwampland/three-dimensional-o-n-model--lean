module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Short
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the near-origin power to the affine derivative with a
single uniform interpolation exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)
open Moment.Trial (Envelope Tails schedule)
open Guard (Scope)

variable {F : Frame} {w : Window} {f g ω b : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v B C M q p l H U D E K R η : ℝ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {n : ℕ}

def degree (n : ℕ) := 53+14*n

theorem derivative (hη : 0 < η) (n : ℕ) :
    ∃ A ≥ (1:ℝ), ∃ P : ℕ, ∀ {F : Frame} {B : ℝ} {G : Primitive.Control} {Y : Shell F.ν B G}
      {w : Window} {M a q p C l H U D E K R : ℝ} {f g ω : Point 2 → ℝ}
      {c : Point 2} {J : Site → ℝ},
      Y.η = η → 65 ≤ (n:ℝ)*(Y.σ/2) →
      ∀ h : Scope F Y w M a q p C l H U D E K f g ω,
      IsBoundedObservable F.A → CompactSource g →
      (∀ X ≥ U, Envelope F (schedule Y (zero_le_one.trans h.amp) h.pos (C*X^12) (F.mass f)) f g K) →
      Suitable F 1 c J → U ≤ R → Short F J R → ∀ i,
        |Moment.derivative F w a f ω J i g| ≤ A*U^P*R^(-η/2) := by
  let N : ℝ := degree n
  have hN : 1 ≤ N := by unfold N degree; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < (N+4)/η := div_pos (by linarith only [hN]) hη
  obtain ⟨A,hA,ha⟩ := Interpolate.forward hp (by norm_num : (1/2:ℝ) ∈ Ioo 0 1)
  refine ⟨2*A*50000,by linarith only [hA],32*(degree n+4),?_⟩
  intro F B G Y w M a q p C l H U D E K R f g ω c J hY hn h hA' hg he hj hr hs i
  have hu := h.resources.inner.one
  have hx := zero_lt_one.trans_le hu
  have hl := h.resources.threshold
  have hm := (he U le_rfl).mass
  have ht : Tails F w a f ω g J i U E η := hs.tail hu hr h.resources.outer.nonneg
  have hc := Trial.control h.packet (zero_le_one.trans h.amp) h.pos h.resources hn hη
    h.exchange h.data h.length he hj ht
  dsimp only at hc
  rw [hY,min_self] at hc
  have hu' : 1 ≤ U^32 := hu.trans hl
  have hk : U^32 ≤ 50000*(U^32)^(N+4) :=
    ((rpow_one (U^32)).ge.trans (rpow_le_rpow_of_exponent_le hu' (by linarith only [hN] : 1 ≤ N+4))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hR := hu.trans hr
  have hR' := hx.trans_le hr
  have hd : R^(-η) ∈ Ioc (0:ℝ) 1 :=
    ⟨rpow_pos_of_pos hR' _,rpow_le_one_of_one_le_of_nonpos hR (by linarith only [hη])⟩
  have hb := ha ((zero_le_one.trans hu').trans hk) hd hc (fun t ht => by
    have hh := small h hm hj hr hs ht i
    rw [hY] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hk hd.1.le))
  obtain ⟨_,hw,_⟩ := h.packet.common
  have hg' := hb.derivative (derivative_weighted hw.ready.smooth hA'
    (Trial.source_zero h.data).toCompactSource hg hm)
  have he' : (U^32)^(N+4) = U^(32*(degree n+4)) := by
    rw [pow_mul,← rpow_natCast (U^32) (degree n+4)]
    unfold N
    push_cast; rfl
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← rpow_mul hR'.le,
    show -η*(1-(1/2:ℝ)) = -η/2 by ring,he'] at hg'
  linarith only [hg']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward
end
