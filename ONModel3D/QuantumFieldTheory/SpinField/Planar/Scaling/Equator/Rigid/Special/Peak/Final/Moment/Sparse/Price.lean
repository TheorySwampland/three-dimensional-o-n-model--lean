module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The volume of a sparse field cancels exactly one of the two scalar prediction factors. -/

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



variable {L R t D A E n : ℝ}

theorem Common.compare (h : Common F b) (hr : F.Ready P l)
    (hf : PositiveSource f B) (hB : 1 ≤ B) (hu : Source.Tail.Band.Allow F.ν B L) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (hw : w ≤ 2*R)
    (hd : d ∈ Ioc (0:ℝ) 1) (hd' : d*R^3 ≤ 1)
    (hh : ∀ x, ‖x‖ ≤ 4*w → f x ≤ d)
    (ha : 8*b ≤ ‖F.position z‖) (hc : ‖F.position z‖ + 4*b ≤ w)
    (hp : P.A * prediction F.A (Count.inner (exp F.t) b) ≤ A)
    (he : d*E ≤ A) (ht : b ≤ t) (hj : F.Pairing f z t t D)
    (h₁ : Paid (F.region 0 t) (F.site f) (F.insert u 0 f ω - F.mask b 0 f (shift 0 F.A)) (d*E))
    (h₂ : Paid (F.region z t) (F.site f) (F.insert v z f ω - F.mask b z f (shift z F.A)) (d*E)) :
    |F.mean f (F.insert u 0 f ω * F.insert v z f ω) -
        F.mean f (F.mask w 0 f (F.interaction z))| ≤
      d * ((D+1)*E*(A+A) + (D+1)*A*E + A*A*(L*R^3)) :=
  partial_product hj h₁ h₂ (h.terminal hr hf ht _ hp) (h.terminal hr hf ht _ hp)
    (h.merge hr hf hB hu hL hR hw hd hd' hh ha hc hp) he


def costAt (K H a s ε : ℝ) := K*H*a*s^(2*ε)
def priceAt (K H a s ε : ℝ) := costAt K H a s ε * (s^3)⁻¹

theorem scale {s ε : ℝ} (hs : 1 ≤ s) (hd : d*s^3 ≤ 1)
    (hk : 0 ≤ K) (hh : 0 ≤ H) (ha : 0 ≤ a) :
    d * costAt K H a s ε ≤ priceAt K H a s ε := by
  have hp := zero_lt_one.trans_le hs
  unfold priceAt
  rw [mul_comm d]
  exact mul_le_mul_of_nonneg_left (by rw [← one_div]; exact (le_div_iff₀ (by positivity : 0<s^3)).mpr hd)
    (by unfold costAt; positivity)

theorem expense_eq {s ε W : ℝ} (hs : 1 ≤ s) :
    let E := costAt K H a s ε
    let A := priceAt K H a s ε
    d * ((D+1)*E*(A+A) + (D+1)*A*E + A*A*(L*(8*W*s)^3)) =
      d * ((3*(D+1) + L*(8*W)^3)*K^2*H^2*a^2*s^(-3+4*ε)) := by
  have hp := zero_lt_one.trans_le hs
  dsimp only [priceAt,costAt]
  rw [show -3+4*ε = -(↑(3:ℕ):ℝ)+(2*ε+2*ε) by push_cast; ring,
    rpow_add hp,rpow_neg hp.le,rpow_natCast,rpow_add hp]
  field_simp
  ring

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
