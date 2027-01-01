module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the two means separate when shrinking both insertions. -/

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

theorem together {X Y : Observable} (hr : F.Ready P u) (hv : 8*v ≤ 1) (h₀ : Dose F 0 f k B 1 d)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hs : DependsOn X (box (Count.inner (exp F.t) u) : Set Site))
    (ht : DependsOn Y (box (Count.inner (exp F.t) u) : Set Site))
    (z : Site) (ha : 8*u ≤ ‖F.position z‖) (hc : ‖F.position z‖ + 4*u ≤ v) :
    Paid (F.region 0 v) (F.site f)
      (F.mask u 0 f (shift 0 X) * F.mask u z f (shift z Y) -
        F.mask v 0 f (shift 0 X * shift z Y))
      (P.A * prediction X (Count.inner (exp F.t) u) *
        (P.A * prediction Y (Count.inner (exp F.t) u)) * (d*expense (8*v) * P.C)) := by
  have huu : u ≤ v := by linarith only [ha,hc,hr.positive]
  have h := hr.segment le_rfl huu hv
  obtain ⟨_,hp⟩ := h.fits le_rfl 0 hx hs
  obtain ⟨_,hq⟩ := h.fits le_rfl z hy ht
  have he : dist (F.position 0) (F.position z) = ‖F.position z‖ := by
    rw [position_zero,dist_zero_left]
  exact join hp hq hr.positive (hr.extend huu hv) h₀ (ha.trans_eq he.symm)
    ((congrArg (· + 4*u) he).trans_le hc)


theorem partial_product {T : ℝ} {D E E' A J : ℝ} {X Y Z : Observable} {I : Finset Site}
    (p : F.Pairing f z r r D)
    (h₁ : Paid (F.region 0 r) (F.site f) (F.insert u 0 f ω - X) (d*E))
    (h₂ : Paid (F.region z r) (F.site f) (F.insert v z f ω - Y) (d*E'))
    (ha : Paid (F.region 0 r) (F.site f) X A)
    (hb : Paid (F.region z r) (F.site f) Y A)
    (hj : Paid I (F.site f) (X*Y - Z) (A*A*(d*J)))
    (hen : d*E' ≤ T) :
    |F.mean f (F.insert u 0 f ω * F.insert v z f ω) - F.mean f Z| ≤
      d * ((D+1)*E*(T+A) + (D+1)*A*E' + A*A*J) := by
  let U := F.insert u 0 f ω
  let V := F.insert v z f ω
  have hu : IsBoundedObservable U := (h₁.apply ha).bounded
  have hv : IsBoundedObservable V := (h₂.apply hb).bounded
  have hw := covered_weight p.smooth p.compact
  have hy : IsBoundedObservable (X*Y) := ha.bounded.mul hb.bounded
  have ht : IsBoundedObservable Z := by
    simpa only [sub_add_cancel] using hj.symm.bounded.add hy
  have he : F.mean f (U*V) - F.mean f Z =
      (F.mean f ((U-X)*V) + F.mean f (X*(V-Y))) + F.mean f (X*Y-Z) := by
    rw [sub_mul U,mul_sub X,mean_sub (X := U*V) (Y := X*V) hw (hu.mul hv) (ha.bounded.mul hv),
      mean_sub (X := X*V) hw (ha.bounded.mul hv) hy,mean_sub hw hy ht]
    ring
  have h₂' := h₂.mono hen
  change |F.mean f (U*V) - F.mean f Z| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (p.joint h₁ (h₂'.apply hb)) (p.joint ha h₂)))
    (paid_mean p.free p.smooth p.compact p.nonneg hj)).trans_eq ?_)
  ring

theorem product {D E E' A J : ℝ} {X Y Z : Observable} {I : Finset Site}
    (p : F.Pairing f z r r D)
    (h₁ : Paid (F.region 0 r) (F.site f) (F.insert u 0 f ω - X) (d*E))
    (h₂ : Paid (F.region z r) (F.site f) (F.insert v z f ω - Y) (d*E'))
    (ha : Paid (F.region 0 r) (F.site f) X A)
    (hb : Paid (F.region z r) (F.site f) Y A)
    (hj : Paid I (F.site f) (X*Y - Z) (A*A*(d*J)))
    (hd : d ∈ Ioc (0:ℝ) 1) :
    |F.mean f (F.insert u 0 f ω * F.insert v z f ω) - F.mean f Z| ≤
      d * joinCost D E E' A J 0 0 := by
  have hn : 0 ≤ E' := nonneg_of_mul_nonneg_right h₂.nonneg hd.1
  simpa only [joinCost,zero_mul,add_zero] using partial_product p h₁ h₂ ha hb hj
    (mul_le_of_le_one_left hn hd.2)

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
