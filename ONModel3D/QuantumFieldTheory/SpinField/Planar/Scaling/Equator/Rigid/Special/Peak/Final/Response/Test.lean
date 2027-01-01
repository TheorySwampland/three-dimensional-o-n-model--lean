module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Packing
import Mathlib.Tactic.Linarith

/-! Single and joint moments in a one-sided window. The raw scalar
uses the original aperture, and the point insertion is not masked. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)

variable {U : Finset Site} {X Y : Observable}

open Expansion (Avoids avoids compact affine_blank remove_left apart)

theorem Probe.direct (hx : Probe F P U X K) (h : Patch F P f g M)
     :
    Series (K * turn P M + K * turn P M) (fun t => Expansion.raw F (affine f g t) X) := by
  have ht := hx.test h (q := Fin.elim0) (s := (Finset.univ : Finset (Fin 0)))
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [show bundle Fin.elim0 Finset.univ X = X by funext σ; simp [bundle]] at ht
  simp only [Finset.univ_eq_empty,Finset.prod_empty,one_mul] at ht
  exact ht.series h.smooth h.base.toCompactSource h.direction.toCompactSource hx.bounded

theorem Probe.cut (hx : Probe F P U X K) (h : Patch F P f g M)
    {q : Hole} (ha : Avoids F f g q)
    (he : Disjoint U q.guard) :
    Expansion.Test F f g (q.value * X) (P.A*q.charge*K*turn P M) := by
  have ht := hx.test h (q := fun _ : Unit => q) (s := {()})
    (fun _ _ => ha) (fun _ _ => he) (fun _ _ _ _ hj => (hj (Subsingleton.elim ..)).elim)
  rw [show bundle (fun _ : Unit => q) {()} X = q.value * X by funext σ; simp [bundle]] at ht
  simpa only [Finset.prod_singleton] using ht

theorem mixed_series (h : Patch F P f g M) (hr : F.Ready P r) (hs : F.Ready P t)
    {q : Hole} (hq : F.Fits q r) (hd : 10*(r+t) ≤ dist (F.position q.x) (F.position z)) :
    let L := P.A * q.charge * sensorPrice F (P.L+1)
    Series (L*turn P M + L*turn P M) (fun a => Expansion.raw F (affine f g a)
      (F.mask r q.x (affine f g a) q.value * F.point (F.position z))) := by
  intro L
  have h₁ := hs.large.trans
    (mul_le_mul_of_nonneg_right (hs.radius.trans hs.room) (exp_pos _).le)
  have ht := (probe hs z).cut (h.blank r q.x) (avoids hq hr.positive _ _)
    (apart hq h.smooth hd h₁ hr.positive)
  have hg := h.blank r q.x
  refine (ht.series h.smooth hg.base.toCompactSource hg.direction.toCompactSource
    ((q.bounded.translate q.x).mul (point_bounded h.smooth _))).congr fun a _ => ?_
  rw [affine_blank,remove_left h.smooth (compact h.base.toCompactSource
    h.direction.toCompactSource a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
