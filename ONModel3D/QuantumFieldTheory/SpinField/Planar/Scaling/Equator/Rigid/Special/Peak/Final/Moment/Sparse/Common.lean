module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Step
import Mathlib.Tactic.Linarith

/-! Only a wall prediction is required at the common aperture of two sparse insertions. -/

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

structure Common (F : Frame) (b : ℝ) : Prop where
  size : 5 ≤ Count.inner (exp F.t) b
  bounded : IsBoundedObservable F.A
  support : DependsOn F.A (box (Count.inner (exp F.t) b) : Set Site)
  clear : F.ρ + exp (-F.t) ≤ b/2
  positive : 0 < b

def Common.pane (h : Common F b) (z : Site) : Hole :=
  ⟨z,Count.inner (exp F.t) b,F.A,h.size,h.bounded,h.support⟩

theorem Common.fits (h : Common F b) (z : Site) : F.Fits (h.pane z) b :=
  Source.Tail.Band.fits h.clear h.positive _ rfl

theorem Common.radius (h : Common F b) : F.ρ ≤ b := by
  linarith only [h.clear,exp_pos (-F.t),h.positive]

theorem Common.terminal (h : Common F b) (hr : F.Ready P l)
    (hf : PositiveSource f B) (ht : b ≤ t) (z : Site)
    (ha : P.A * prediction F.A (Count.inner (exp F.t) b) ≤ A) :
    Paid (F.region z t) (F.site f) (F.mask b z f (shift z F.A)) A := by
  have hy := h.fits z
  refine Paid.extend ?_ (F.region_mono z ht)
  refine Frame.mask_restore hr.smooth hf (Frame.covers_removed hr.smooth hr.large h.radius z f) ?_
  exact (P.wall.alone (h.pane z) (hy.inside hr.smooth)
    (Frame.site_nonneg hr.smooth (hf.blank F b z).nonneg) (hy.blank_zero hr.smooth h.positive)).mono ha


theorem Common.merge (h : Common F b) (hr : F.Ready P l)
    (hf : PositiveSource f B) (hB : 1 ≤ B) (hu : Source.Tail.Band.Allow F.ν B L) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (hw : w ≤ 2*R)
    (hd : d ∈ Ioc (0:ℝ) 1) (hd' : d*R^3 ≤ 1)
    (hh : ∀ x, ‖x‖ ≤ 4*w → f x ≤ d)
    (ha : 8*b ≤ ‖F.position z‖) (hc : ‖F.position z‖ + 4*b ≤ w)
    (hp : P.A * prediction F.A (Count.inner (exp F.t) b) ≤ A) :
    Paid (F.region 0 w) (F.site f)
      (F.mask b 0 f (shift 0 F.A) * F.mask b z f (shift z F.A) -
        F.mask w 0 f (F.interaction z))
      (A*A*(d*(L*R^3))) := by
  have hρ : F.ρ ≤ 1 := by linarith only [hr.radius,hr.room,hr.small]
  have he : dist (F.position 0) (F.position z) = ‖F.position z‖ := by
    rw [position_zero,dist_zero_left]
  have h₀ := large (h.fits 0) (h.fits z) h.positive hr.time ⟨hr.smooth,hρ⟩ hr.large
    (by linarith only [h.radius,h.positive,ha,hc] : F.ρ ≤ w) hf P.wall hB hu hR hw hd hd'
    (fun x hx => hh _ (by simpa only [Common.pane,position_zero,dist_zero_right] using hx))
    (ha.trans_eq he.symm) ((congrArg (· + 4*b) he).trans_le hc)
  have hj : shift 0 F.A * shift z F.A = F.interaction z := by
    rw [shift_zero,mul_comm,Frame.interaction]
  rw [← hj]
  have hp' := mul_nonneg P.wall.pos.le (prediction_nonneg F.A (Count.inner (exp F.t) b))
  exact h₀.mono (mul_le_mul_of_nonneg_right (mul_self_le_mul_self hp' hp)
    (mul_nonneg hd.1.le (mul_nonneg (zero_le_one.trans hL) (pow_nonneg (zero_le_one.trans hR) 3))))

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
