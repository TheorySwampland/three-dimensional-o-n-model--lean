module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Sum.Geometric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum finite remainders about the field center, including the original cutoff and the displacement component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


open Source.Distant (Enclosed capacity capacity_pos bulk bulk_pos exterior_sum)

theorem center (ht : 0 ≤ F.t) (c : Point 2) :
    Enclosed F (fun z => depth (F.position z-c)) capacity := by
  intro D R hr h
  refine Source.Distant.ball_price ht c hr ?_
  intro z hz
  have hi := h z hz
  change dist (F.position z) c ≤ R
  rw [dist_eq_norm]
  exact (le_add_of_nonneg_left zero_le_one).trans hi

def charge (β X : ℝ) := X*capacity*8*dyadicCost β

theorem integrate {Y : Site → ℝ}
    (ht : 0 ≤ F.t) (hw : 0 < W.L) (hj : ∀ z, |J z| ≤ 1)
    (hX : 0 ≤ X) (hβ : 0 < β)
    (he : ∀ z, ‖F.position z‖ ≤ 4*W.L →
      ‖F.position z‖*|Y z| ≤ X*fee β (depth c) (depth (F.position z-c)))
    (i : Fin 3) :
    |∑ z ∈ box (F.extent W.L), J z * coefficient F W.a W.L i z * Y z| ≤
      charge β X*(depth c)^(-3-β) := by
  have hD := depth_pos c
  have hh : 0 ≤ X*(depth c)^(-3-β) := by positivity
  refine le_trans (exterior_sum (center ht c) capacity_pos.le hh hβ ?_ (le_refl (1:ℝ))
    (fun z _ => depth_one _)) ?_
  rotate_left
  · rw [one_rpow,mul_one,charge]
    exact le_of_eq (by ring)
  intro z _
  have hu := bulk_pos F
  have hd := depth_pos (F.position z-c)
  by_cases h : coefficient F W.a W.L i z = 0
  · rw [h,mul_zero,zero_mul,abs_zero]
    positivity

  have hs : Trim.useAt F W i (-1) ‖F.position z‖ z :=
    ⟨h,by linarith only [norm_nonneg (F.position z)],le_rfl⟩
  have hv : ‖F.position z‖ ≤ 4*W.L := by
    by_contra! hn
    exact h (by simp [Source.Insertion.coefficient,Equator.Quiet.Profile.Insertion.cut_zero hw hn.le])
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (Trim.weight_le hs (hj z)) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (he z hv) hu.le).trans_eq (by unfold fee; ring)

theorem scale_power (hD : 1 ≤ D) (hd : 1 ≤ d) :
    scaled X a (scale D d H (2*β)) D d (2*β) =
      (X*a^2*H^2) * fee β D d := by
  have hp := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hd
  have e {x : ℝ} (hx : 0 < x) :
      (x^(2*β/4))^2 * x^(-3-2*β) = x^(-3-β) := by
    rw [← rpow_natCast (x^(2*β/4)),← rpow_mul hx.le,← rpow_add hx]
    congr 1
    push_cast
    ring
  rw [scaled,scale,fee,fee,← e hp,← e hq]
  ring

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
