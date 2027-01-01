module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The separation scale gives a small local source at either marked point. The same envelope works after moving the center to the nearest site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Tail.Remove (Observer Watch)
open Source.Lattice (siteAt)
open Asymmetric (Decay)
variable {G : Primitive.Control} {S : Shell F.ν B G} {l q m σ : ℝ}
    {ω : Point 2 → ℝ} {c : Point 2}

structure Sector (F : Frame) (c : Point 2) (z : Site) (r : ℝ) : Prop where
  time : 10^8 ≤ exp F.t
  size : 10^10 ≤ r
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  left : r ≤ depth c
  right : r ≤ depth (F.position z-c)
  apart : r ≤ ‖F.position z‖

theorem twice (ha : 1 ≤ A) (hr : 0 < r) (hu : r/2 ≤ u) :
    A*u^(-(17/4:ℝ)) ≤ 32*A*r^(-(17/4:ℝ)) := by
  have ha' := zero_lt_one.trans_le ha
  have hs : (2:ℝ)^(17/4:ℝ) ≤ 32 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (17/4:ℝ) ≤ 5)).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (half_pos hr) hu
    (by norm_num : -(17/4:ℝ) ≤ 0)) ha'.le).trans ?_
  rw [div_rpow hr.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  have hg := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A*r^(-(17/4:ℝ)))
  refine le_trans ?_ (hg.trans_eq ?_)
  · exact le_of_eq (by ring)
  ring

namespace Sector

variable (h : Sector F c z r)
include h

theorem near : dist (F.position (siteAt F c)) c ≤ 1 :=
  (F.position_dist c).trans (exp_le_one_iff.mpr (neg_nonpos.mpr
    (one_le_exp_iff.mp (le_trans (by norm_num) h.time))))

theorem layout : Layout F z (siteAt F c) r := by
  refine ⟨h.size,le_trans (by norm_num) h.time,h.smooth,h.apart,?_,?_⟩
  · have he := dist_triangle_left c 0 (F.position (siteAt F c))
    rw [dist_zero_right,dist_zero_right] at he
    linarith only [h.size,h.near,he,show r ≤ 1+‖c‖ from h.left]
  have he := dist_triangle (F.position z) (F.position (siteAt F c)) c
  rw [dist_eq_norm (F.position z) c] at he
  linarith only [h.size,h.near,he,show r ≤ 1+‖F.position z-c‖ from h.right]

theorem thin (ha : 1 ≤ A) (hf : Decay σ A c f) :
    Thin F (siteAt F c) (32*A) f := by
  intro y
  have he := dist_triangle y c (F.position (siteAt F c))
  rw [dist_comm c,dist_eq_norm y c,dist_eq_norm y (F.position _)] at he
  refine (hf.size y).trans (twice ha (by positivity) ?_)
  unfold depth
  linarith only [he,h.near,norm_nonneg (y-c)]

theorem local_at (ha : 1 ≤ A) (hf : Decay σ A c f) (hj : j = 0 ∨ j = z) :
    (∀ y, dist y (F.position j) ≤ r/10^5 → f y ≤ 32*A*r^(-(17/4:ℝ))) ∧
    (∀ y, dist y (F.position j) ≤ 1 →
      |f y-f (F.position j)| ≤ 32*A*r^(-(17/4:ℝ))*dist y (F.position j)^σ) := by
  have hr := zero_lt_one.trans_le h.layout.one
  have hj' : r ≤ 1+dist (F.position j) c := by
    rcases hj with hj|hj <;> subst j
    · rw [Frame.position_zero,dist_zero_left]; exact h.left
    rw [dist_eq_norm]; exact h.right
  have he (y : Point 2) (hy : dist y (F.position j) ≤ r/10^5) :
      A * (depth (y-c))^(-(17/4:ℝ)) ≤ 32*A*r^(-(17/4:ℝ)) := by
    have ht := dist_triangle_left (F.position j) c y
    rw [dist_eq_norm y c] at ht
    refine twice ha hr ?_
    unfold depth
    linarith only [ht,hy,hj',hr]
  exact ⟨fun y hy => (hf.size y).trans (he _ hy),
    fun y hy => (hf.smooth y _ hy).trans (mul_le_mul_of_nonneg_right
      (he _ (by rw [dist_self]; positivity)) (rpow_nonneg dist_nonneg _))⟩

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
