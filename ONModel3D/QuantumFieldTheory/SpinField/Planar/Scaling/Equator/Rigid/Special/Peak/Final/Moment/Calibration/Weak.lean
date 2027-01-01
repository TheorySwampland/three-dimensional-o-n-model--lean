module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Calibration.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Marks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a small common radius the local scalar price suffices. At a larger radius the source is dilute throughout the moving window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Asymmetric (Decay vacuum)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}
open Source.Cloud (leg)
open Source.Insertion (cov)
variable {r T U V X L : ℝ}
open Equator.Quiet.Profile.Price (Paid)
variable {b W k n : ℝ} {S : Shell F.ν B G}

theorem regular (h : Decay σ A c f) (ha : 1 ≤ A) (hb : 34*b ≤ 1) (x : Point 2) :
    Source.Cloud.Regular f x σ A b := by
  intro y hy
  refine (h.smooth y _ (hy.trans hb)).trans (mul_le_mul_of_nonneg_right ?_
    (rpow_nonneg dist_nonneg _))
  exact mul_le_of_le_one_right (zero_le_one.trans ha)
    (rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num))

theorem dose (hf : Decay σ A c f) (ha : 1 ≤ A) (hr : 1 ≤ r)
    (hl : 32*A ≤ r) (hz : r ≤ depth (F.position z-c)) :
    Fee.Dose F f z r (32*A*r^(-(17/4:ℝ))) σ := by
  obtain ⟨h₁,h₂⟩ := Separated.tiny ha hr hl
  have hh := zero_lt_one.trans_le hr
  refine ⟨h₁,h₂,fun y hy => (hf.size y).trans (Separated.twice ha hh ?_),
    fun y hy => (hf.smooth y _ hy).trans (mul_le_mul_of_nonneg_right
      (Separated.twice ha hh ((half_le_self hh.le).trans hz)) (rpow_nonneg dist_nonneg _))⟩
  have he := dist_triangle_left (F.position z) c y
  rw [dist_eq_norm (F.position z) c,dist_eq_norm y c] at he
  unfold depth at hz ⊢
  linarith only [he,hz,hy,hr]

theorem small_radius (ha : 1 ≤ A) (ht : 1 ≤ T) (hw : 1 ≤ W) (hh : 1 ≤ H)
    (hr : 1 ≤ r) (hs : r ≤ W*A) (hδ : 0 < δ) :
    T*A*H ≤ T*W^3*A^4*H*r^(-3+2*δ) := by
  have hp := zero_lt_one.trans_le hr
  have ht' := zero_lt_one.trans_le ht
  have hw' := zero_lt_one.trans_le hw
  have hh' := zero_lt_one.trans_le hh
  have ha' := zero_lt_one.trans_le ha
  have he := rpow_le_rpow_of_nonpos hp hs (by norm_num : -(3:ℝ) ≤ 0)
  have hl := he.trans (rpow_le_rpow_of_exponent_le hr
    (show -(3:ℝ) ≤ -3+2*δ by linarith only [hδ]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ T*W^3*A^4*H))
  rw [rpow_neg (by positivity),show (W*A)^(3:ℝ) = (W*A)^3 by norm_num]
  field_simp
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Calibration
end
