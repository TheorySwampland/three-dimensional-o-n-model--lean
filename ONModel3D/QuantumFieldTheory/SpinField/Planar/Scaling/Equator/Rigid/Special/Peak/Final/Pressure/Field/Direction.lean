module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Field.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Two admissible directions realize the truncated chart at each positive curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}

def slope (F : Frame) (t R J : ℝ) := normal R J fun y => speed F t 0 * radial t y

def rest (F : Frame) (t R J σ : ℝ) :=
  normal R J fun y => (value F t (σ*radial t y) - value F t 0 - speed F t 0*(σ*radial t y))/σ^2

theorem slope_input (h : Optics.Constants F.ν B) (ha : Limit B η J) (hr : 1 ≤ R) (ht : 0 ≤ t) :
    Input R η (slope F t R J) := by
  refine normalize h.price.1 ha hr (continuous_const.mul (radial_continuous t)) fun y => ?_
  rw [abs_mul,abs_of_nonneg (radial_nonneg ..)]
  have hb := zero_lt_one.trans_le h.price.1
  have hh : B*B^2 ≤ derivativeCost B := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul ((speed_bound h ht le_rfl).trans hh)
    ((radial_le ht y).trans (le_max_left ..)) (radial_nonneg ..)
    (derivativeCost_pos h.price.1).le

theorem rest_input (h : Optics.Constants F.ν B) (ha : Limit B η J) (hr : 1 ≤ R) (ht : 0 ≤ t)
    (hs : 0 < σ) : Input R η (rest F t R J σ) := by
  have hi : Continuous (fun y => σ*radial t y) := continuous_const.mul (radial_continuous t)
  have hg : Continuous (fun x => gain F.ν F.t (exp x)) :=
    continuous_iff_continuousAt.mpr fun r =>
      (Source.Insertion.gain_hasDerivAt_exp h.free _ r).continuousAt
  have hc : Continuous (fun y => value F t (σ*radial t y)) :=
    hg.comp (continuous_const.add ((continuous_const.add hi).log
      fun y => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le (radial_nonneg t y))).ne'))
  refine normalize h.price.1 ha hr
    (((hc.sub continuous_const).sub (continuous_const.mul hi)).div_const _) fun y => ?_
  rw [abs_div,abs_of_pos (pow_pos hs 2),div_le_iff₀ (pow_pos hs 2)]
  refine (second h ht (mul_nonneg hs.le (radial_nonneg ..))).trans ?_
  rw [mul_pow,mul_comm (σ^2),← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (derivativeCost_pos h.price.1).le) (sq_nonneg σ)
  exact (pow_le_pow_left₀ (radial_nonneg ..) (radial_le ht y) 2).trans
    (le_max_of_le_right (le_of_eq (by ring)))

theorem decompose (hJ : 0 < J) (hr : 0 < R) (hs : 0 < σ) :
    cap F R t σ =
      affine (affine (cap F R t 0) (slope F t R J) (J*R^8*σ))
        (rest F t R J σ) (J*R^8*σ^2) := by
  funext y
  simp only [cap,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,slope,rest,normal,zero_mul]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
