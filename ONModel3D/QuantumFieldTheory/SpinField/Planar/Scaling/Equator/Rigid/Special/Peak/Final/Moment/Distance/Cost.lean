module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a single integrable exponent in the two orientations and in the product term. -/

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


theorem fee_le (he : β ≤ δ) (hD : 1 ≤ D) (hd : 1 ≤ d) : fee δ D d ≤ fee β D d := by
  have hx : -3-δ ≤ -3-β := by linarith only [he]
  unfold fee
  exact mul_le_mul (rpow_le_rpow_of_exponent_le hD hx) (rpow_le_rpow_of_exponent_le hd hx)
    (by positivity) (by positivity)

theorem away (hδ : δ ∈ Ioc (0:ℝ) (1/2)) (hb : β ≤ δ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hr : d ≤ r) (hp : D ≤ 2*r) (hx : 0 ≤ X)
    {z : ℝ} (hz : |z| ≤ X*d^(-3+δ)*r^(-4-8*δ)) :
    r*|z| ≤ 16*X * fee β D d := by
  have he := (zero_lt_one.trans_le hd).trans_le hr
  have ht := (transfer hδ hd hr hD hp).trans
    (mul_le_mul_of_nonneg_left (fee_le hb hD hd) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hz he.le).trans ?_
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left ht hx).trans_eq (by ring))

def scaled (X a H D d β : ℝ) := X*a^2*H^2*fee β D d

theorem scaled_mono (hD : 1 ≤ D) (hd : 1 ≤ d) (hx : X ≤ K) :
    scaled X a H D d β ≤ scaled K a H D d β :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _)) (sq_nonneg _))
    (fee_pos _ hD hd).le

theorem means {u v : ℝ} (hδ : β ≤ δ)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hr : r ≤ d+D) (hr' : 0 ≤ r)
    (hu : |u| ≤ X*a*H*D^(-4-δ)) (hv : |v| ≤ X*a*H*d^(-4-δ)) :
    r*|u*v| ≤ scaled (2*X^2) a H D d β := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)) hr').trans ?_
  have he := mul_le_mul_of_nonneg_left (product hδ hd hD hr)
    (sq_nonneg (X*a*H))
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by unfold scaled; ring))

theorem core {u : ℝ} (hβ : β ∈ Ioc (0:ℝ) (1/2)) (he : 2*β ≤ δ)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (ht : 1 ≤ t)
    (hr : r ≤ t*D) (hr' : 0 ≤ r) (hx : d ≤ 2*t*D) (hX : 0 ≤ X)
    (hu : |u| ≤ X*a^2*H^2*D^(-7-δ)) :
    r*|u| ≤ scaled (X*t*(2*t)^4) a H D d β := by
  refine (mul_le_mul_of_nonneg_left hu hr').trans ?_
  have hh := mul_le_mul_of_nonneg_left (middle hβ he hd hD ht hr hx)
    (by positivity : 0 ≤ X*a^2*H^2)
  exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by unfold scaled; ring))

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
