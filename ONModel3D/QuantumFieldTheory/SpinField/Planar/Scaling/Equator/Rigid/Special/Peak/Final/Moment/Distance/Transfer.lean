module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Allocate the first moment to the farther mark before summing about the field center. -/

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


def fee (δ x y : ℝ) := x^(-3-δ)*y^(-3-δ)

theorem fee_comm (δ x y : ℝ) : fee δ x y = fee δ y x := mul_comm ..

theorem fee_pos (δ : ℝ) (hx : 1 ≤ D) (hy : 1 ≤ d) :
    0 < fee δ D d := by
  unfold fee; positivity


theorem compare (hδ : δ ∈ Ioc (0:ℝ) (1/2))
    (hd : 1 ≤ d) (hr : 1 ≤ r) (ht : 1 ≤ t) (hp : d ≤ t*r) :
    r^(-3-δ) ≤ t^4 * d^(-3-δ) := by
  have hu := zero_lt_one.trans_le hd
  have he := zero_lt_one.trans_le hr
  have hv := zero_lt_one.trans_le ht
  have hk : t^(3+δ) ≤ t^4 :=
    (rpow_le_rpow_of_exponent_le ht
      (by push_cast; linarith only [hδ.2] : 3+δ ≤ (4:ℕ))).trans_eq (rpow_natCast ..)
  have hi := rpow_le_rpow hu.le hp (by linarith only [hδ.1] : 0 ≤ 3+δ)
  rw [mul_rpow hv.le he.le] at hi
  rw [show -3-δ = -(3+δ) by ring,rpow_neg he.le,rpow_neg hu.le,← div_eq_mul_inv,
    inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,one_le_div (by positivity)]
  exact hi.trans ((mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by ring))

theorem transfer (hδ : δ ∈ Ioc (0:ℝ) (1/2))
    (hd : 1 ≤ d) (hr : d ≤ r) (hp : 1 ≤ D) (hq : D ≤ 2*r) :
    r * (d^(-3+δ)*r^(-4-8*δ)) ≤ 16 * fee δ D d := by
  have hv := zero_lt_one.trans_le hd
  have hu := zero_lt_one.trans_le hp
  have he := hv.trans_le hr
  have h₀ := hδ.1
  have h₁ := hd.trans hr
  have hb : d^(2*δ) ≤ r^(2*δ) :=
    rpow_le_rpow hv.le hr (by positivity)

  have ht : r^(-3-6*δ) ≤ 16 * D^(-3-δ) := by
    exact (rpow_le_rpow_of_exponent_le h₁
      (by linarith only [h₀] : -3-6*δ ≤ -3-δ)).trans ((compare hδ hp h₁
        (by norm_num) hq).trans_eq (by norm_num))
  calc
    _ = d^(2*δ) * (d^(-3-δ)*r^(-3-8*δ)) := by
      rw [show -3+δ = 2*δ+(-3-δ) by ring,
          show -3-8*δ = 1+(-4-8*δ) by ring,rpow_add hv,rpow_add he,rpow_one]
      ring
    _ ≤ r^(2*δ) * (d^(-3-δ)*r^(-3-8*δ)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = r^(-3-6*δ)*d^(-3-δ) := by
      rw [mul_left_comm,← rpow_add he,show 2*δ+(-3-8*δ) = -3-6*δ by ring,mul_comm]
    _ ≤ _ := (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by unfold fee; ring)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
