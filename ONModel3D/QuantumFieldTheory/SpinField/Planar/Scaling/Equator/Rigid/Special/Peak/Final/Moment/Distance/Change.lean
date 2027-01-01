module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Ends
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancel the vacuum in a finite difference and allow the rough bounded-radius estimate at nearby centers. -/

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


theorem allocation (F : Frame) (W : Window) (a : ℝ) (f ω : Point 2 → ℝ)
    (J : Site → ℝ) (i : Fin 3) (R : ℝ) :
    reading F W a f ω J i = reading F W a f ω (Trim.early F R J) i +
      reading F W a f ω (Trim.late F R J) i := by
  simp only [reading,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases le_or_gt ‖F.position z‖ R with h|h
  · simp [Trim.early,Trim.late,h,not_lt.mpr h]
  simp [Trim.early,Trim.late,h,not_le.mpr h]

theorem difference (F : Frame) (W : Window) (a : ℝ) (f k ω : Point 2 → ℝ)
    (J : Site → ℝ) (i : Fin 3) :
    reading F W a k ω J i - reading F W a f ω J i =
      (centered F W k ω J i - centered F W f ω J i)/a^2 := by
  simp only [reading,centered,← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

theorem reduce (ha : 0 < a) (hk : 1 ≤ X) (hH : 1 ≤ H)
    (hs : H ≤ X) (hD : 1 ≤ D)
    (hf : |centered F W f ω J i| ≤ X*H^2*a^2*D^(-3-β))
    (hg : |centered F W k ω J i| ≤ X*H^2*a^2*D^(-3-β)) :
    |reading F W a k ω J i - reading F W a f ω J i| ≤ 2*X^3*D^(-3-β) := by
  rw [difference,abs_div,abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ((add_le_add hg hf).trans ?_)
  have hl : X*H^2*a^2*D^(-3-β) ≤ X*X^2*a^2*D^(-3-β) := by gcongr
  exact (add_le_add hl hl).trans_eq (by ring)

theorem cutoff (hX : 2000 ≤ X) (hd : 1 ≤ D) (hβ : β ∈ Ioc (0:ℝ) (1/2)) :
    (if D < X then (X^2)^77 else 0) + 2*X^3*D^(-3-β) ≤ X^160*D^(-3-β) := by
  have hx : 1 ≤ X := by linarith only [hX]
  have hh := zero_lt_one.trans_le hx
  have hD := zero_lt_one.trans_le hd
  have hp : (if D < X then (X^2)^77 else 0) ≤ X^159*D^(-3-β) := by
    split
    · rename_i h
      rw [show -3-β = -(3+β) by ring,rpow_neg hD.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      have he : D^(3+β) ≤ X^5 :=
        (rpow_le_rpow hD.le h.le (by linarith only [hβ.1] : 0 ≤ 3+β)).trans
          ((rpow_le_rpow_of_exponent_le hx (by push_cast; linarith only [hβ.2] :
            3+β ≤ (5:ℕ))).trans_eq (rpow_natCast ..))
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
    positivity
  refine (add_le_add hp (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num : 3 ≤ (159:ℕ)))
      (by norm_num : 0 ≤ (2:ℝ))) (by positivity))).trans ?_
  rw [← add_mul,← one_add_mul,pow_succ X 159,mul_comm (X^159)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hX]) (by positivity)) (by positivity)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
