module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two applications of the positive majorant suffice.
The physical integrand itself is never rearranged by Fubini. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

variable {ρ : ℝ}

open Source.Insertion (singleMass)

def penalty (τ δ A D h t : ℝ) (c : Point 2) :=
  Pole.sensor h t c 0 * A + average h t (weight τ δ) c * D

theorem weight_integral (h₁ : 0 < h) (ht : 0 < τ) (hd : 0 < δ)
    (t A D : ℝ) :
    Integrable (penalty τ δ A D h t) ∧
    (∫ c, penalty τ δ A D h t c) =
      exp (3*t)*(A+(∫ y, weight τ δ y)*D) := by
  have hi : Integrable (fun c => Pole.sensor h t c 0) :=
    (Rim.integrable h₁ t 0).congr (.of_forall fun c => sensor_swap h t 0 c)
  obtain ⟨hj,he⟩ := transform h₁ t (integrable ht hd)
  refine ⟨(hi.mul_const A).add (hj.mul_const D),?_⟩
  unfold penalty
  rw [integral_add (hi.mul_const A) (hj.mul_const D),integral_mul_const,integral_mul_const,he]
  rw [show (fun c => Pole.sensor h t c 0) = Pole.sensor h t 0 from
    funext fun c => sensor_swap h t c 0,Rim.mass h₁]
  ring

theorem estimate_integral (h₁ : 0 < h) (hr : Integrable (reference F w n t s)) :
    Integrable (estimate F w n h t s) ∧
    (∫ c, estimate F w n h t s c) = Scalar.contact F w t s +
      exp (3*t)*(∫ y, reference F w n t s y) := by
  have hi : Integrable (fun c => Pole.sensor h t c 0) :=
    (Rim.integrable h₁ t 0).congr (.of_forall fun c => sensor_swap h t 0 c)
  obtain ⟨hj,he⟩ := transform h₁ t hr
  refine ⟨(hi.mul_const _).add hj,?_⟩
  unfold estimate point
  rw [integral_add (hi.mul_const _) hj,integral_mul_const,he,
    show (fun c => Pole.sensor h t c 0) = Pole.sensor h t 0 from
      funext fun c => sensor_swap h t c 0,Rim.mass h₁]
  rfl

theorem Comparison.distance (p : Comparison F w t s n v τ δ ε ρ B G H K)
    (h₁ : 0 < h) (he : exp t*h ≤ ρ) (c : Point 2)
    (hi : Integrable (fun y => Pole.sensor h t c y * observed F w t s c y))
    (hr : Integrable (reference F w n t s)) :
    |average h t (observed F w t s c) c - average h t (reference F w n t s) c| ≤
      average h t (weight τ δ) c * price w.u n τ δ ρ B G H K := by
  unfold average
  rw [← integral_sub hi (test_bound h₁ t c hr),← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((test_bound h₁ t c (integrable p.local_power.1 p.far_power.1)).mul_const _) ?_
  filter_upwards [(MeasureSpace.volume : Measure (Point 2)).ae_ne 0] with y hy
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg
    (show 0 ≤ Pole.sensor h t c y from kernel_nonneg h₁ _)]
  by_cases h₀ : Pole.sensor h t c y = 0
  · simp [h₀]
  exact (mul_le_mul_of_nonneg_left (p.agreement hy ((Rim.near h₁ h₀).trans he))
    (show 0 ≤ Pole.sensor h t c y from kernel_nonneg h₁ _)).trans_eq (by ring)

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
