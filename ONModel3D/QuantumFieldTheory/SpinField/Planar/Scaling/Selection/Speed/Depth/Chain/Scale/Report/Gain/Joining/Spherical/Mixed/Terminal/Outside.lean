module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Combine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A uniform enlargement of radius controls the entire gap by one
change of variables. Only a cubic constant is lost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open MeasureTheory Metric Set
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass mass_finite balls center dist_center omega)
variable {v w : Family} {D C H B s : ℝ}

theorem dilation {f g : ℝ → ℝ} (hf : IntegrableOn (fun x => f x/x^4) (Ioc 0 D))
    (hg : IntegrableOn (fun x => g x/x^4) (Ioc 0 (C*D))) (hD : 0 ≤ D)
    (hC : 0 < C) (he : ∀ x ∈ Ioc 0 D, f x ≤ H * g (C*x)) :
    (∫ x in Ioc 0 D, f x/x^4) ≤ H*C^3 * ∫ x in Ioc 0 (C*D), g x/x^4 := by
  let G (x : ℝ) := g x / x^4
  have hD' := mul_nonneg hC.le hD
  have hi : IntervalIntegrable G volume 0 (C*D) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hD').mpr hg
  have ht := hi.comp_mul_left (c := C)
  rw [zero_div,mul_div_cancel_left₀ _ hC.ne',
    intervalIntegrable_iff_integrableOn_Ioc_of_le hD] at ht
  refine (setIntegral_mono_on hf (ht.const_mul (H*C^4)) measurableSet_Ioc ?_).trans_eq ?_
  · intro x hx
    refine le_trans (div_le_div_of_nonneg_right (he x hx) (by positivity)) ?_
    have hp := hx.1
    unfold G
    apply le_of_eq
    field_simp
  change (∫ x in Ioc 0 D, H*C^4 * G (C*x)) = H*C^3 * ∫ x in Ioc 0 (C*D), G x
  rw [integral_const_mul,← intervalIntegral.integral_of_le hD,
    intervalIntegral.integral_comp_mul_left _ hC.ne',mul_zero,
    intervalIntegral.integral_of_le hD',smul_eq_mul]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Charge a leg or a registered suffix to its original occurrence.
The point shift is paid in the new unit, so no power depending
on the depth enters the comparison. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open MeasureTheory Metric Set
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass mass_finite balls center dist_center omega)
variable {v w : Family} {D C H B s : ℝ}

def Attached (C : ℝ) (x y : Item) :=
  x.first ≤ C*y.first ∧ radius (y.center-x.center)+y.first ≤ C*y.first

def Based (C : ℝ) (v w : Family) :=
  ∀ i, ∃ j, Attached C (v.2 j) (w.2 i)

theorem Based.mass_le (h : Based C v w) (hc : 0 < C) (r : ℝ) :
    mass (fun i => (w.2 i).center) (fun i => (w.2 i).first) r ≤
      mass (fun i => (v.2 i).center) (fun i => (v.2 i).first) (C*r) := by
  refine measureReal_mono ?_ (mass_finite _ _ _).ne
  intro x hx
  obtain ⟨i,hi,hd⟩ := mem_iUnion.mp hx
  obtain ⟨j,h₁,h₂⟩ := h i
  refine mem_iUnion.mpr ⟨j,h₁.trans (mul_le_mul_of_nonneg_left hi hc.le),?_⟩
  rw [mem_ball] at hd ⊢
  have he := dist_triangle x (Network.Volume.center (w.2 i).center) (Network.Volume.center (v.2 j).center)
  rw [dist_center] at he
  have h' : 1 ≤ C := by
    refine (mul_le_mul_iff_left₀ (w.2 i).first_pos).mp ?_
    rw [one_mul]
    exact (le_add_of_nonneg_left (Mobius.radius_nonneg _)).trans h₂
  linarith only [he,hd,h₂,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h')]

theorem Based.gap (h : Based C v w) (hc : 0 < C) (hd : 0 ≤ D) :
    gaps w.2 D ≤ C^3 * gaps v.2 (C*D) := by
  simpa only [one_mul,gaps,Network.Volume.omega,Network.Volume.density] using
    (dilation (H := 1) (C := C)
      (f := mass (fun i => (w.2 i).center) (fun i => (w.2 i).first))
      (g := mass (fun i => (v.2 i).center) (fun i => (v.2 i).first))
      (Network.Volume.integrable _ _ D (fun i => (w.2 i).first_pos))
      (Network.Volume.integrable _ _ _ (fun i => (v.2 i).first_pos))
      hd hc (fun r _ => by rw [one_mul]; exact h.mass_le hc r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The exterior family can be read up to an enlarged diameter at
only one additive logarithmic cost, even if it has many components. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open MeasureTheory Metric Set
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass mass_finite balls center dist_center omega)
variable {v w : Family} {D C H B s : ℝ}

def Route (B C : ℝ) (v w : Family) :=
  ∀ i, ∃ j, Attached C (v.2 j) (w.2 i) ∧
    radius ((w.2 i).center-(v.2 j).center)+(w.2 i).last B ≤ C*(v.2 j).last B

theorem Route.based (h : Route B C v w) : Based C v w := by
  intro i
  obtain ⟨j,hj,_⟩ := h i
  exact ⟨j,hj⟩

theorem Route.breadth_le (h : Route B C v w) (hc : 1 ≤ C) (hb : 1 ≤ B) :
    breadth B w.2 ≤ (2*C+1)*breadth B v.2 := by
  have hp := breadth_nonneg B v.2
  have h₀ := zero_le_one.trans hc
  have hl (i) := mul_le_mul_of_nonneg_left (last_le_breadth B v.2 i) h₀
  apply Network.Volume.diameter_le _ _ (by positivity)
  · intro i
    obtain ⟨j,_,hj⟩ := h i
    exact ((le_add_of_nonneg_left (Mobius.radius_nonneg _)).trans hj).trans
      ((hl j).trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) hp))
  intro i j
  obtain ⟨a,_,ha⟩ := h i
  obtain ⟨b,_,hb'⟩ := h j
  have ht := Mobius.radius_sub_le (v.2 a).center (v.2 b).center (w.2 j).center
  rw [radius_flip (v.2 b).center] at ht
  linarith only [ha,hb',hl a,hl b,ht,(w.2 i).last_pos hb,(w.2 j).last_pos hb,
    distance_le_breadth B v.2 a b,
    Mobius.radius_sub_le (w.2 i).center (v.2 a).center (w.2 j).center]

open Real (log)
open Network.Volume (unitVolume)

theorem Route.gap (h : Route B C v w) (hc : 1 ≤ C) (hb : 1 ≤ B) :
    gaps w.2 (breadth B w.2) ≤ C^3 * (gaps v.2 (breadth B v.2) +
      8*unitVolume*log (C*(2*C+1))) := by
  have h₀ := zero_lt_one.trans_le hc
  have hl : 1 ≤ C*(2*C+1) := one_le_mul_of_one_le_of_one_le hc (by linarith)
  refine (h.based.gap h₀ (breadth_nonneg B w.2)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (omega_mono (z := fun i => (v.2 i).center) (fun i => (v.2 i).first_pos)
    (mul_le_mul_of_nonneg_left (h.breadth_le hc hb) h₀.le)).trans ?_
  rw [← mul_assoc]
  rcases (breadth_nonneg B v.2).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
      Network.Volume.unitVolume_pos.le) (Real.log_nonneg hl))
  have hx := omega_beyond (fun i => (v.2 i).first_pos) (distance_le_breadth B v.2) hz
    (le_mul_of_one_le_left hz.le hl)
  rwa [mul_div_cancel_right₀ _ hz.ne'] at hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
