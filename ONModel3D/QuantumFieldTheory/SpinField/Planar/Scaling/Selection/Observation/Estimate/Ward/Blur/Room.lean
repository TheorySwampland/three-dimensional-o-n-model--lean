module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Layout

/-! # Space for three box averages inside the common cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

variable {u : ℝ}

theorem word_room (p : Sizes a u h m) : 4*m + 4 ≤ wordRadius a h := by
  apply Nat.le_floor
  rw [le_div_iff₀' a.property]
  have he := p.room
  push_cast at he ⊢
  linarith only [he,p.positive,p.fixed]

theorem pair_room {x : Fin 2 → Site} (p : Sizes a u h m)
    (hd : u/4 < a.val * dist (x 1) (x 0)) :
    4*m + 4 ≤ pairRadius a h x := by
  refine le_min (word_room p) (Nat.le_floor ?_)
  apply le_of_mul_le_mul_left _ a.property
  have he := p.room
  push_cast at he ⊢
  linarith only [he,hd]

theorem half_layout (p : Layout m H M x) (hm : 8 ≤ m) (hR : 4*m+4 ≤ H) :
    Layout m (H/2) M x where
  positive := p.positive
  room := by omega
  wide := by omega
  outer := by have := p.outer; omega
  center := p.center
  apart i j hij := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by norm_num))
    (p.apart i j hij)

theorem cube_power (ξ σ t : ℝ) : error ξ t ^ (3*σ) = (error ξ t ^ σ)^3 := by
  rw [show 3*σ = σ+σ+σ by ring,Real.rpow_add (Speed.error_pos ξ t),
    Real.rpow_add (Speed.error_pos ξ t)]
  ring

theorem eventually_room (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∀ᶠ t in atTop,
      3 * width ξ (3*σ) t ≤ width ξ (2*σ) t ∧
      (error ξ t ^ σ)^3 / 4 < (spacing t).val * width ξ (3*σ) t := by
  filter_upwards [Discrete.Cover.eventually_sizes hξ hξ₁ hσ zero_lt_one le_rfl,
    Contact.physical_width hξ hξ₁ (by positivity : 0 < 3*σ)] with t hs hr
  rw [cube_power] at hr
  refine ⟨?_,hr.1⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_left _ (spacing t).property
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hu := mul_le_mul_of_nonneg_right hs.small (sq_nonneg (error ξ t ^ σ))
  linarith only [hr.2,hs.low,hu,sq_nonneg (error ξ t ^ σ)]

theorem half_bounds {H : ℕ} (hH : 8 ≤ H) :
    (H:ℝ) / 3 ≤ ↑(H/2:ℕ) ∧ (↑(H/2:ℕ):ℝ) ≤ H := by
  refine ⟨(div_le_iff₀ (by norm_num : 0 < (3:ℝ))).mpr ?_,Nat.cast_le.mpr (Nat.div_le_self ..)⟩
  exact_mod_cast (show H ≤ H/2 * 3 by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
