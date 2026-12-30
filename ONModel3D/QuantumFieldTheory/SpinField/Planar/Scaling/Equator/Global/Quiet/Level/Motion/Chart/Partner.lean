module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Chart.Invert
import Mathlib.Tactic.Ring

/-! The same reflected amplitude gives the real-time mirror at the
opposite edge and the Kelvin transform on the Euclidean line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology
open Projection (Inside)
open Projection.Inversion (region point window window_apply window_inside)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open UniqueCFT.Kelvin (Good)
open UniqueCFT.Diamond (minkowski)

variable {t : ℝ} {f g : RealTest}

theorem flip_support (Δ : ℝ) (hf : HasCompactSupport ⇑f) :
    flip '' tsupport ⇑f ⊆ tsupport ⇑(reflected Δ hf) := by
  refine (image_closure_subset_closure_image flip_smooth.continuous).trans (closure_mono ?_)
  rintro _ ⟨x,hx,rfl⟩
  rw [Function.mem_support,reflected_apply,flip_twice]
  exact mul_ne_zero (Real.rpow_pos_of_pos (radial_pos _) _).ne' hx

theorem Image.spacelike (h : Image false t f g) :
    ∀ y ∈ tsupport ⇑g, minkowski y y < 0 := by
  intro y hy
  obtain ⟨x,-,rfl⟩ := h.inside.2 hy
  exact (hyper_square _ _).trans_lt (neg_lt_zero.mpr (radial_pos x))

theorem Image.good (h : Image true t f g) : Good g := by
  refine ⟨h.inside.1,fun hz => ?_⟩
  obtain ⟨x,-,hx⟩ := h.inside.2 hz
  exact polar_ne t x hx

theorem Image.mirror (h : Image false t f g) (Δ : ℝ) (hf : Inside domain f) (hg : Inside region g) :
    Image false (-t) (reflected Δ hf.1) (window false Δ hg (fun y hy => (h.spacelike y hy).ne)) := by
  refine ⟨window_inside false Δ hg _ (fun y hy => ?_),fun x hx => ?_⟩
  · obtain ⟨u,hu,rfl⟩ := h.inside.2 hy
    exact ⟨flip u,flip_support Δ hf.1 (mem_image_of_mem _ hu),(flip_hyper t u).symm⟩
  · change window false Δ hg _ (hyper (-t) x) = _
    rw [window_apply,hyper_square,abs_neg,abs_of_pos (radial_pos _),flip_hyper,neg_neg,reflected_apply]
    exact congrArg _ (h.apply _ (flip_domain hx))

theorem polar_power (Δ t : ℝ) (x : Point 2) :
    radius (polar t x) ^ (2 * Δ - 6) = radial x ^ (Δ - 3) := by
  rw [← polar_square t x,← Real.rpow_natCast_mul (show 0 ≤ radius (polar t x) from Real.sqrt_nonneg _)]
  norm_num
  ring_nf

theorem Image.kelvin (h : Image true t f g) (Δ : ℝ) (hf : Inside domain f) :
    Image true t (reflected Δ hf.1) (kelvin Δ g) := by
  refine ⟨⟨((kelvin_acts Δ).good h.good).1,fun y hy => ?_⟩,fun x hx => ?_⟩
  · obtain ⟨v,hv,rfl⟩ := (kelvin_acts Δ).support h.good hy
    obtain ⟨u,hu,rfl⟩ := h.inside.2 hv
    exact ⟨flip u,flip_support Δ hf.1 (mem_image_of_mem _ hu),(flip_polar t u).symm⟩
  · rw [kelvin_acts Δ g h.good,reflected_apply]
    change radius (polar t x) ^ (2 * Δ - 6) * g (QFTInfra.CFT.inversion (polar t x)) = _
    rw [polar_power,flip_polar]
    exact congrArg _ (h.apply _ (flip_domain hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
