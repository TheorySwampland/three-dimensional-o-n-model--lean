module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Chart.Time
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-! The Jacobian and field weight common to all faces of the angular
chart are placed in the amplitude. Only the angular scale remains
outside the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Projection (Inside)
open Chart (domain hyper polar face Image Admissible)
open Tube (Windows kernel slot wave centre)
open scoped Real ContDiff Topology

variable (Δ : ℝ) {s : ℝ} (hs : 0 < s) {f g : RealTest} {n : ℕ}

def weighted (s : ℝ) (h : HasCompactSupport ⇑f) : RealTest := by
  let u (x : Point 2) := s ^ Δ * Real.exp (x 1)^2 * f x
  have hc : HasCompactSupport u := h.mul_left
  have hu : ContDiff ℝ ∞ u := by unfold u; exact (contDiff_const.mul (by fun_prop)).mul f.smooth'
  exact hc.toSchwartzMap hu

theorem weighted_apply (s : ℝ) (h : HasCompactSupport ⇑f) (x : Point 2) :
    weighted Δ s h x = s ^ Δ * Real.exp (x 1)^2 * f x := rfl

theorem weighted_support (s : ℝ) (h : HasCompactSupport ⇑f) :
    tsupport ⇑(weighted Δ s h) ⊆ tsupport ⇑f :=
  tsupport_mul_subset_right (f := fun x : Point 2 => s ^ Δ * Real.exp (x 1)^2)

def weights (s : ℝ) {u : Fin n → RealTest} (h : Windows u) (i : Fin n) : RealTest :=
  weighted Δ s (h.compact i)

theorem weights_windows (s : ℝ) {u : Fin n → RealTest} (h : Windows u) : Windows (weights Δ s h) :=
  ⟨fun i => (h.compact i).of_isClosed_subset (isClosed_tsupport _)
    (weighted_support Δ s (h.compact i)),
    fun i x hx => h.small i x (weighted_support _ _ _ hx),
    fun i j hij x hx y hy => h.apart i j hij x (weighted_support _ _ _ hx)
      y (weighted_support _ _ _ hy)⟩

theorem stretch_integral (g : RealTest) (A : Point 2 → ℂ) :
    (∫ y, (stretch Δ (inv_pos.mpr hs) g y : ℂ) * A y) =
      (s ^ Δ : ℝ) • ∫ y, (g y : ℂ) * A (s • y) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  let B (y : Point 2) := (stretch Δ (inv_pos.mpr hs) g y : ℂ) * A y
  have he : (∫ y, B y) = s ^ (3:ℕ) • ∫ y, B (s • y) := by
    rw [Measure.integral_comp_smul_of_nonneg volume B s (hR := hs.le),
      show Module.finrank ℝ (Point 2) = 3 by simp [Point],smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),one_smul]
  have hpow : s ^ (3 : ℕ) * s ^ (Δ-3) = s ^ Δ := by
    rw [← Real.rpow_natCast,← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  refine he.trans ?_
  rw [← integral_smul,← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [B]
  rw [stretch_apply,inv_smul_smul₀ hs.ne',Real.inv_rpow hs.le,inv_inv,← hpow]
  simp only [Complex.real_smul,Complex.ofReal_mul,mul_assoc]

theorem face_integral {b : Bool} {t : ℝ} (hi : InjOn (face b t) domain)
    (hf : Inside domain f) (he : Image b t f g) (A : Point 2 → ℂ) :
    (∫ y, (stretch Δ (inv_pos.mpr hs) g y : ℂ) * A y) =
      ((|t| : ℝ) : ℂ) * ∫ x, (weighted Δ s hf.1 x : ℂ) * A (s • face b t x) := by
  rw [stretch_integral Δ hs,he.integral hi hf (fun y => A (s • y)),← integral_smul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [weighted_apply]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem angular_slot {b : Bool} {t : ℝ} (hi : InjOn (face b t) domain)
    (hf : Inside domain f) (he : Image b t f g) (A : Point 2 → ℂ)
    {z : ℂ} {p : Point 2} (hA : ∀ x, A (s • face b t x) = wave s z p x) :
    (∫ y, (stretch Δ (inv_pos.mpr hs) g y : ℂ) * A y) =
      ((|t| : ℝ) : ℂ) * slot s (weighted Δ s hf.1) z p := by
  rw [face_integral Δ hs hi hf he A]
  simp only [hA,slot]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
