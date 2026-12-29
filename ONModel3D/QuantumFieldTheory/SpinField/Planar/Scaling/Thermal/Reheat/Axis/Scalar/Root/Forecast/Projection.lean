module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute
import Mathlib.Tactic.Linarith

/-! The Gibbs projection used for the unit tensor reading is supported
strictly inside the first prediction layer at scale one thirty-second.
Updating this box preserves every reading on the exterior record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Scaling.Equator.Window
open Infrared Infrared.Moving
open NonGaussian
open Planar.Recovery (location)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Contact (project innerRadius project_depends project_continuous)
variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {D η c C Δ : ℝ} {X : ℕ → Table} {F : Entries}

def size : Spacing := ⟨1/32,by norm_num⟩

def domain (a : Spacing) := box (innerRadius a 1)

def prediction (b : Length.Band) (a : Spacing) (W : Ω → ℝ) : Ω → ℝ :=
  project b (domain a) W

theorem mesh (a : Spacing) : (scaledMesh size a).val = 32 * a.val := by
  change a.val / (1/32) = _
  ring

theorem domain_inside {a : Spacing} (ha : a.val ≤ 1/16) :
    neighborhood (domain a) ⊆ layer (scaledMesh size a) (3/2) := by
  rw [box_layer]
  refine (Activation.neighborhood_box _).trans (Cut.box_subset (Nat.le_floor ?_))
  have hl := Nat.le_ceil (scaledMesh size a).val⁻¹
  rw [mesh,← one_div] at hl
  have hh := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 32) a.property)).mp hl
  have ht := mul_pos (by norm_num : (0:ℝ) < 8) a.property
  have hu := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg zero_le_one ht.le))
  unfold innerRadius Panel.radius
  push_cast
  apply le_of_mul_le_mul_left _ a.property
  rw [mesh,← one_div]
  linarith only [hu,hh,ha]

theorem projected (h : Samples b a z X F D) (ha : Vanishing a) (i j : Fin 3) :
    eligible b (scaledMesh size ∘ a) (fun k => prediction (b k) (a k) (X k i j)) D := by
  filter_upwards [h.tests,h.prediction,Tendsto.eventually_le_const
    (show (0:ℝ) < 1/16 by norm_num) ha] with k hk hp hsmall
  have hw := hk i j
  exact ⟨project_continuous _ _ hw.continuous,
    (project_depends _ _ hw.continuous hw.support).mono (Finset.coe_subset.mpr
      (domain_inside hsmall)),hp i j⟩

theorem disjoint_outer (a : ℕ → Spacing) (R : ℕ → ℕ) (k : ℕ) (hk : (a k).val ≤ 1/64) :
    Disjoint (Panel.outer (scaledMesh size ∘ a) R k) (domain (a k)) := by
  have he : (scaledMesh size (a k)).val ≤ 1/2 := by
    rw [mesh]
    linarith only [hk]
  exact Finset.sdiff_disjoint.mono_right ((subset_neighborhood _).trans
    ((domain_inside (show (a k).val ≤ 1/16 by linarith only [hk])).trans
      ((Ramp.ball_mono (by norm_num : (3/2:ℝ) ≤ 2)).trans (outer_layer he))))

theorem paired (h : Samples b a z X F D) (ha : Vanishing a) (R : ℕ → ℕ) (i j : Fin 3) :
    ∀ᶠ k in atTop, ∀ Z : Ω → ℝ, Continuous Z →
      DependsOn Z (Panel.outer (scaledMesh size ∘ a) R k : Set Site) →
      (∫ σ, prediction (b k) (a k) (X k i j) σ * Z σ ∂(XY.freeState (b k)).toMeasure) =
      (∫ σ, X k i j σ * Z σ ∂(XY.freeState (b k)).toMeasure) := by
  filter_upwards [h.tests,Tendsto.eventually_le_const
    (show (0:ℝ) < 1/64 by norm_num) ha] with k hk hsmall Z hz hs
  exact (Contact.integral_update_mul (XY.freeState_gibbs (b k)) (domain (a k))
    (hk i j).continuous hz (Contact.fill_fixed hs (disjoint_outer a R k hsmall))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
