module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! A strict physical margin keeps every sampled site within the
next lattice layer. The bounds allow both rounded radii. -/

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

def strip (v : ℝ) := {x : Point 2 | 2 < ‖x‖ ∧ ‖x‖ < 4 * v}

theorem strip_subset {v : ℝ} (hv : v ≤ 2) : strip v ⊆ annulus := by
  rintro x ⟨h,h'⟩
  exact ⟨h,by linarith only [hv,h']⟩

def extend {v : ℝ} (hv : v ≤ 2) (X : Cell (strip v)) : Cell annulus :=
  { X with inside := fun i => ⟨(X.inside i).1,(X.inside i).2.trans (strip_subset hv)⟩ }

variable {x : Site} {a : Spacing} {t u v w : ℝ}

private theorem physical (a : Spacing) :
    4 ≤ a.val * (Panel.radius a : ℝ) ∧ a.val * (Panel.radius a : ℝ) ≤ 4 + 4*a.val := by
  have hl := mul_le_mul_of_nonneg_left (Nat.le_ceil a.val⁻¹) a.property.le
  have hu := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (inv_nonneg.mpr a.property.le)) a.property
  have he := mul_inv_cancel₀ a.property.ne'
  unfold Panel.radius
  push_cast
  constructor <;> linarith only [hl,hu,he]

theorem upper (ht : 1 ≤ t) (ht' : t ≤ 2) (hx : x ∈ layer a t) :
    ‖location a x‖ ≤ 4*t + 8*a.val := by
  rw [box_layer,mem_box_norm] at hx
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hh := hx.trans (Nat.floor_le (mul_nonneg ht₀ (Nat.cast_nonneg _)))
  rw [show ‖location a x‖ = a.val * ‖x‖ from norm_sample_site a x]
  linarith only [mul_le_mul_of_nonneg_left hh a.property.le,
    mul_le_mul_of_nonneg_left (physical a).2 ht₀,mul_le_mul_of_nonneg_left ht' a.property.le]

theorem lower (ht : 1 ≤ t) (hx : x ∉ layer a t) :
    4*t - a.val < ‖location a x‖ := by
  rw [box_layer,mem_box_norm] at hx
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hh := (Nat.lt_floor_add_one (t * (Panel.radius a : ℝ))).trans
    (add_lt_add_left (lt_of_not_ge hx) _)
  rw [show ‖location a x‖ = a.val * ‖x‖ from norm_sample_site a x]
  linarith only [mul_lt_mul_of_pos_left hh a.property,mul_le_mul_of_nonneg_left (physical a).1 ht₀]

theorem sampled {S : LatticeFamily} (hS : IsRawField S) (z : Spacing)
    (X : Cell (strip v)) (hw : 1 ≤ w) (ha : a.val ≤ 4*(w-v)) :
    DependsOn (sample hS a z X.row) (layer a w : Set Site) := by
  have hsite (j : Fin X.n) (x : Site) (hx : location a x ∈ tsupport ⇑(X.test j)) :
      x ∈ layer a w := by
    by_contra h
    linarith only [lower hw h,ha,((X.inside j).2 hx).2]
  intro σ τ heq
  apply congrArg X.rule
  refine funext fun (j : Fin X.n) => ?_
  simp only [smul_apply,smul_eq_mul]
  congr 1
  apply ((lattice_scaled hS (fun _ => z) a).2 σ _).unique
  apply ((lattice_scaled hS (fun _ => z) a).2 τ _).congr_fun
  intro x
  by_cases hx : location a x ∈ tsupport ⇑(X.test j)
  · rw [heq x (hsite j x hx)]
  have hz : X.test j (location a x) = 0 :=
    Function.notMem_support.mp fun h => hx (subset_tsupport _ h)
  have hz' : componentTest (N := 2) (X.color j) (X.test j) (location a x) = 0 := by
    exact (componentTest_apply (N := 2) (X.color j) (X.test j) _).trans (by rw [hz,zero_smul])
  unfold location at hz'
  erw [hz']
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
