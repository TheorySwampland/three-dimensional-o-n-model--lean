module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Limit
import Mathlib.Tactic.FieldSimp

/-! A uniform bound for the quotient of the joint deletion mass by
the two separate masses. The pin comparison is applied with all the
inner endpoints on one side and a single outer rim on the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (crossing)
open NonGaussian (betaChi)
open Stress.Fixed.Construction.WallGate

variable {B K n : ℕ} {C : ℝ} {p : Wall.Pair}

def quotient (B K n : ℕ) : ℝ :=
  let ν := XY.freeState betaChi
  Door.mass ν (crossing (cutBox B K n)) / (Door.mass ν (first B K n) * Door.mass ν (second B n))

theorem factor_eq (hg : Wall.Geometry p B K n) (σ : SpinConfiguration 2) :
    Door.factor (XY.freeState betaChi) (first B K n) σ *
      Door.factor (XY.freeState betaChi) (second B n) σ =
      quotient B K n * Door.factor (XY.freeState betaChi) (crossing (cutBox B K n)) σ := by
  let ν := XY.freeState betaChi
  have hp := Door.mass_pos ν (crossing (cutBox B K n))
  change Door.tilt _ σ / Door.mass ν _ * (Door.tilt _ σ / Door.mass ν _) =
    Door.mass ν _ / (Door.mass ν _ * Door.mass ν _) * (Door.tilt _ σ / Door.mass ν _)
  rw [div_mul_div_comm,← Door.tilt_union (disjoint hg),← crossing_eq hg]
  field_simp

theorem quotient_pos (B K n : ℕ) : 0 < quotient B K n :=
  div_pos (Door.mass_pos ..) (mul_pos (Door.mass_pos ..) (Door.mass_pos ..))

theorem quotient_lower (hg : Wall.Geometry p B K n) : 1 ≤ quotient B K n := by
  simp only [quotient,crossing_eq hg]
  rw [one_le_div (mul_pos (Door.mass_pos ..) (Door.mass_pos ..))]
  exact Door.mass_lower NonGaussian.Threshold.free_at_chi (disjoint hg)

theorem quotient_upper (hg : Wall.Geometry p B K n) (hC : 0 ≤ C)
    (ht : Current.standardCurvature (4*B*n / 5) ≤ C) :
    quotient B K n ≤ Real.exp (2 * (11^3 * (6*C))) := by
  have hR := size hg
  have hs : neighborhood p.A ⊆ box (4*B*n) := by
    rw [hg.near]
    refine (Wall.near_box hg.collar hg.size hg.fits hg.steps).trans (Critical.Cut.box_subset ?_)
    have hh : Thermal.Ring.radius B K n < n := by exact_mod_cast radius_lt hg
    exact hh.le.trans (Nat.le_mul_of_pos_left _ (by have := hg.collar; positivity))
  have hv (x : Site) (hx : x ∈ Door.rim (4*B*n)) :
      2 * (↑(4*B*n : ℕ) : ℝ) ≤ ‖x‖ :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3) (Nat.cast_nonneg _)).trans
      (Door.mem_rim.mp hx).1
  have hc := Door.mass_upper NonGaussian.Threshold.free_at_chi (first_ends hg)
    (second_ends hg) (disjoint_ends hg) (collar hR hC ht hs hv)
  simp only [quotient,crossing_eq hg]
  rw [div_le_iff₀ (mul_pos (Door.mass_pos ..) (Door.mass_pos ..)),← mul_assoc]
  exact hc

/-- The same bound works for all radii, ratios, and source pairs. -/
theorem uniform (ht : Current.BoundedTwist) :
    ∃ D > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair}, Wall.Geometry p B K n →
      quotient B K n ≤ D := by
  obtain ⟨C,hC,h⟩ := ht
  exact ⟨_,Real.exp_pos _,fun {_ _ _ _} hg =>
    quotient_upper hg hC.le (h _ (by have := size hg; omega))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
