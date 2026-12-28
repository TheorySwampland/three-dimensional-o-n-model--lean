module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Product
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Uniformly bounded representatives for the two ends of the heated radial pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Critical.Drop (axial)
open Stress (position)
open Visible.Endpoint (centers steps steps_upper steps_limit steps_pos outerWidth)

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Length.Band}
    {a z : ℕ → Spacing} {p : ℕ → ℕ+} {Δ t : ℝ}

open Stress.Insertion.Radial (Word)
open Visible.Endpoint (raw Layout Represents)

/-- A single separated continuum layout supplies representatives at
every outer width. The lower bound on mesh index may depend on the width. -/
theorem represent (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hs : Scales P Δ) (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1))
    {k : ℕ} (l : Fin k → Fin 2) {y : Config 2 k} (hy : Function.Injective y)
    {U : Set (Point 2)} (ho : IsOpen U) (hu : ∀ i, y i ∈ U)
    (T : ℕ+ → Set Site) (hT : ∀ q, position (inverseWidth q) ⁻¹' U ⊆ T q) :
    ∃ A > (0 : ℝ), ∀ n : ℕ, ∀ᶠ i in atTop,
      let q := outerWidth (p i) n
      ∃ F, Represents (XY.freeState (b i)) (T q) F
        (raw (fun _ => unit (z i) Δ n) q l y) A := by
  obtain ⟨t, ht, _, hl⟩ := Visible.Endpoint.exists_layout hy ho hu
  obtain ⟨L, hL, hm⟩ := arm_bound hS h hs hp ht
  refine ⟨L ^ k, pow_pos hL _, fun n => ?_⟩
  have hq := (Visible.Endpoint.grows n).comp (width_top h.fine hp)
  filter_upwards [hq.eventually hl, hm n] with i hi hr q
  have hg : Layout (centers q y) (steps t q) (T q) :=
    ⟨hi.pos, hi.separate, fun j => (hi.support j).trans (hT q)⟩
  exact representative (Length.in_band (b i).property).1.le (unit (z i) Δ n) hg l hr

private theorem zero_width (q : ℕ+) : outerWidth q 0 = q := by
  apply Subtype.ext
  change (256 : ℕ) ^ 0 * q.val = q.val
  simp

private theorem mesh_norm (q : ℕ+) (u : Site) :
    ‖position (inverseWidth q) u‖ = (q.val : ℝ)⁻¹ * ‖u‖ :=
  norm_sample_site _ _

theorem inside (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hs : Scales P Δ) (_hΔ : 1 / 2 ≤ Δ)
    (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1)) (y : Word) :
    ∃ A > (0 : ℝ), ∀ᶠ i in atTop, ∃ F,
      Represents (XY.freeState (b i)) (box (2 * (p i).val) : Set Site) F
        (Visible.Endpoint.inner (fun _ => unit (z i) Δ 0) (p i) y) A := by
  have hu (j) : y.point j ∈ {u | ‖u‖ < (2 : ℝ)} :=
    ((Collision.norm_le_radius _).trans_lt (y.inside j)).trans one_lt_two
  have hu' (q : ℕ+) :
      position (inverseWidth q) ⁻¹' {u | ‖u‖ < (2 : ℝ)} ⊆ (box (2 * q.val) : Set Site) := by
    intro x hx
    change ‖position (inverseWidth q) x‖ < 2 at hx
    rw [mesh_norm, inv_mul_lt_iff₀ (Nat.cast_pos.mpr q.pos)] at hx
    apply mem_box_norm.mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm (q.val : ℝ)] using hx.le
  obtain ⟨A, hA, ht⟩ := represent hS h hs hp y.label y.distinct
    (isOpen_lt continuous_norm continuous_const) hu _ hu'
  refine ⟨A, hA, ?_⟩
  simpa only [zero_width, Visible.Endpoint.inner] using ht 0

theorem outside (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hs : Scales P Δ) (_hΔ : 1 / 2 ≤ Δ)
    (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1)) (y : Word) :
    ∃ A > (0 : ℝ), ∀ n : ℕ, ∀ᶠ i in atTop,
      let q := outerWidth (p i) n
      ∃ F, Represents (XY.freeState (b i)) (box (96 * q.val) : Set Site)ᶜ F
        (Visible.Endpoint.outer (fun _ => unit (z i) Δ n) q y) A := by
  refine represent hS h hs hp y.label (Visible.Endpoint.outer_injective y)
    (U := {u | 96 < ‖u‖}) (isOpen_lt continuous_const continuous_norm) ?_
    (fun q => (box (96 * q.val) : Set Site)ᶜ) ?_
  · intro i
    change 96 < ‖(256 : ℝ) • y.outer i‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    linarith only [(y.outside i).trans_le (Collision.Ring.radius_le_two_norm _)]
  intro q x hx hm
  change 96 < ‖position (inverseWidth q) x‖ at hx
  rw [mesh_norm, lt_inv_mul_iff₀ (Nat.cast_pos.mpr q.pos)] at hx
  apply hx.not_ge
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm (q.val : ℝ)] using mem_box_norm.mp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
