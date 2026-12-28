module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry
import Mathlib.Tactic.Linarith

/-! The observed annuli are separated from every endpoint of the
crossing bonds. The same estimate applies after arbitrary prior deletions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {r : ℕ} {S : Finset Site}

theorem boundary_norm (hr : 8 ≤ r) {y : Site} (hy : y ∈ boundary r) :
    (r : ℝ) - 1 < ‖y‖ ∧ ‖y‖ ≤ r + 1 := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hy
  rw [Critical.mem_box_norm, Nat.cast_add, Nat.cast_one] at ha
  rw [Critical.mem_box_norm, Nat.cast_sub (by omega), Nat.cast_one] at hb
  exact ⟨lt_of_not_ge hb, ha⟩

theorem boundary_distance (hr : 8 ≤ r)
    (hs : ∀ x ∈ S, 2 * ‖x‖ ≤ r ∨ 2 * (r : ℝ) ≤ ‖x‖)
    (y : Site) (hy : y ∈ boundary r) (x : Site) (hx : x ∈ S) :
    (r : ℝ) / 4 ≤ ‖x - y‖ := by
  have hr' : (8 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hl,hu⟩ := boundary_norm hr hy
  rcases hs x hx with h | h
  · rw [norm_sub_rev]
    linarith only [hr', hl, h, norm_sub_norm_le y x]
  · linarith only [hr', hu, h, norm_sub_norm_le x y]

theorem boundary_disjoint (hr : 8 ≤ r)
    (hs : ∀ x ∈ S, 2 * ‖x‖ ≤ r ∨ 2 * (r : ℝ) ≤ ‖x‖) :
    Disjoint (boundary r) S := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := boundary_distance hr hs x hx x hy
  rw [sub_self, norm_zero] at h
  exact (by positivity : 0 < (r : ℝ) / 4).not_ge h

/-- Uniform angular response for a single cut. For the smallest radii
the all-scale comparison also covers gaps below five lattice units. -/
theorem response (ht : Current.BoundedTwist) :
    ∃ C : ℝ, ∀ r : ℕ, 8 ≤ r → ∀ (Ω S : Finset Site),
      (∀ x ∈ S, 2 * ‖x‖ ≤ r ∨ 2 * (r : ℝ) ≤ ‖x‖) →
      Angle.UniformCross Ω (boundary r) S C := by
  obtain ⟨C, _, h⟩ := Angle.uniformCross_ratio ht (by norm_num : (0 : ℝ) ≤ 5)
  obtain ⟨B, _, hb⟩ := Door.uniform_separated ht 5 (by norm_num)
  refine ⟨max C B, ?_⟩
  intro r hr Ω S hs
  have hy (y : Site) (hy : y ∈ boundary r) : ‖y - 0‖ ≤ 5 * ((r : ℝ) / 4) := by
    rw [sub_zero]
    linarith only [(boundary_norm hr hy).2, show (8 : ℝ) ≤ r by exact_mod_cast hr]
  by_cases h₀ : 5 ≤ (r : ℝ) / 4
  · exact (h _ h₀ 0 Ω _ _ hy (boundary_distance hr hs)).mono (le_max_left _ _)
  · exact (hb _ (by positivity) 0 _ _ hy (fun y hy x hx =>
      (boundary_distance hr hs y hy x hx).trans_eq (norm_sub_rev _ _)) Ω).mono (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Cut
end
