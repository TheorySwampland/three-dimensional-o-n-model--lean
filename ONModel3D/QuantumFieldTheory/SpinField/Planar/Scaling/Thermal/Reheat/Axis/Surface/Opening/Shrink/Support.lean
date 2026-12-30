module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Every magnetic cylinder is read on a fixed physical cube
on all sufficiently fine meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery.Strong.Magnetic (info)
open Recovery.Strong.Exterior (Cylinder)
open QFTInfra.Foundation (Point)
open StatisticalMechanics
open Recovery (location)
open scoped Topology

theorem lattice_support {S : LatticeFamily} {a z : ℕ → Spacing}
    (hS : IsRawField S) (ha : Vanishing a)
    {K : Set (Point 2)} (hK : IsCompact K)
    {Y : Field 2 → ℝ} (hY : Measurable[info K] Y) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ n in atTop,
      ∃ P : Finset Site, P ⊆ box (N * Recovery.Plane.Hole.Reduce.radius a n) ∧
        DependsOn (Y ∘ Recovery.Strong.Mesh.field S (fun _ => z n) (a n)) (P : Set Site) := by
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_ge C
  refine ⟨2*(N+1),by omega,?_⟩
  filter_upwards [(Recovery.Plane.Hole.Reduce.radius_tendsto ha).eventually_ge_atTop 1] with n hn
  let hP := Current.Lattice.Identify.location_finite hK (a n)
  refine ⟨hP.toFinset,?_,?_⟩
  · have hn' : (1:ℝ) ≤ Recovery.Plane.Hole.Reduce.radius a n := by exact_mod_cast hn
    have hR : (a n).val⁻¹ ≤ 2*(Recovery.Plane.Hole.Reduce.radius a n : ℝ) := by
      have h : (a n).val⁻¹ < (Recovery.Plane.Hole.Reduce.radius a n : ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [h,hn']
    intro y hy
    refine Critical.mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_)
    rw [Int.norm_eq_abs]
    have H := (norm_le_pi_norm (location (a n) y) j).trans (hC _ (hP.mem_toFinset.mp hy))
    change ‖(a n).val * (y j : ℝ)‖ ≤ C at H
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (a n).property] at H
    calc
      _ ≤ ((N:ℝ)+1)*(a n).val⁻¹ := by
        rw [← div_eq_mul_inv]
        refine (le_div_iff₀ (a n).property).mpr ?_
        rw [mul_comm]
        linarith only [H,hN]
      _ ≤ ((N:ℝ)+1)*(2*(Recovery.Plane.Hole.Reduce.radius a n : ℝ)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by push_cast; ring
  · rw [hP.coe_toFinset]
    exact Recovery.Strong.Magnetic.local_lattice hS (fun _ => z n) (a n) hY

theorem support {S : LatticeFamily} {a z : ℕ → Spacing}
    (hS : IsRawField S) (ha : Vanishing a)
    {Y : Field 2 → ℝ} (hY : Cylinder Set.univ Y) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ n in atTop,
      ∃ P : Finset Site, P ⊆ box (N * Recovery.Plane.Hole.Reduce.radius a n) ∧
        DependsOn (Y ∘ Recovery.Strong.Mesh.field S (fun _ => z n) (a n)) (P : Set Site) := by
  obtain ⟨_, K, hK, _, hread⟩ :=
    Recovery.Plane.Footprint.Exterior.Positive.compact_global hY
  exact lattice_support hS ha hK hread

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Shrink
end
