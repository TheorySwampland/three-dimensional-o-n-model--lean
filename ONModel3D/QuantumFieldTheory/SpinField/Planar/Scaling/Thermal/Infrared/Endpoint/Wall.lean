module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import Mathlib.Tactic.Linarith

/-! Embed the aligned exterior spin in the wired outer wall of the same temperature row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge Dose
open Ring.Patch (oneRoot fixed)
open Length.Weak (response_eq_fixed remote_of_boundedTwist level)
open XY.Current (internalBonds)
open scoped Topology
variable {r : ℕ} {β : ℝ}

private theorem zero_mem (r : ℕ) : (0 : Site) ∈ box r := mem_box_norm.mpr (by simp)

private def rim (r : ℕ) := Finset.univ.filter fun x : ↥(box r) => x.val ∉ box (r - 1)

private theorem wired (hb : 0 ≤ β) (hr : 1 ≤ r) :
    arm β (box (r - 1)) 0 ≤ fixed (freeGraph hb (box r)) ⟨0,zero_mem r⟩ (rim r) := by
  let D := box (r - 1)
  let A := box r
  have hs : D ⊆ A := Cut.box_subset (Nat.sub_le _ _)
  have he : incidentBonds D ⊆ internalBonds A := by
    simpa only [D,A,Nat.sub_add_cancel hr] using XY.Current.Packing.incident_box (r - 1)
  let ι : Option ↥D → Option ↥A := Option.map (Ring.Patch.inclusion hs)
  let κ := Ring.Patch.inclusion he
  have hp (x : ↥A) : oneRoot (rim r) x = ι (Ghost.vertex D x.val) := by
    by_cases hx : x.val ∈ D
    · have hn : x ∉ rim r := fun h => (Finset.mem_filter.mp h).2 hx
      rw [oneRoot, ite_eq_right hn, Ghost.vertex, dite_eq_left hx]
      rfl
    have hn : x ∈ rim r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [oneRoot, ite_eq_left hn, Ghost.vertex, dite_eq_right hx]
    rfl
  rw [← Ghost.arm_eq hb (⟨0,zero_mem (r - 1)⟩ : ↥D), ← response_eq_fixed,
    response_one, response_one]
  refine Length.Weak.Exterior.edges _ _ ι κ
    (fun e => hp ((freeGraph hb A).left (κ e)))
    (fun e => hp ((freeGraph hb A).right (κ e))) (fun _ => le_rfl) _ _ ?_
  intro θ
  have hz : (⟨0, zero_mem r⟩ : ↥A).val ∈ D := zero_mem (r - 1)
  rw [hp, Ghost.vertex, dite_eq_left hz]
  rfl

theorem arm_level (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ β ∈ Set.Ioc 0 betaChi, ∀ r : ℕ, 2 ≤ r →
      arm β (box (r - 1)) 0 ≤ H * level β r := by
  obtain ⟨H, hH, h⟩ := remote_of_boundedTwist ht
  refine ⟨H, hH, fun β hb r hr =>
    (wired hb.1.le (by omega : 1 ≤ r)).trans (h β hb r (by omega) r _ _ ?_)⟩
  intro x hx
  have hn := (Finset.mem_filter.mp hx).2
  have he : ((r - 1 : ℕ) : ℝ) < ‖x.val‖ := lt_of_not_ge (mt mem_box_norm.mpr hn)
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at he
  change (r : ℝ) ≤ 4 * ‖x.val - 0‖
  rw [sub_zero]
  linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
