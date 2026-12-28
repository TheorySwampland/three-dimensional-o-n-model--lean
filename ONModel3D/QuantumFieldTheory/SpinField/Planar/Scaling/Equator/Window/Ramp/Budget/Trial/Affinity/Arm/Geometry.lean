module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Diagram
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch

/-! Build the two pin interfaces on arbitrary translated lattice cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState)
open NonGaussian (betaChi)

open Stress.Fixed.Construction
open Thin.Power (mem_shell local_edge)

variable {Λ : Finset Site} {x : Site} {r n a b : ℕ}

private theorem inside (x : Site) (h : a ≤ b) : move x (box a) ⊆ move x (box b) :=
  Finset.map_subset_map.mpr (Angle.box_le_box h)

private theorem separation (x : Site) (Λ : Finset Site) (hab : a + 2 ≤ b) :
    Separate (region Λ (move x (box a))) (region Λ (Λ \ move x (box (b - 1))))
      (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi) := by
  intro e _
  have h (y : ↥Λ) (hy : y ∈ region Λ (move x (box (a + 1)))) :
      y ∉ region Λ (Λ \ move x (box (b - 1))) :=
    fun h' => (Finset.mem_sdiff.mp (mem_region.mp h')).2
      (inside x (by omega : a + 1 ≤ b - 1) (mem_region.mp hy))
  rcases local_edge Λ x (Nat.succ_pos a) e with h' | h'
  · exact .inr ⟨h _ h'.1, h _ h'.2⟩
  · exact .inl h'

private theorem in_boundary (x : Site) (Λ : Finset Site) (ha : 1 ≤ a) :
    Stress.Fixed.Gap.Arm.Uncolored.Boundary (region Λ (move x (box a)))
      (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi) (region Λ (move x (cubeWall a))) := by
  intro e _ he
  have h := (local_edge Λ x ha e).resolve_left he
  exact ⟨fun hu => mem_region.mpr (mem_shell.mpr
    ⟨mem_region.mp hu, mt mem_region.mpr h.1⟩), fun hv =>
    mem_region.mpr (mem_shell.mpr ⟨mem_region.mp hv, mt mem_region.mpr h.2⟩)⟩

private theorem out_boundary (x : Site) (Λ : Finset Site) (hb : 1 ≤ b) :
    Stress.Fixed.Gap.Arm.Uncolored.Boundary (region Λ (Λ \ move x (box (b - 1))))
      (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi) (region Λ (move x (cubeWall b))) := by
  intro e _ he
  have h (y : ↥Λ) (hy : y ∉ region Λ (move x (box (b - 1)))) :
      y ∈ region Λ (Λ \ move x (box (b - 1))) :=
    mem_region.mpr (Finset.mem_sdiff.mpr ⟨y.property, mt mem_region.mpr hy⟩)
  have h' := (local_edge Λ x hb e).resolve_right fun hn => he ⟨h _ hn.1, h _ hn.2⟩
  exact ⟨fun hu => mem_region.mpr (mem_shell.mpr
    ⟨mem_region.mp h'.1, (Finset.mem_sdiff.mp (mem_region.mp hu)).2⟩), fun hv =>
    mem_region.mpr (mem_shell.mpr
      ⟨mem_region.mp h'.2, (Finset.mem_sdiff.mp (mem_region.mp hv)).2⟩)⟩

theorem diagram (hr : 1 ≤ r) (ha : r ≤ a) (hab : a + 2 ≤ b) (hn : b ≤ n)
    (hΛ : move x (box n) ⊆ Λ) :
    Diagram Λ (move x (box a)) (Λ \ move x (box (b - 1)))
      (move x (box r)) (Λ \ move x (box (n - 1)))
      (move x (cubeWall a)) (move x (cubeWall b)) := by
  have h₁ : 1 ≤ a := hr.trans ha
  have h₂ : 1 ≤ b := by omega
  refine ⟨(inside x (by omega : a ≤ n)).trans hΛ, Finset.sdiff_subset, inside x ha,
    ?_, fun _ hy => (mem_shell.mp hy).1, ?_,
    Finset.map_nonempty.mpr (Angle.wall_nonempty h₁),
    Finset.map_nonempty.mpr (Angle.wall_nonempty h₂), ?_,
    separation x Λ hab, in_boundary x Λ h₁, out_boundary x Λ h₂⟩
  · intro y hy
    obtain ⟨hy, hn'⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨hy, fun h => hn' (inside x (by omega : b - 1 ≤ n - 1) h)⟩
  · intro y hy
    have h := mem_shell.mp hy
    exact Finset.mem_sdiff.mpr ⟨hΛ (inside x hn h.1), h.2⟩
  · exact Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (inside x (by omega : a ≤ b - 1) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
