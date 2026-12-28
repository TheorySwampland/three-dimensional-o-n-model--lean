module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Band

/-! Enlarging the omitted core leaves the crossing spheres untouched.
This gives room to separate the inspected bonds from the first cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

namespace Trim

open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Gap
open Delete.Bond (restrict Local local_restrict)

variable {ω : Sample} {i : Fin 2} {t L : ℕ}

def narrow (t L : ℕ) : Set Sample :=
  restrict (Arm.window (2*t) L) ⁻¹' {v | BadSix (64*t) L v}

theorem narrow_local (t L : ℕ) : Local (box L \ box (8*t) : Finset Site) (narrow t L) := by
  rw [show 8*t = 4*(2*t) by omega]
  exact local_restrict _

private theorem sphere {r : ℕ} (hr : 1 ≤ r) (x : Site) :
    x ∈ cubeWall r ↔ ‖x‖ = r := by
  rw [cubeWall, Finset.mem_sdiff, Critical.mem_box_norm, Critical.mem_box_norm,
    ← cast_radius, Nat.cast_le, Nat.cast_le, Nat.cast_inj]
  omega

private theorem transfer (ht : 1 ≤ t) (hL : 64*(64*t) ≤ L)
    (h : ω ∈ three t L i) :
    ThreeCrossings (64*t) L (restrict (Arm.window (2*t) L) ω) i := by
  obtain ⟨x,hx,hd⟩ := h
  have hs : Arm.window (2*t) L ⊆ Arm.window t L := by
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨ha, fun h => hb (Critical.Cut.box_subset (by omega) h)⟩
  have cover (z : Site) (hz : 64*t ≤ radius z) (hz' : radius z ≤ L) :
      z ∈ Arm.window (2*t) L := by
    rw [Arm.window, Finset.mem_sdiff, Critical.mem_box_norm, Critical.mem_box_norm,
      ← cast_radius, Nat.cast_le, Nat.cast_le]
    omega
  have hs₁ : 1 ≤ 64*t := by omega
  have hs₂ : 1 ≤ L := by omega
  have cut (j : Fin 3) : ∃ u v : Site, ‖u‖ = ((64*t : ℕ) : ℝ) ∧ ‖v‖ = L ∧
      labels (Arm.window (2*t) L) ω i u = labels (Arm.window (2*t) L) ω i v ∧
      labels (Arm.window t L) ω i u = labels (Arm.window t L) ω i (x j) := by
    obtain ⟨ha,y,hb,he⟩ := hx j
    exact excursion (by omega) cover ((sphere hs₁ _).mp ha).le
      ((sphere hs₂ _).mp hb).ge (label_eq.mpr he)
  choose u v hu hv h₁ h₂ using cut
  refine ⟨u, fun j => ⟨(sphere hs₁ _).mpr (hu j), v j, (sphere hs₂ _).mpr (hv j),
    label_eq.mp (h₁ j)⟩, ?_⟩
  intro j k hjk he
  exact hd j k hjk (label_eq.mp ((h₂ j).symm.trans
    ((connected_mono hs (label_eq.mpr he)).trans (h₂ k))))

theorem to_narrow (ht : 1 ≤ t) (hL : 64*(64*t) ≤ L) :
    three t L 0 ∩ three t L 1 ⊆ narrow t L := by
  intro ω h i
  fin_cases i
  · exact transfer ht hL h.1
  · exact transfer ht hL h.2

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
