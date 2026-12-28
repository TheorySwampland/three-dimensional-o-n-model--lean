module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Arm

/-! A local component crossing between indicated radii induces a crossing
in every contained observation band. Different components cannot merge
upon restricting the open edges. -/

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

open Stress.Fixed.Gap
open Stress.Fixed.Construction (cubeWall)
open Delete.Bond (restrict Local local_restrict)

variable {D : Finset Site} {ω : Sample} {i : Fin 2} {t L : ℕ} {a b : ℝ}

/-- Three different components inside the band, with no test on the exterior. -/
def three (t L : ℕ) (i : Fin 2) : Set Sample :=
  restrict (Arm.window t L) ⁻¹' {v | ThreeCrossings (64 * t) L v i}

theorem local_three (t L : ℕ) (i : Fin 2) :
    Local (Arm.window t L) (three t L i) :=
  local_restrict _

/-- The full component of the indicated representative meets both radial sets. -/
def Span (D : Finset Site) (ω : Sample) (i : Fin 2) (a b : ℝ) (z : Site) : Prop :=
  ∃ x y : Site, ‖x‖ ≤ a ∧ b ≤ ‖y‖ ∧ labels D ω i x = labels D ω i z ∧
    labels D ω i y = labels D ω i z

/-- A protected band with the inner crossing sphere well clear of the hole. -/
structure Slice (D : Finset Site) (a b : ℝ) (t L : ℕ) : Prop where
  pos : 1 ≤ t
  long : 64 * (64 * t) ≤ L
  inside : Arm.window t L ⊆ D
  low : a ≤ ((64 * t : ℕ) : ℝ)
  high : (L : ℝ) ≤ b

private theorem wall_of_norm {r : ℕ} {x : Site} (hr : 1 ≤ r) (hx : ‖x‖ = r) :
    x ∈ cubeWall r := by
  refine Finset.mem_sdiff.mpr ⟨Critical.mem_box_norm.mpr hx.le, ?_⟩
  intro hm
  have h := hx.ge.trans (Critical.mem_box_norm.mp hm)
  exact (show r - 1 < r by omega).not_ge (Nat.cast_le.mp h)

private theorem selection (h : Slice D a b t L) {z : Site} (hz : Span D ω i a b z) :
    ∃ u ∈ cubeWall (64 * t), labels D ω i u = labels D ω i z ∧
      ∃ v ∈ cubeWall L, Arm.connected (restrict (Arm.window t L) ω) i u v := by
  obtain ⟨x, y, hx, hy, he, he'⟩ := hz
  have hp := h.pos
  have hl := h.long
  have cover (w : Site) (hw : 64 * t ≤ radius w) (hw' : radius w ≤ L) :
      w ∈ Arm.window t L := by
    rw [Arm.window, Finset.mem_sdiff, Critical.mem_box_norm, Critical.mem_box_norm,
      ← cast_radius, Nat.cast_le, Nat.cast_le]
    omega
  obtain ⟨u, v, hu, hv, h₁, h₂⟩ :=
    excursion (by omega) cover (hx.trans h.low) (h.high.trans hy) (he.trans he'.symm)
  exact ⟨u, wall_of_norm (by omega) hu, h₂.trans he, v,
    wall_of_norm (by omega) hv, label_eq.mp h₁⟩

theorem Slice.three_of_span (h : Slice D a b t L) {z : Fin 3 → Site}
    (hz : ∀ j, Span D ω i a b (z j))
    (hd : ∀ j k, j ≠ k → labels D ω i (z j) ≠ labels D ω i (z k)) :
    ω ∈ three t L i := by
  choose x hx he hy using fun j => selection h (hz j)
  refine ⟨x, fun j => ⟨hx j, hy j⟩, ?_⟩
  intro j k hjk hc
  exact hd j k hjk ((he j).symm.trans
    ((connected_mono h.inside (label_eq.mpr hc)).trans (he k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
