module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Pullback
import Mathlib.Tactic.Linarith

/-! Project a test at its actual chart location with the corresponding amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

variable {μ : FieldLaw 2} {Z : Finset Site} {m N : ℕ} {i : Site}

open Spherical.Atlas
variable {s : Resolution} {z x : Point 2} {i : Fin (s.count m)} {d : Spacing} {c ε : ℝ}

variable {Δ : ℝ} {j : Fin (s.count m)}
    {v w : Cell μ U (Recovery.Smooth.Exterior.outside (margin m))}
    {q n : ℕ} {L : Finset Index} {y y' : Site} {a : Spacing}

def project (s : Resolution) (m : ℕ) (i : Fin (s.count m)) (d : Spacing) (z : Point 2)
    (x : Point 2) := d.val • (s.site m i probe x - z)

def amplitude (s : Resolution) (m : ℕ) (i : Fin (s.count m)) (d : Spacing) (Δ : ℝ)
    (x : Point 2) := (d.val * s.scaleAt m i probe x) ^ (Δ-3)

theorem At.pullback (h : At s m i d z Δ v) :
    Pullback (project s m i d z) (amplitude s m i d Δ) v.image := by
  refine ⟨fun p hp j => h.2.1 j p ?_,fun j y hy => ?_⟩
  · have hh : ‖p‖ ≤ 1/2 := hp
    exact (Collision.Ring.radius_le_two_norm p).trans (show 2*‖p‖ ≤ (1:ℝ) by linarith)
  obtain ⟨u,hu,he⟩ := h.2.2 j (subset_tsupport _ hy)
  exact ⟨u,tests_supported j hu,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
