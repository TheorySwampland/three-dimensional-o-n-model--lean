module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Window

/-! Regroup the bordered term and the two measured convolution rows on the same signed history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Exterior (matched reduce roll charged finiteRow)
open scoped Topology

set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 1536

variable {X E D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {γ η : ℝ}
    {Y J : Family ℕ X (Both (D →L[ℝ] E))}
local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Act" => E →L[ℝ] E
local notation "Op" => Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E)


variable {B : E →L[ℝ] E}
    {U V : Family ℕ X (Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E))}

theorem regroup {Y A C : Family ℕ X (Both (D →L[ℝ] E))}
    (h₁ : Modulo l w v A (Series.apply U Y))
    (h₂ : Modulo l w v C (Series.apply V Y)) :
    Modulo l w v (Move.read (roll D γ 0 B) Y-A+C)
      (Series.apply (Move.fixed X (roll D γ 0 B)-U+V) Y) := by
  have ht : Modulo l w v (Move.read (roll D γ 0 B) Y)
      (Series.apply (Move.fixed X (roll D γ 0 B)) Y) :=
    (Move.fixed_action _ _).symm.modulo v
  have h := ((ht.sub h₁).trans ((apply_sub _ _ _).modulo v)).add h₂
  exact h.trans ((apply_add _ _ _).modulo v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
