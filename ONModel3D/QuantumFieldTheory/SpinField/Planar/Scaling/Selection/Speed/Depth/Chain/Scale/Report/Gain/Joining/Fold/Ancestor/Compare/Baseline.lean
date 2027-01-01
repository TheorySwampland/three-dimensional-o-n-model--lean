module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Entry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The base row is the probability of the observed cylinder on the original signed expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Filter Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open scoped Topology

section
variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {n : ℕ → ℕ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {D : Detector A X} {L : Selection.Layer.Word.Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}

theorem baseline (h : Selection.Layer.Word.Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r) :
    BaseRow l n z (B.cylinders.words t r) := by
  exact Filter.Eventually.of_forall fun s i _ _ S w x =>
    h.initial hs i S w s (fun _ => x)
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
