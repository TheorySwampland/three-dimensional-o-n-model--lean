module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Calculus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Select

/-! Continuous linear and bilinear operations on normal maps respect the common analytic parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

open Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer

open MeasureTheory
open Letter.Period.Magnetic (N)

namespace Across

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

theorem sub {g : V → ℝ → E} (hf : Across δ f) (hg : Across δ g) :
    Across δ (fun i t => f i t - g i t) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem fixed {x : E} : Across δ (fun _ _ => x) := const _ _

theorem apply {u : V → ℝ → E →L[ℝ] F} (hu : Across δ u) (hf : Across δ f) :
    Across δ (fun i t => u i t (f i t)) := hu.bilinear hf (ContinuousLinearMap.id ℝ _)

theorem comp {u : V → ℝ → Map P Q} {v : V → ℝ → Map Q R} (hu : Across δ u)
    (hv : Across δ v) : Across δ (fun i t => (u i t).comp (v i t)) :=
  hu.bilinear hv (ContinuousLinearMap.compL ℝ _ _ _)

theorem times {u : V → ℝ → Table.Map P} {v : V → ℝ → Map P Q}
    (hu : Across δ u) (hv : Across δ v) :
    Across δ (fun i t => (Flow.times (u i t)).comp (v i t)) :=
  comp (hu.linear Flow.times) hv

theorem select {S : Set P} (h : MeasurableSet S) {u v : V → ℝ → Map P Q}
    (hu : Across δ u) (hv : Across δ v) :
    Across δ (fun i t => Transfer.select S h (u i t) (v i t)) :=
  (comp fixed hu).add (comp fixed hv)

end Across

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
