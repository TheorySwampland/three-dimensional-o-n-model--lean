module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Step

/-! The signed inclusion transports each guide step back to the
unprojected transition on the exact widths of the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell)
open Projection.Carrier (State)
open Pressure.Grid (canvas)
open Tower
open scoped Classical

variable {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace W] {ε H k a : ℝ} {n b m : ℕ} (ha : 0 ≤ a)
    (A : ∀ n, Cell n → W →L[ℝ] sheet ε)
    (hA : ∀ n i, ‖A n i‖ ≤ H) (hk : 1+H ≤ k)

local notation "C" => State W (sheet ε)
local notation "V" => Pressure.Grid.Body

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable (o : Projection.Section E (Carrier.State W (sheet ε))) (z : ℝ)
    (T : ∀ n, V (n*b) ha E →L[ℝ] V n ha E)

def direct (ha : 0 ≤ a) (T : ∀ n, V (n*b) ha E →L[ℝ] V n ha E) {j l : ℕ}
    (e : j = l*b) : V j ha E →L[ℝ] V l ha E := e.symm ▸ T l

theorem guide {r : E →L[ℝ] E} (s : Signed o r ε) (hr : ∀ x, ‖r x‖ = ‖x‖)
    (h : ε^2 = 1) {j l : ℕ} (e : j = l*b)
    (hT : ∀ y, each (canvas l ha) r (T l y) = T l (each (canvas (l*b) ha) r y))
    (x : (field ha A hA hk j).V) :
    inclusion ha A hA hk o l
      (Guide.step (field ha A hA hk) (slope ha A hA hk o z T) e x) =
      z • direct ha T e (inclusion ha A hA hk o j x) := by
  subst j
  exact differential s hr h z (T l) hT x

theorem identity_step {j l : ℕ} (e : j = l*b) (U : V (l*b) ha E →L[ℝ] V l ha E)
    (he : T l = U) :
    direct ha T e = (e.symm ▸ U : V j ha E →L[ℝ] V l ha E) := by
  subst j
  exact he

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
