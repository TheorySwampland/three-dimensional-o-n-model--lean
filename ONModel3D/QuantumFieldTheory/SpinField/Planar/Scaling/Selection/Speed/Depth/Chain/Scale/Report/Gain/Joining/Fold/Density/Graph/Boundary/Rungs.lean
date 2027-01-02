module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Phase

/-! Use the actual compensated ladders and the prescribed sequence of unit factors. The outer equation may transpose each rung before applying its time delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring

variable {P G W : Type} [MeasurableSpace P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {κ : Type} {F : Frame κ} {o : F.Tables} {δ τ : ℝ}
    {M : F.Tables → G →L[ℝ] G}

local notation "Col" => G →L[ℝ] W
local notation "Mtx" => W →L[ℝ] W
local notation "Op" => G →L[ℝ] G
local notation "Act" => (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {V : Flow.Family → ℝ}

variable (s : F.Solvable ι N r o V) (α : Wide) (β : F.Quantity o ℕ)
    (hβ : β.weight = Weight.one)
    (L : ((κ → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] W →L[ℝ] W) (out : Bool)

def ladder : F.Quantity o ((κ × κ) × ℕ) :=
  (s.ladder.pull (fun q : (κ × κ) × ℕ => (q.2,q.1)) .of_discrete).times
    (β.pull Prod.snd .of_discrete) rfl (Symbol.pull_one hβ _ _)

def rungs (τ : ℝ) (T : F.Tables) (B : Op) : Act :=
  lifted (ladder s β hβ) α (L.comp Flow.matrix) F.release F.long out 1 τ T B

theorem rungs_analytic [CompleteSpace G] (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hm : AnalyticAt ℝ M o) (h₀ : M o = 0) :
    AnalyticAt ℝ (fun T => rungs s α β hβ L out τ T (M T)) o :=
  lifted_analytic (ladder s β hβ) α (L.comp Flow.matrix) F.release F.long out 1 hτ hm h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
