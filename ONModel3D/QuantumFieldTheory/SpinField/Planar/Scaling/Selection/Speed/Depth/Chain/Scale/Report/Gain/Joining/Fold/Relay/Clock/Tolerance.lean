module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Fund
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Constant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Prove the actual menu accuracy under the one tolerance already reserved for every shifted center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Accuracy)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A κ : Type} [Fintype A] [Fintype κ]
    {m N j B n i L n₀ D l k : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {θ A₀ C b₀ ε G Z D₀ M σ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {g : ℕ → Readout A ℝ m N j ρ}

local notation "x₀" => center 0 L p
local notation "X₀" => Short.inner hν R b.unit b.base b.left
local notation "Z₀" => Short.outer hν R b.unit b.base b.right

theorem Fund.accuracy (a : Fund ν b D₀ A₀ C b₀ B)
    (hz : 1 ≤ Z) (hh : Z ≤ D₀)
    {hi : i ≤ n} {u : Readout A ℝ m N j ρ}
    (hd : Restore.Resolved hν h hi P u Z a.η) :
    let t := wall L B R r i
    Accuracy ν P x₀ (X₀ t) (Z₀ t)
      (h.inside hi (Compare.lift u) u) (h.outside hi (Compare.lift u) u) (a.δ/2) := by
  have he := a.small
  have hc := a.positive
  have h₁ := a.u.positive
  have h₂ := a.u.tuning.weight
  refine Relative.recovered hd _ a.u.budget hz he.le a.u.replacement h₁
    a.cost hc (half_pos a.slack.positive).le (le_trans ?_ a.inside) (le_trans ?_ a.outside)
  · unfold TreeJet.Replace.loss
    gcongr
  unfold TreeJet.Replace.loss
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
