module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Warning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Wall

/-! A later inspection can retain the entire alarm knowing only the walls of those queries that actually passed the inner cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics MeasureTheory NonGaussian
open Experiment (Layout)
open Shield.Layer (Issue Sensor Bias Target)
open Shield.Layer.Sensor (board)
open Shield.Layer.Spot (probes Priced)
open Shield.Raw (Weight Draw hits)
open History (Stage Disclosure)
open Recovery.Letter (Word)
open Frontier (Ordered Batch moment)
open Real (exp)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m} {o : Space} {z : Site}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {σ : Sensor L} {b : U → B}
    {s : List (Stage (Word B m × U))} {mask : Issue L s.length → Prop}
    {d k m₀ : ℕ} {α δ β : ℝ}
    {μ ν : Weight L.region (L.State B U)} {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)} {fee : Bias (board σ b)}
    {h e : ℕ}

namespace Scene

open Raw.Gate (Bundle)
open Frontier (reading total)
open Joining.Projection (costAt)

variable {g : Scene L ℓ N v R o σ} {c : Choice R (ranks s.length R) m₀ α δ β}
    {t₀ : ℕ}

open Raw (Evidence)
open Raw.Gate (Route ringLetters Recorded)
open Shield.Layer (rangeTo)
open Shield.Layer.Spot (panel)
variable {u : MeshScale m} {S : Set Space} {ε : ℝ}
    {f : Scene L ℓ (h+1) v R (axis 1 z) σ}

omit [Nonempty B] [Nonempty U] in
theorem alerts_saved (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks s.length R) m₀ α δ β) (p : g.Plan c k d e t₀)
    (u : MeshScale m) (b : U → B)
    (μ ν : Weight L.region (L.State B U))
    (ha : ∀ i : Query L s.length ℓ N v R o,
      (e:ℝ) ≤ dist o ((g.mesh (maskAt L s.length)).center i) →
      ∀ y, dist (u.center L (Shield.Layer.Issue.source i.val)) y ≤ (R+2:ℝ)*u.side N → y ∈ S) :
    Recorded (u.reserve ℓ σ b S).read (g.alerts s b c p μ ν).score := by
  let mask := maskAt L s.length
  let V := probeAt g s b c mask k d μ ν
  refine Raw.Gate.keep_warning (V := V) (c.budget (g.mesh mask)) p (Nat.cast_nonneg _) ?_
  intro i hi
  exact u.wall g i (ha i (begins hi (zero_le_one.trans c.big)))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
