module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Driven
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Drift

/-! Keep the analytic period multiplier as part of the same
microscopic trial, even on directions that change under a full period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)

namespace Bare.Rooted

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)

local notation "r" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Network.Flow.Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial

open Acceleration.Start.Local (Repricing Coefficients PeriodReadout)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {P₀ : Tuning κ} {N₀ : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {hw' : η.val < θ.val} {c : ℝ}
    {K : Word A m → Law A} {U : Table.Map X₀.F.Tone → A → Mass X₀.F u}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

theorem Priced.readout (h₀ : Priced X₀ z g n D hw' K U)
    (s₀ : F.Solvable ι P₀ N₀ o V) (data : s₀.PeriodData)
    (h₁ : Slot.Room F u θ (F.ratio.val^3)) (p₁ : Slot.Placement F u)
    (S : (ι → ℝ) →L[ℝ] κ → ℝ) (hc : 1 ≤ c)
    (e : Repricing F X₀.F c η o X₀.o x y)
    (v : ℝ → Fin N₀ → ℝ) (hv : AnalyticAt ℝ v 0) :
    let x' := F.widen η.val θ.val ∘ x
    let y' := X₀.F.widen η.val θ.val ∘ y
    ∃ f : ℝ → Coefficients.Values X₀.F,
      PeriodReadout s₀ h₁ p₁ S X₀.F X₀.o c x' y' v f ∧
      Driven X₀ z g n D hw' K U hc y f := by
  have hstrong := e.widen s₀.steady X₀.stable hw'.le
  obtain ⟨f,hf⟩ := hstrong.readout s₀ h₁ p₁ S data v hv
  exact ⟨f,hf,Priced.drive X₀ z g h₀ hc e.right e.second hf.analytic⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
