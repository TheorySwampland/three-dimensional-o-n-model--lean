module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.CostBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Terminal
import Mathlib.Tactic.Positivity

/-! Choose the common analytic interval and the physical test allowance before varying the direction or any box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Acceleration.Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


open Finset Metric Turn.Draw.Local
open Acceleration.Scalar (Hull)
open Acceleration.Register (Packet)
open Translation.Packet (labels packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Translation.Packet (capacity)
open Real (exp)
open Reference
open Recovery.Letter (Word)
variable [MeasurableSpace A] {ρ ω κ₄ C₀ : ℝ} {q₀ : ℕ}

theorem common_interval (hC : 0 < C₀) (hr : 0 < ρ) (hω : 0 < ω)
    (hκ : 0 < κ₄) (hq : 0 < q₀)
    (b L R : ℝ) (d₀ : ℕ) (hR : 0 < R) :
    let K := max T 0 * (C₀/2)
    ∃ ε > (0:ℝ), ε ≤ ρ ∧ ε ≤ ω ∧
      (∀ s : ℝ, 0 < s → s ≤ ε →
        exp (4*b*s*d₀) ≤ 2 ∧ exp (2*b*s) ≤ 3/2 ∧ L*s ≤ 1/2) ∧
      (∀ᶠ t : ℝ in 𝓝 0, |t| < ε ∧ |t| < ε/2/2 ∧ 2*(K*|t|) ≤ R) ∧
      ∀ (o : Acceleration.Euclidean.Program X₀.F r H δ η θ C)
        (curve : ℝ → Table.Map X₀.F.Tone) (Y : Panel X₀ z g o hp curve M P D),
        Y.costBound = C₀ → ρ < Y.disk →
        CanPrepare (Word A m) m H (16*Y.costBound) (2*((q^2)⁻¹/ρ)) κ₄ q₀ ε ∧
        ∀ base zone c mask, (Y.trial base zone c mask).Disk ε K := by
  intro K
  have hq' := zero_lt_one.trans_le hp.one
  obtain ⟨ε,hε,h₁,h₂,hK,h₃,h₄,h₅⟩ := uniform_cost (A := Word A m) g.geometry
    (show 0 < 16*C₀ by positivity) (show 0 < 2*((q^2)⁻¹/ρ) by positivity)
    hκ hq hr hω K b L R d₀ hR
  refine ⟨ε,hε,h₁,h₂,h₄,h₅,?_⟩
  intro o curve Y hc hdisk
  exact ⟨by rw [hc]; exact h₃,Y.disk_of_cost hc hε (h₁.trans hdisk.le) hK⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
