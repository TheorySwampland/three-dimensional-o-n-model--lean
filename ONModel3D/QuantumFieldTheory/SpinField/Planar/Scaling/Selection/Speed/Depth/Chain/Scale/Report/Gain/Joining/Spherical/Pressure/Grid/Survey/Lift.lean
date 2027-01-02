module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Survey.Refinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Reading

/-! Shrink the scalar parameter after choosing each analytic test,
then transfer all estimates to the stationary zero set. The measured
row and the inverse series retain the same underlying table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual


open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Network.Volume (unitVolume)
open Filter
open Registration
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ P d u : ℝ} [FiniteDimensional ℝ (low Q Δ 3)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η : Wide} {X : Supply κ Q Δ 3 d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)
    {I : Type} (f : Filter I) (L₀ : I → Kernel 2) (δ₀ : I → ℝ)

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 6144

open Acceleration.Start
open Pressure.Grid.Actual (Evolution)

variable {t J c L₀ δ₀} [NormedAddCommGroup I] [NormedSpace ℝ I] [FiniteDimensional ℝ I]
    {κ₁ : Type} [Fintype κ₁] {φ : I → κ₁ → ℝ}
    {a : Window t J c (𝓝[Set.ofPred (fun y => φ y = 0)] 0) L₀ δ₀}
    {M : Model t.frame} {u₀ θ : Wide}

theorem Stationary.refinements (h : Stationary (φ := φ) a M u₀ θ)
    (hφ : ∀ i, AnalyticAt ℝ (fun z => φ z i) 0) (h₀ : φ 0 = 0)
    (χ : Atlas.Resolution) (hN : M.radius ≤ (χ.N:ℝ))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ i in 𝓝[Set.ofPred (fun y => φ y = 0)] 0,
      ∀ b : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ,
        Observed t X (L₀ i) (δ₀ i) (a.x i) (a.v i) b →
        ∀ᶠ N in atTop, 0 < N ∧ ∃ B ≥ (1:ℝ), ∃ α : ℝ,
          |α| * (4*factor B (θ.val-u₀.val)) ≤ min ρ (ρ^2) ∧
          ∃ E : Evolution Q M b (χ.width N) u₀ θ B α,
            Global.Seed.Program u₀ θ B E.L (1/(χ.N:ℝ)) (3*M.radius) := by
  refine Experiment.Direction.lift hφ h₀ ?_
  intro ι₀ hι π hπ hz
  obtain ⟨B,hB,h₁⟩ := h χ.N χ.hN hN π hπ hz
  filter_upwards [h₁,time_small u₀ θ B hρ] with α h₂ hα v b hb
  filter_upwards [refined χ (h₂ v b hb)] with N h₃
  exact ⟨h₃.1,B,hB,α,hα,h₃.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
