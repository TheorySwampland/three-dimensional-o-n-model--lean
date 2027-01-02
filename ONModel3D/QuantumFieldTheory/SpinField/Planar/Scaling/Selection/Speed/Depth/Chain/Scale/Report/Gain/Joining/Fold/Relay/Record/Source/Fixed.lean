module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Fixed.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Fund
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Budget

/-! Fix the thickness and wall threshold before any subsequent
choice of precision. The transfer and stability estimates are then
uniform over every permitted direction at a late visit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Source

open Critical Filter NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open TreeJet (Baseline late late_high Production)
open Relay.Clock (Fund Budget)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {b : Book κ} {D₀ A₀ C b₀ : ℝ} {m B : ℕ}
    {l : Filter ℕ} {T : ℕ → ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}

theorem fixed (hν : IsFreeBoundaryState betaChi ν) (a : Fund ν b D₀ A₀ C b₀ B)
    (hp : Production l T K U) (hbase : ∀ s j, Baseline U s j) (k : ℕ) :
    ∃ N ≥ 1, ∃ n₀ u : ℕ, u ≤ N ∧
    ∀ D ≥ TreeJet.Layout.budget m N, ∀ l₀ : ℕ, ∀ σ > (0:ℝ),
    ∀ (t : Budget a.u k l₀ 2 σ) (A₂ : ℝ), ∀ᶠ z : ℕ × ℕ in late l T,
      Relay.Relative.Resolution ν z.2 N n₀ (TreeJet.Transfer.ring hν).choose ∧
      TreeJet.Thick.Twin ν (TreeJet.Thick.aperture hν).choose u n₀ z.2 ∧
      ∀ x : X, ‖x‖ ≤ 1 → Epoch.Evidence K a.u D z.2 k σ t.c A₂
        (TreeJet.table (U := U) (hbase z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x) := by
  obtain ⟨u,n₀,d,_,hh⟩ := Epoch.Fixed.threshold hν
  obtain ⟨hu,hw⟩ := hh (max d 1) (le_max_left ..)
  refine ⟨max d 1,le_max_right ..,n₀,u,hu,?_⟩
  intro D hd l₀ σ hσ t A₂
  filter_upwards [late_high.eventually hw,Epoch.evidence hp hd a.u k hσ t.c A₂]
    with z h₁ h₂
  exact ⟨h₁.1,h₁.2,h₂ (hbase z.1 (-(z.2:ℤ)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record.Source
