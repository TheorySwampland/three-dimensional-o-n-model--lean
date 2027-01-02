module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Physical.Homogeneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! Choose a single moment order for the whole moving insertion,
then use the posterior envelope on the same late cylinder for every
pair of bounded directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical

open Critical Filter MeasureTheory Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (late table)
open Real (exp)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N D : ℕ} {l : Filter ℕ} {T : ℕ → ℕ} {σ : ℝ}
    {K : Channel (width m) A} {γ : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Expansion ℕ A X}

theorem returns (hu : Exchange.Inputs l T K γ q U)
    (hd : TreeJet.Layout.budget m N ≤ D) (k : ℕ) (hσ : 0 < σ) (H : ℝ)
    (W : ℕ → ∀ j : ℕ, X → X → Word A (j^2) → Direction)
    (hW : ∀ n ≥ 2, ∀ ε > (0:ℝ), ∀ᶠ z : ℕ × ℕ in late l T,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*n)
          (exp (ε*z.2)) (W z.1 z.2 x y)) :
    ∀ᶠ z : ℕ × ℕ in late l T, Homogeneous (q z.1 (-(z.2:ℤ))) →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ y : X, ‖y‖ ≤ 1 →
        Epoch.Returns (table (U := U) (hu.baseline z.1 (-(z.2:ℤ))) (Layout.domain m z.2) x)
          k (W z.1 z.2 x y) σ H (Record.accuracy m σ) := by
  obtain ⟨n,hn,h⟩ := Epoch.returns hu.production hu.base hd k hσ H (Record.accuracy m σ)
  filter_upwards [h,hW n hn _ (half_pos hσ)] with z hr he hh x hx y hy
  exact hr (hu.baseline z.1 (-(z.2:ℤ))) hh x hx _ (he x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch.Physical
end
