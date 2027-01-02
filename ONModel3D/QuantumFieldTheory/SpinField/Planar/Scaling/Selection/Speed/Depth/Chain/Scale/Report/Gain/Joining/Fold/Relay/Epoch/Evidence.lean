module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Broad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use one production window for both transfer thresholds and both annular accuracies, uniformly in the test direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical NonGaussian Filter MeasureTheory Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open scoped Topology

variable {m L s j n i B : ℕ} {R r : Spacing}
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {U : Set (FieldLaw 2)}

open Reference WordJet TreeJet
open Network.Flow.Mark (Book)

variable {A X κ : Type} [Fintype A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Channel (width m) A} {E : ℤ → Expansion ℕ A X} {T : ℕ → ℕ}
    {d k N : ℕ} {D A₀ C b₀ σ q α : ℝ} {b : Book κ} {a : Arm.Rate}
    {u : Setting ν b D A₀ C q a}

set_option maxHeartbeats 1450000

structure Evidence (K : Channel (width m) A) (u : Setting ν b D A₀ C q a)
    (d j k : ℕ) (σ M H : ℝ) (Q : Model (↥(Relay.Layout.domain m j) → A)) : Prop where
  first : Transferable K d j k (Arm.test σ k j) u.δ (exp (-M*j)) Q
  second : Transferable K d j k (Arm.test σ k j) u.γ (exp (-M*j)) Q
  inner : StableLaw K d j k (Arm.test σ k j) (Relay.Layout.precision u) (exp (-M*j)) Q
  outer : StableLaw K d j k (Arm.test σ k j) (Relay.Layout.precision u) (exp (-H*j)) Q

theorem evidence (h : Production l T K E) (hd : TreeJet.Layout.budget m N ≤ d)
    (u : Setting ν b D A₀ C q a) (k : ℕ) (hσ : 0 < σ) (M H : ℝ) :
    ∀ᶠ z : ℕ × ℕ in late l T, ∀ hE : Baseline E z.1 (-(z.2:ℤ)),
      ∀ x : X, ‖x‖ ≤ 1 → Evidence K u d z.2 k σ M H (table hE (Relay.Layout.domain m z.2) x) := by
  have ha := u.tuning.room
  have hb := u.tuning.narrow
  have hp := h.stable d k hσ (Relay.Layout.precision_pos u)
  filter_upwards [h.transferable d k hσ ha.1 ha.2 M,h.transferable d k hσ hb.1 hb.2 M,
    hp M,hp H] with z h₀ h₁ h₂ h₃ hE x hx
  exact ⟨h₀ hE x hx _,h₁ hE x hx _,h₂ hE x hx _ (Relay.Layout.domain_bound hd),
    h₃ hE x hx _ (Relay.Layout.domain_bound hd)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
