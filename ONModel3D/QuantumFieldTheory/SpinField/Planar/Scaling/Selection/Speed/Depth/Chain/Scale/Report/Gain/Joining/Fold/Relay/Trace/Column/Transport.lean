module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Translate.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Shifted

/-! Transfer every raw fine word at once on the actual domain. The envelope needed for translation is selected before the insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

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

open TreeJet (Baseline Consistent Production late_high Kernel)
variable [Nonempty A] {c : ℕ}

theorem transport (h : Production l T K U) (hsh : Exchange.Shifted l T U)
    (hq : ∀ s i S, Profile.base ∘ Profile.test U s i (S := S) = Meet.Mixing.mean (q s i) S)
    (hd : TreeJet.Layout.budget m N ≤ D) (k : ℕ) (H M : ℝ) :
    ∃ r ≥ 2, ∀ᶠ z : ℕ × ℕ in late l T, ∀ hU : Baseline U z.1 (-(z.2:ℤ)),
      Consistent U z.1 (-(z.2:ℤ)) → Homogeneous (q z.1 (-(z.2:ℤ))) →
      ∀ x : X, ‖x‖ ≤ 1 → ∀ V : Word A (z.2^2) → Direction,
        Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*r) (exp (1/2*z.2)) V →
        Travel (table hU (Layout.domain m z.2) x) k V H M := by
  obtain ⟨D₀,hD,hb⟩ := Epoch.broad h hd k
  obtain ⟨r,hr,ht⟩ := Lag.Translate.translated (U := U) k D₀ H M hD.le
  refine ⟨r,hr,?_⟩
  filter_upwards [hb,hsh k D (3+D₀+H+M),late_high.eventually ht] with
    z hp hmove ht hU hc hh x hx V hV p h₀ ha hpos O P hg hb
  exact ht O P hU hc (hmove x hx _ (Layout.domain_bound hd))
    (hpos.trans (Layout.size_bound hd)) hg (bound hg hb) hb V h₀ ha
    (Epoch.entries_pos hU (hq _ _)) hh (TreeJet.Adjust.probability hU x (hq _ _) _)
    (hp hU x hx) hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
