module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Uniformly remove the cutoff at each child against all original words within their single exponential envelope. -/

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

open Meet.Mixing (mean)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q₀ : ℕ → ℤ → Letters A}

def Returns (Q : Model (↥(Relay.Layout.domain m j) → A)) (k : ℕ)
    (V : Word A (j^2) → Direction) (σ H M : ℝ) :=
  ∀ {p : Site} (hz : Relay.Layout.initial p j ⊆ Relay.Layout.domain m j)
    (O : (↥(Relay.Layout.domain m j) → A) → Direction),
    (∀ y, testNorm k 1 (O y) ≤ exp (H*j)) →
    testNorm k 1 (Q.law (O * Relay.center Q (V ∘ crop (z := p) (W := box (j^2)) hz)) -
      Q.law (O * Relay.center Q ((Truncate.cut k (exp (σ*j)) ∘ V) ∘
        crop (z := p) (W := box (j^2)) hz))) ≤ exp (-M*j)

theorem returns (h : Production l T K E)
    (hq : ∀ s i S, Profile.base ∘ Profile.test E s i (S := S) = mean (q₀ s i) S)
    (hd : TreeJet.Layout.budget m N ≤ d) (k : ℕ) (hσ : 0 < σ) (H M : ℝ) :
    ∃ r ≥ 2, ∀ᶠ z : ℕ × ℕ in late l T, ∀ hE : Baseline E z.1 (-(z.2:ℤ)),
      Homogeneous (q₀ z.1 (-(z.2:ℤ))) → ∀ x : X, ‖x‖ ≤ 1 →
      ∀ V : Word A (z.2^2) → Direction,
        Potential.Posterior.Envelope (q₀ z.1 (-(z.2:ℤ))) k (2*r) (exp (σ/2*z.2)) V →
        Returns (table hE (Relay.Layout.domain m z.2) x) k V σ H M := by
  obtain ⟨A₀,_,hb⟩ := broad h hd k
  obtain ⟨r,hr,hu⟩ := Truncate.visit hσ k A₀ H M
  refine ⟨r,hr,?_⟩
  filter_upwards [hb,late_high.eventually hu] with z he ht hE hh x hx V hv p hz O ho
  exact ht _ V O (entries_pos hE (hq _ _)) hh
    (TreeJet.Adjust.probability hE x (hq _ _) _) hz (he hE x hx) hv ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
