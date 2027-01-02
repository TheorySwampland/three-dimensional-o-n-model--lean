module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Read the true alphabet probabilities and their positivity from the unshifted formal base of every cylinder. -/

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

variable [MeasurableSpace A] {q₀ : Letters A} {v : ℤ}

theorem entries_pos (hb : Baseline E s v)
    (hq : ∀ S, Profile.base ∘ Profile.test E s v (S := S) = mean q₀ S)
    (S : Finset Site) (z : ↥S → A) : 0 < entries q₀ S z := by
  rw [← TreeJet.Adjust.probability hb (0 : X) hq S z]
  exact (table hb S 0).positive z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
