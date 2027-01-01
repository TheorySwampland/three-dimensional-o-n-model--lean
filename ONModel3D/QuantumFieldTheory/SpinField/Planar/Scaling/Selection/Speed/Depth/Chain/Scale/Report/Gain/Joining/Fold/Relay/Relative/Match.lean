module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Physical.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Price a small real template error by the inner observation's wall prediction. Reserve the absolute cost for the ring transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}

structure Matched (ν : ProbabilityMeasure Ω)
    (Q : Model (↥S → A)) (T : Kernel (↥S → A) J) (R : Kernel (↥S → A) I)
    (P : Sensor A 0 L) (z : Site) (B m : ℕ) (M δ η : ℝ)
    (F : κ → Test m) (G : κ → Outer)
    (inside : κ → J → ℝ) (outside : κ → (I → ℝ) → ℝ) : Prop where
  valid : 0 < m
  scale : 1 ≤ B
  source : R.Housed P z m
  paid : Residual Q T R P z m η
  cap : ∀ i y, |inside i y| ≤ M
  column : ∀ i, ∀ n ≥ m, prediction ((F i).val - T.shifted P z (inside i)) n ≤ δ
  row : ∀ (f : I → ℝ) j,
    |entry ν G (input source f) j-outside j f| ≤ δ*prediction (R.shifted P z f) m

def drag (κ : Type) [Fintype κ] (M C : ℝ) :=
  Fintype.card κ * (span κ * (2*C+1) + span κ * M)

theorem drag_nonneg (κ : Type) [Fintype κ] (hM : 0 ≤ M) (hC : 0 ≤ C) :
    0 ≤ drag κ M C := by
  have h := span_nonneg κ
  unfold drag
  positivity

theorem overhead (κ : Type) [Fintype κ] (hM : 0 ≤ M) (hC : 0 ≤ C) :
    1 ≤ surcharge κ (C+1) M :=
  le_add_of_nonneg_right (drag_nonneg κ hM (add_nonneg hC zero_le_one))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
