module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Fund
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Store one restored table and the two measured predictions at each stop of a physical arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Clock (Fund)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {α : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {hp : ‖p‖ ≤ width m}

def tolerance (F : Flow.Frame κ) (r : Spacing) (i : ℕ) (G β : ℝ) :=
  G * (Layout.level F.ratio r i).val ^ (-β)

structure Row (a : Fund ν b D₀ A₀ C b₀ B) (hν : IsFreeBoundaryState betaChi ν)
    (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (α : Sensor A 0 L) (Q : Model (↥(Layout.domain m j) → A))
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X)
    (k P : ℕ) (Z G β σ H A₂ τ : ℝ) (u : Readout A ℝ m N j ρ) where
  child : Readout A ℝ m N j ρ
  parent : Readout A ℝ m N j ρ
  fine : Readout A Direction m N j ρ
  coarse : Readout A Direction m N j ρ
  resolved : Restore.Resolved hν h hi α u Z a.η
  first : Restore.Terminal.Close h hi α Q child u G (tolerance F r i G β)
  second : Restore.Terminal.Close h hi α Q parent u G (tolerance F r i G β)
  measured : Relay.Positive.Terminal h hi hp Q lab E s x k P σ (precision a.u) D₀ H A₂ τ
    child parent fine coarse

omit [Fintype κ] in
theorem tolerance_le (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (hG : 0 ≤ G) (hβ : 0 < β) :
    0 ≤ tolerance F r i G β ∧ tolerance F r i G β ≤ G := by
  have h₁ : 1 ≤ (Layout.level F.ratio r i).val :=
    (show (1:ℝ) ≤ 128 by norm_num).trans (h.plan.zone i hi).large_radius
  refine ⟨mul_nonneg hG (Real.rpow_nonneg (zero_le_one.trans h₁) _),?_⟩
  exact mul_le_of_le_one_right hG (Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr hβ.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
