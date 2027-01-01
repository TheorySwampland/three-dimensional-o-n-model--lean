module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Sheet
import Mathlib.Tactic.Linarith

/-! Choose the strict gap between a changed cell and an adjacent unchanged
letter before choosing the mesh. One initial graph serves all sufficiently
fine meshes and all sufficiently large registration ranges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry
open Critical MeasureTheory NonGaussian Stress
open Gain.Ladder (tri width_tri)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open scoped Classical Topology

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η) {w l k M : ℕ}
    {H σ ε T : ℝ} {book : Flow.Mark.Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {p₀ ψ : RealTest} {c : Spacing} {e : Tag.Gain} {i j n : ℕ}
    {f : Piece.Row i j → RealTest} {R : Tag.Vector (Piece.Row i j) → Law A}
    {d₀ : ℝ} {h : Tag.Fits ν ε f R e d₀} {hψ : Stair.Interior ψ}
    {ρ : Group3 →* Equiv.Perm A} {ξ θ₀ δ₀ τ α γ t η₀ : ℝ}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

theorem mesh_range :
    ∃ δ > (0:ℝ), δ ≤ 1/10 ∧ u + (1/2+δ) < 1 ∧
      ∀ᶠ l in atTop, ∀ᶠ H in atTop, Euclidean.Range u (scale X₀.F l).val H δ := by
  let δ := (1/2-u)/2
  have hp : 0 < δ := half_pos (sub_pos.mpr X₀.h.upper)
  have hl : δ ≤ 1/10 := by unfold δ; linarith only [X₀.h.lower]
  refine ⟨δ,hp,hl,?_,?_⟩
  · unfold δ
    linarith only [X₀.h.upper]
  filter_upwards [Euclidean.scales X₀.F] with l h
  exact Euclidean.ranges u (scale X₀.F l).property h hp hl

def Generates (Q : FieldLaw 2) (Δ σ : ℝ) (sp : Flow.Spectrum Q Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D) (ρ : Group3 →* Equiv.Perm A)
    (T₁ : Reader (A × Tag.Bits)) {ε₁ : ℝ} (hε : 0 < ε₁) (aux : ℕ → Prop) : Prop :=
  ∀ {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X : Supply κ Q Δ p d u η) {w M k : ℕ} {book : Flow.Mark.Book κ},
    X.F.period = (3:ℝ)^w → (M:ℝ)+4 < d → 0 < k →
    P₀.inner < u → P₀.outer < u → X.F.ends = book.ends → Flow.Mark.Orbit.Invariant book ℝ →
    ∀ (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10), Placement.loss X.F θ.val ≤ σ →
    ∃ (G : Initial.Layout X.F u P₀.inner) (hg : Supply.Gap σ Q Δ d)
      (Y : ℝ → A × Tag.Bits → Mass X.F u),
      AnalyticAt ℝ Y Δ ∧ (∀ z, ∑ a, Y z a = Report.vacuum X.F u θ) ∧
      (∀ z, |z-Δ| ≤ σ → Represents G θ z (Y z) T₁) ∧
      ∃ δ > (0:ℝ), δ ≤ 1/10 ∧ u + (1/2+δ) < 1 ∧
      ∀ᶠ l in atTop, ∀ᶠ H in atTop, ∀ b₀ ≥ (1:ℝ),
        Sensed X M w l H δ ((X.atWidth θ hθ).replacement hg sp k)
          ρ (Orbit.project (bits ρ) (Y Δ)) hw hθ hg.positive hε P₀.outer b₀
          (fun m => Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
          (fun m => Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D) aux

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
