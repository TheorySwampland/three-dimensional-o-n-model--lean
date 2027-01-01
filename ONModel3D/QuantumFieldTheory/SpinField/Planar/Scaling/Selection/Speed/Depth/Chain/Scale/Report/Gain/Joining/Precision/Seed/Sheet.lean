module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Tagged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Fields
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence
import Mathlib.Tactic.Linarith

/-! One synchronized observation suffices to supply the stronger reading
sheet. The same observed seed fixes its harmonic coordinates. -/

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

theorem observed_sheet
    (ev : Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ (tri l))
    (hl : 0 < l) (hperiod : X₀.F.period = (3:ℝ)^w) (hd : 3 ≤ d)
    (sp : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d)
    (hs : Δ+4*σ < 3/2) (hθ : θ.val ≤ 1/10) (hloss : Placement.loss X₀.F θ.val ≤ σ)
    (hfull : Full (normalizedKernel Q) Δ) (he : X₀.F.ends = book.ends)
    (hi : Flow.Mark.Orbit.Invariant book ℝ) (hk : 0 < k)
    {q : ℝ} (G : Initial.Layout X₀.F u q) :
    Nonempty (Reading.Sheet θ ((X₀.atWidth θ hθ).replacement hg sp k) G sp.system
      (3^(w*X₀.F.long))) := by
  obtain ⟨_,_,_,_,_,v,s,hv,hp₀,W,_⟩ := ev
  have ht : Δ+2*σ ≤ 3 := by linarith only [hg.positive,hs]
  have ha : Initial.Admissible X₀.F θ Δ := by
    refine ⟨Δ,σ,hloss,?_,?_,?_⟩
    · linarith only [sp.positive,hg.positive]
    · linarith only [hs,hg.positive]
    · rw [sub_self,abs_zero]
      exact hg.positive.le
  obtain ⟨hb,ho⟩ := odd_ratio hperiod X₀.large
  exact (X₀.atWidth θ hθ).physical hd hg ht W sp G hb ho (ratio_three hperiod) ha
    hfull he hi hl (ternary_ratio hperiod l) hk

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
