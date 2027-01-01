module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Provides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The measured spectrum provides the ordinary template, high
panel and shared observed schedule for every requested precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector fixedEigen_finite)

variable {sp : Flow.Spectrum Q Δ} {P₀ : Calibration.Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {aux : ℕ → Prop}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p₀ : RealTest}

theorem Generates.provides (h : Generates Q Δ σ sp P₀ ρ T₁ hε aux)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hσ : 0 < σ) : Provides Q Δ σ sp P₀ ρ T₁ hε aux := by
  obtain ⟨u,hu,hi,ho⟩ := P₀.margin
  have := fixedEigen_finite sp.system sp.orthogonal 3
  let y := stdOrthonormalBasis ℝ (fixedEigen sp.system sp.orthogonal 3)
  refine ⟨u,hu,hi,ho,_,y,?_⟩
  intro M w hw₀ L hL p η₀ a b β
  have := sp.system.finite p
  have hp : 3 ≤ p := by unfold p; linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hη : η₀.val ≤ 1/10 := by change (0:ℝ) ≤ 1/10; norm_num
  obtain ⟨d,hd,P,hP,hP',n,l,e,q,c,hc⟩ := h.graded y hν hS hf hw hQ hσ hp hL hw₀
    hu.1.le hu.2 hi ho hη
  refine ⟨d,hd,P,hP,hP',n,l,e,q,c,?_⟩
  filter_upwards [hc] with j hj
  obtain ⟨v,t,X,⟨J⟩,hper,hl,hpr,he,hb,hx⟩ := hj
  exact ⟨v,t,X,J,hper,hl,hpr,he,hb,scheduled t J rfl hx⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
