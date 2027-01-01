module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Sheet
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Keep the short stationary field giving the replacement identity at the exact final width. Its entire model and basis are recovered from the physical evidence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Selection.Network Selection.Network.Flow Acceleration
open Selection.Network.Eliminate (low)
open Calibration.High (Supply)
open Selection.Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Initial
open Selection.Speed.Depth.Chain.Lookup.Symmetry
open Critical MeasureTheory NonGaussian Stress
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Period.Magnetic.Short.Free (Fields)
open scoped Classical Topology

namespace Price

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : Supply κ Q Δ p d u η) {m l k : ℕ}
    {σ ε : ℝ} {book : Flow.Mark.Book κ}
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

def Tested (Q : FieldLaw 2) (Δ σ : ℝ) (m : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : MeasurableSpace B) (_ : MeasurableSingletonClass B)
    (_ : Nonempty B) (v : Model Q Δ m B) (s : Selection.Speed.Depth.Chain.Scale.Cap.Physical.Stationary v),
    Nonempty (Fields s.coordinates (Δ+2*σ))

theorem tested
    (ev : Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ m) :
    Tested Q Δ σ m := by
  obtain ⟨_,_,_,_,_,v,s,_,_,W,_⟩ := ev
  exact ⟨A × Tag.Bits,inferInstance,inferInstance,inferInstance,inferInstance,v,s,⟨W⟩⟩

theorem compatible
    (ev : Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ m) :
    Selection.Letter.Packet.Field.Symmetry.Compatible (bits ρ)
      (Selection.Speed.Depth.Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) := by
  obtain ⟨_,_,_,_,_,v,_,hv,_⟩ := ev
  rw [← hv.action,← hv.channel]
  intro k w i c
  rw [← v.sites k]
  exact v.U.rule k w i c

theorem substitute (hd : 3 ≤ d) (sp : Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d)
    (hs : Δ+2*σ ≤ 3) (he : X.F.ends = book.ends) (hi : Flow.Mark.Orbit.Invariant book ℝ)
    (hk : 0 < k) (hl : 0 < l) (hn : X.F.ratio.val^l = (width m:ℝ)) (hv : Tested Q Δ σ m) :
    Place.Substitute X.h X.o (X.replacement hg sp k) := by
  obtain ⟨B,_,_,_,_,v,z,⟨W⟩⟩ := hv
  have hr := W.replaces (X.lower hs) X.c (X.window sp hd hg hs) X.valid X.m.control.dual'
    (X.ordinary_sheet hd) he hi hl (hn.trans (pow_one _).symm) hk
  exact X.substitute hd hg hs sp k hr

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
