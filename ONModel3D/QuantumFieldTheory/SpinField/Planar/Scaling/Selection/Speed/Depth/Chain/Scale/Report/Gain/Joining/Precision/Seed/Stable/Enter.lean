module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Family

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldPrint

/-! Put the first stationary basis on the selected short chart while preserving both starts. -/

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

namespace Bare.Rooted.Stable

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} {k : ℕ}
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

open Chain.Scale.Cap.Physical (Coating)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.High.Reprice (Transport)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] [FiniteDimensional ℝ (low Q Δ 3)]
    {sp : Flow.Spectrum Q Δ}
    {E : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    (L : Chain.Scale.Cap.Physical.Layout hν S p₀ sp E q)
    {μ : Wide} {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Chain.Lookup (Witness)
open MvPowerSeries
open Flow.Slot (table)
open Letter.Packet.Field.Symmetry (Covariant)

variable {P₀ : Calibration.Stationary.Support ψ f g D}
    {hθ : θ.val ≤ 1/10} {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    (s : Stationary v) (W : Fields s.coordinates (Δ+2*σ))
local notation "μ₀" => Chain.Scale.Cap.Physical.Template.withPoint (L.first.template s.setup.orthonormalBasis)
local notation "Series" => MvPowerSeries (Fin s.rank) ℝ

def ReadsFirst (μ : Wide) : Prop :=
  ∃ (D₀ : Module.End Series (κ → Series)) (Y₀ : Flow.Family → Series),
    (∀ z, Mark.gram (μ₀).frame W.form (D₀ z) = z) ∧
    (μ₀).book.Printed W.form D₀ (μ₀).frame Y₀ ∧
    (∀ ν : Wide, ∀ i, constantCoeff (Print.scaled (μ₀).frame Y₀ ν.val i) =
      (μ₀).frame.slice (table (μ₀).result) ν.width i) ∧
    Recovery.Full.Registered s.coordinates (table (μ₀).result) Y₀ μ ∧
    ∃ D₁, AnalyticAt ℝ D₁ ((μ₀).frame.slice (table (μ₀).result) μ.width) ∧
      Joint.Arc.Reads s.coordinates.drift (table (μ₀).result) Y₀ μ D₁

def Entered (ρ : Group3 →* Equiv.Perm A) (μ θ : Wide) (hθ : θ.val ≤ 1/10)
    (T₀ : Reader (A × Tag.Bits)) (c₁ : ℝ) (P₀ : Calibration.Stationary.Support ψ f g D) : Prop :=
  ∃ b ∈ Set.Ioo (1/3:ℝ) (1/2),
    ∃ (z : Coating (c := L.c) (d := L.d) (μ₀) μ θ)
      (X : Supply κ Q Δ 3 z.exponent b θ)
      (_ : Transport z.template.result.valid z.template.result.bound z.template.gain X)
      (G : Initial.Layout X.F b P₀.inner) (hg : Supply.Gap σ Q Δ z.exponent)
      (Y : A × Tag.Bits → Mass X.F b)
      (D₀ : Module.End Series (κ → Series)) (Y₀ : Flow.Family → Series),
      FieldPrint z.template W D₀ Y₀ ∧
      Represents G θ Δ Y T₀ ∧
      ShortBranch X (Letter.Period.Magnetic.Recovery.Local.Start.initial X.h X.c c₁ Δ)
        ((X.atWidth θ hθ).replacement hg sp 1)
        ρ (Orbit.project (bits ρ) Y) θ P₀.outer v.K

theorem Picked.enter
    (hp : Picked L ρ hθ μ (rebase Q c (reader h ψ ξ)) c₁ σ P₀ m)
    (hv : Witness hν S p₀ c h ψ ξ τ g t D ρ v) :
    Entered L s W ρ μ θ hθ (rebase Q c (reader h ψ ξ)) c₁ P₀ := by
  obtain ⟨b,hb,_,_,z,X,J,G,hg,Y,hY,hb₀⟩ := hp
  let z' := L.recoat z s.setup.orthonormalBasis
  obtain ⟨D₀,Y₀,hf⟩ := field_print z'.template W
  rw [← hv.channel] at hb₀
  exact ⟨b,hb,z',X,L.transfer z J s.setup.orthonormalBasis,G,hg,Y,D₀,Y₀,hf,hY,hb₀⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
