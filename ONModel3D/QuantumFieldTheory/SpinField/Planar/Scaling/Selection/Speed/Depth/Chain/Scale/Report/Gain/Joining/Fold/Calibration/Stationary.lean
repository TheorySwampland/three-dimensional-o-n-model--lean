module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Respond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Use the physical restart experiment for the stationary tests of a single selected response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

open Recovery.Letter Recovery.Layer.Match
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open UniqueCFT.Report (Law)
open Lookup.Symmetry.Interval.Leg (Cell Evidence)
open Carrier.Balance (Book)
open History (Stage Matches)
open Passage (Parameters)
open Layer (displacement)
open Radial.Magnetic.Actual.Bridge (Calibration)
open Chain.Scale.Cap.Physical (Stationary Modes)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {hν : IsFreeBoundaryState NonGaussian.betaChi ν} {hS : IsRawField S}
    {v : Model Q Δ m (A × Tag.Bits)} {z : Stationary v} [FiniteDimensional ℝ (Modes v)]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)] {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated]

variable {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r₁ : Carrier.Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {J : Word (A × Tag.Bits) m → Law Y} {g₁ : Y → A × Tag.Bits}
    {B' : Book (Word (A × Tag.Bits) m) Y} {s : List (Stage (Word (A × Tag.Bits) m × Y))}
    {u : Carrier.Balance.Track (A × Tag.Bits) r₁ J g₁ B'} {o : Parameters}
    {F : (Modes v) → Reference.Source} {w w₀ I : ℕ → ℝ} {y : ℕ → Letters (A × Tag.Bits)}
    {H : Type} [NormedAddCommGroup H] {φ : (Modes v) → H} {d₂ : (Modes v) → ℝ}
    {σ η₀ κ : ℝ} {hκ : 0 < κ} {M : ℕ}
    {g₀ : ℕ → ∀ j, Word (A × Tag.Bits) j → ℝ}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y₀ : (Fin z.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    (C : Calibration hν ε η₀ M z l w y hκ r₁ g₀)

set_option maxHeartbeats 3400000
set_option maxRecDepth 6144
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

theorem reading (hI : C.Window I)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (he : Evidence hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D η₀ σ m)
    (hv : SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ)
    (hactive : Radial.Magnetic.Word.Restore.SiteData.SignedActive Q Δ (Packet.probe Q c ψ) e ξ τ)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (hu : Cell (bits ρ) (rebase Q c (reader h ψ ξ)))
    (hprobe : Pack.Probe (Q.map fun ω => c.val • ω) ψ) (hs : Network.Flow.Spectrum Q Δ)
    (Φ : Reference.Family v.K z.coordinates.detector φ (fun _ => (rebase Q c (reader h ψ ξ))) F
      (Radial.Magnetic.Trace.table z.setup.orthonormalBasis.toBasis c₀ Y₀))
    (hΦ : Φ.letter 0 = v.q) (hT : Radial.Magnetic.Trace.TableData z.coordinates.drift (MvPowerSeries.subst z.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c₀ Y₀)
    (hcol : Columns (𝓝[{x | φ x = 0}] (0:(Modes v))) Q Δ v (rebase Q c (reader h ψ ξ)) Φ.field d₂ Φ.letter F
      (Radial.Magnetic.Trace.table z.setup.orthonormalBasis.toBasis c₀ Y₀))
    {N : ℕ} (hn : 2 ≤ N) (hw₀ : ∀ i, 0 < w₀ i)
    (hcost : w = Radial.Measured.cost (displacement z.coordinates.detector (Report.layers y)) w₀ 1)
    (hexp : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0:(Modes v))), o.Realizes ν v.U.letter v.K u s (Φ.letter i))
    (ht : Matches s J B') (hca : Passage.Cover.Canonical (A × Tag.Bits) r₁ J s) :
    Nonempty (C.Reading I N Φ hT) := by
  obtain ⟨hP,_,_,_,hsmall,_⟩ := he
  obtain ⟨ζ,_,hζ,a,ha,hr,_⟩ := hactive
  refine C.respond hI Φ hΦ hT hn hw₀ hcost (μ := Carrier.Balance.Phase.schedule o.j) ?_
  intro x hx hx₀ hz
  exact stationary hp hQ hc hP hw hu hv ha hr hζ hprobe hsmall z.outer z.inner hs Φ hcol hexp
    (C.data _) C.axis le_rfl (show 0 < N by omega) ht hca hx hx₀ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart
end
