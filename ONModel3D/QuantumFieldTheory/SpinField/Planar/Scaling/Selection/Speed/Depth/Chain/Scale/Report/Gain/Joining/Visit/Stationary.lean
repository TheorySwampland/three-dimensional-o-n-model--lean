module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Columns

/-! A single local estimate on the zero set suffices for each
stationary sequence tested by the directional expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

open Letter.Packet.Sensor (Approaches step)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Letter Recovery.Layer.Match
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {hν : IsFreeBoundaryState NonGaussian.betaChi ν} {hS : IsRawField S}
    {v : Model Q Δ m (A × Tag.Bits)}

open Recovery.Letter.Restart.Symmetry (bits)
open Spherical.Cell (SignedArc Residue)
open Lookup.Symmetry.Interval.Leg (Cell)

variable [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)] {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated]
    {P : ℕ → FieldLaw 2} {d₁ : ℕ → ℝ} {q₁ : ℕ → Letters (A × Tag.Bits)} {ζ a : ℝ}

open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Meet.Terminal (rule)
open Meet (PositiveScale)
open Carrier.Balance (Book)
open History (Stage Matches)
open Carrier.Spin.Run (Aligned)
open Reflect.Actual (Outcome)
open Passage (Parameters)

variable {Y X : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r₁ : Carrier.Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {J : Word (A × Tag.Bits) m → Law Y} {g₁ : Y → A × Tag.Bits}
    {B' : Book (Word (A × Tag.Bits) m) Y} {s : List (Stage (Word (A × Tag.Bits) m × Y))}
    {u : Carrier.Balance.Track (A × Tag.Bits) r₁ J g₁ B'} {o : Parameters}
    {F : X → Reference.Source} {T : X → Reference.Table (A × Tag.Bits)}
    {k : X → Kernel 2} {D' : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {l₀ : Filter ℕ} {w : ℕ → ℝ} {y : ℕ → Letters (A × Tag.Bits)}
    {Z : Detector (A × Tag.Bits) X} {d₀ : ℝ}
    {W : Type} [NormedAddCommGroup W] {f₀ : X → W} {d₂ : X → ℝ}

open Passage (Sampling)
open Radial.Magnetic.Actual (Linked)
open Report (layers)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem stationary (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
    (hP : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (hu : Cell (bits ρ) (rebase Q c (reader h ψ ξ)))
    (hv : SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ)
    (ha : τ < a) (hr : Spherical.Cell.SignedRecovery Q Δ (Packet.probe Q c ψ) e ξ ζ a)
    (hζ : Δ+ζ ≤ 1)
    (hprobe : Pack.Probe (Q.map fun ω => c.val • ω) ψ)
    (hsmall : Selection.Letter.Packet.Field.Small (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D))
    (ho : Low.Outer v) (hi : Low.Inner v) (hs : Network.Flow.Spectrum Q Δ)
    (Φ : Reference.Family v.K Z f₀ (fun _ => rebase Q c (reader h ψ ξ)) F T)
    (hcol : Columns (𝓝[{x | f₀ x = 0}] (0:X)) Q Δ v (rebase Q c (reader h ψ ξ)) Φ.field d₂ Φ.letter F T)
    (hexp : ∀ᶠ i in (𝓝[{x | f₀ x = 0}] (0:X)), o.Realizes ν v.U.letter v.K u s (Φ.letter i))
    {δ₀ k₀ : ℝ} {hk : 0 < k₀} {g₀ : ℕ → ∀ j, Word (A × Tag.Bits) j → ℝ}
    (hy : Passage.ComparisonData ν v.interior v.U.letter r₁ v.q l₀ y Z ε δ₀
      hk (Carrier.Balance.Phase.schedule o.j) w g₀) (haxis : Sampling v.K v.q l₀ w d₀ y)
    (hl : l ≤ l₀) {N : ℕ} (hn : 0 < N)
    (ht : Matches s J B')
    (hca : Passage.Cover.Canonical (A × Tag.Bits) r₁ J s)
    {x : ℕ → X} (hx : Tendsto x l (𝓝 0)) (hx₀ : ∀ᶠ i in l, f₀ (x i) = 0)
    (hz : Report.Track l w v.K v.q (fun i _ => Φ.letter (x i)) d₀) :
    Linked l w N v.K v.q d₀ Z (fun i _ => Φ.letter (x i)) (layers y) ∧
    Passage.StationaryPair v.U.letter v.K hk (Carrier.Balance.Phase.schedule o.j)
      r₁ l w N Z (Φ.letter ∘ x) y g₀ := by
  have hx' : Tendsto x l (𝓝[{x | f₀ x = 0}] (0:X)) := tendsto_nhdsWithin_iff.mpr ⟨hx,hx₀⟩
  exact (linked hp hQ hc hP hw hu hv ha hr hζ hprobe hsmall ho hi hs (hcol.along hx')
    (hx'.eventually hexp) hy haxis hl hn ht hca hz).2.2

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
