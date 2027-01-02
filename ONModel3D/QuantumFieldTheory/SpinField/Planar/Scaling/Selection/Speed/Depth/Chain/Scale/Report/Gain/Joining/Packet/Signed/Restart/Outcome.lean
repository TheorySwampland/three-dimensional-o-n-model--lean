module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Tests

/-! Compare the signed stationary reader to the actual trajectory with one witness. -/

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
    {F : ℕ → Reference.Source} {T : ℕ → Reference.Table (A × Tag.Bits)}
    {k : ℕ → Kernel 2} {D' : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {l₀ : Filter ℕ} {w : ℕ → ℝ} {y : ℕ → Letters (A × Tag.Bits)}
    {Z : Detector (A × Tag.Bits) X} {d₀ : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem actual_outcome (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (joint hν S p Q c).NeBot)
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
    (hcol : Columns l Q Δ v (rebase Q c (reader h ψ ξ)) P d₁ q₁ F T)
    (hexp : ∀ᶠ i in l, o.Realizes ν v.U.letter v.K u s (q₁ i))
    {δ₀ k₀ : ℝ} {hk : 0 < k₀} {g₀ : ℕ → ∀ j, Word (A × Tag.Bits) j → ℝ}
    (hy : Passage.ComparisonData ν v.interior v.U.letter r₁ v.q l₀ y Z ε δ₀
      hk (Carrier.Balance.Phase.schedule o.j) w g₀) (hte : PositiveScale l₀ w)
    (hl : l ≤ l₀) {N : ℕ} (hn : 0 < N)
    (ht : Matches s J B')
    (hca : Passage.Cover.Canonical (A × Tag.Bits) r₁ J s)
    (hd : 0 < d₀) (hf : Lower v.q d₀)
    (hz : Report.Track l w v.K v.q (fun i _ => q₁ i) d₀)
    (hty : Report.Track l w v.K v.q (Report.layers y) d₀) :
    Passage.StationaryPair v.U.letter v.K hk (Carrier.Balance.Phase.schedule o.j)
      r₁ l w N Z q₁ y g₀ := by
  let U := rebase Q c (reader h ψ ξ)
  obtain ⟨hA,hpow,hsrc,hmir⟩ := hcol.tests hs hν hS hp hQ (Packet.probe Q c ψ)
  have htest := Signal.probe_normalized v.system.positive hprobe
  have hmesh : ∀ᶠ i in l, Noise.Probes (P i) (d₁ i) (Packet.probe Q c ψ) := by
    obtain ⟨k,G,_,_,_,hgood⟩ := hA.2.2
    exact hgood.mono fun i hi => Mesh.probes hi.2.1.products hi.2.1.moments htest _
  obtain ⟨ε',_,κ,hκ,V,hV,hB,hR⟩ := restored hp hQ hc hP hw hu hv ha hr
    hcol.center hA hζ hmesh (hcol.real.mono fun i h' => ⟨F i,T i,h'⟩)
  rw [← hw.channel] at hsmall
  obtain ⟨e',he,hb,hI⟩ := Joining.Packet.Restart.small_influence hsmall
  have hlim := (Joining.Packet.Restart.physical hp hQ hc hP hw).1
  have hreg : Meet.Restart.Regular U := Joining.Packet.Restart.regular_rebase Q c (Meet.Restart.Tagged.regular h ψ ξ)
  have hturn : Turns v.U.letter U := by rw [hw.action]; exact hu.covariant
  exact Coordinate.experiment_compares (v := v) hB (one_le_two.trans hP.wide) hexp hR
    hs hA hpow hcol.center hV hreg hlim hκ he hb hI ho hi hν hS hp hQ hy hte
    hl hn ht hca hcol.real (hu.inside.tight le_rfl) hturn hsrc hmir hd hf hz hty

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
