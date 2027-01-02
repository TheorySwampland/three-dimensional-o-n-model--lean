module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Probe

/-! Choose the restart radius and the positive gap at once. The moving magnetic tests are evaluated on the exact readers which recover the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical MeasureTheory Reference Filter Stress
open Chain.Scale.Report.Gain.Joining
open Chain
open Letter.Packet.Field (Model rebase)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Meet.Restart.Tagged (reader)
open UniqueCFT.Report (Law)
open Packet.Signed.Restart (Bundle Columns)
open Lookup.Symmetry.Interval.Leg (Cell)
open Spherical.Cell (SignedArc)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {hν : IsFreeBoundaryState NonGaussian.betaChi ν} {hS : IsRawField S}
    {v : Model Q Δ m (A × Tag.Bits)}
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)] {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {P : I → FieldLaw 2} {d₁ : I → ℝ} {q₁ : I → Letters (A × Tag.Bits)}
    {H : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem selected (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hP : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (hu : Cell (bits ρ) (rebase Q c (reader h ψ ξ)))
    (hv : Packet.SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ)
    (hactive : SiteData.SignedActive Q Δ (Packet.probe Q c ψ) e ξ τ)
    (hprobe : Pack.Probe (Q.map fun ω => c.val • ω) ψ)
    (hs : Network.Flow.Spectrum Q Δ)
    (hcol : Columns l Q Δ v (rebase Q c (reader h ψ ξ)) P d₁ q₁ H T) :
    let U := rebase Q c (reader h ψ ξ)
    let φ := Packet.probe Q c ψ
    Pack.Probe (normalizedLaw Q) φ ∧
    ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧ ∃ lo > (0:ℝ), ∃ hi > (0:ℝ), ∃ L > (0:ℝ),
      ∃ a κ : ℝ, ∃ W : I → Reader (A × Tag.Bits),
        (∀ᶠ i in l, Bundle (P i) (d₁ i) v.K (q₁ i) v.U.letter U (W i) v.a v.u κ a) ∧
        (∀ᶠ i in l, Division.Restores (P i) (fun n => Noise.fine (d₁ i) n (W i))) ∧
        ∀ᶠ i in l, 0 < d₁ i ∧ d₁ i + ζ/2 ≤ Δ+ζ ∧
          SiteData.Supports (P i) (d₁ i) φ U ρ a lo hi (Δ+ζ) L := by
  intro U φ
  obtain ⟨htest,hA,hmesh⟩ := probe hp hQ hprobe hs hcol hν hS
  have hmarker : Spherical.Cell.Marker e φ ξ U := Packet.Signal.marker h
  obtain ⟨ζ,hζ,hζ',a,ha,hr,lo,hl,hi,hh,L,hL,hgap⟩ :=
    hactive.supports hs.positive (Sphere.magnetic_cell htest) ρ hmarker hA
  obtain ⟨a',ha',κ,_,W,_,hb,hR⟩ := Packet.Signed.Restart.restored hp hQ hc hP hw hu hv
    ha hr hcol.center hA hζ' hmesh (hcol.real.mono fun i hi => ⟨H i,T i,hi⟩)
  exact ⟨htest,ζ,hζ,hζ',lo,hl,hi,hh,L,hL,a',κ,W,hb,hR,
    hgap.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.weaken ha'.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
