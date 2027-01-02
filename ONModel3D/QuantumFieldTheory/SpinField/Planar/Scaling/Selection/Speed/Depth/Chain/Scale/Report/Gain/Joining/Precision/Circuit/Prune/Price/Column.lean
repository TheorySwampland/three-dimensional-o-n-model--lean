module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Column
import Mathlib.Tactic.Linarith

/-! The actual signed columns require only the preliminary collar and annular tests for recovery of the joint square bound. -/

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
open Chain.Scale.Report.Gain
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Joining.Passage (Parameters)
open Joining.History (Stage)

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
    [BorelSpace (A × Tag.Bits)] {a₀ e₀ r₀ : ℝ}

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 1024 in
theorem selected_squares (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hP : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (hu : Cell (bits ρ) (rebase Q c (reader h ψ ξ)))
    (hv : Packet.SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ)
    (hactive : SiteData.SignedActive Q Δ (Packet.probe Q c ψ) e ξ τ)
    (hprobe : Pack.Probe (Q.map fun ω => c.val • ω) ψ)
    (hs : Network.Flow.Spectrum Q Δ)
    (ht : 4 ≤ a₀) (hη : 0 < e₀) (hρ : 0 < r₀) (ha : a₀^2*r₀ < 1) :
    ∃ σ > (0:ℝ), ∃ R ≥ (0:ℝ), ∃ E > (0:ℝ), ∃ B ≥ (0:ℝ),
      ∀ {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
        {P : I → FieldLaw 2} {d₁ : I → ℝ} {q₁ : I → Letters (A × Tag.Bits)}
        {H : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}
        {M : Seminorm ℝ (SpinTest 2)} {k : I → Critical.Interaction.Kernel 2}
        {N : ℕ} {v₀ c₀ D₀ : ℝ},
      Columns l Q Δ v (rebase Q c (reader h ψ ξ)) P d₁ q₁ H T →
      0 < v₀ → (∀ᶠ i in l, ∃ C > (0:ℝ), Passage.Collar (q₁ i) N v₀ C) →
      (∀ᶠ i in l, Spherical.Physical Q M c₀ (H i) (P i) (k i) (d₁ i)) →
      (∀ᶠ i in l, k i 2 ![0,0] ![0,Pi.single 0 1] = 1) →
      (∀ᶠ i in l, Product.Paid (q₁ i) a₀ e₀ r₀ D₀) →
      ∃ W : I → Reader (A × Tag.Bits), ∀ᶠ i in l,
        Product.Markov (P i) ∧ Product.Squares (P i) (W i) (d₁ i) a₀ D₀ B ∧
          ∃ ℓ > (0:ℝ), 2/ℓ ≤ E ∧
            SiteData.Close (P i) (W i) (d₁ i) (Packet.probe Q c ψ) ℓ σ R := by
  have htest := Packet.Signal.probe_normalized v.system.positive hprobe
  have hmarker : Spherical.Cell.Marker e (Packet.probe Q c ψ) ξ
      (rebase Q c (reader h ψ ξ)) := Packet.Signal.marker h
  obtain ⟨ζ,hζ,hζ',a,ha₀,hr,lo,hl,hi,hh,L,hL,hgap⟩ :=
    hactive.uniform_supports hs.positive (Sphere.magnetic_cell htest) ρ hmarker
  obtain ⟨R,h₀,E,hE,B,hB,hgood⟩ :=
    measured_squares A htest hL hl hh hζ' (half_pos hζ) ht hη hρ ha
  refine ⟨ζ/2,half_pos hζ,R,h₀,E,hE,B,hB,?_⟩
  intro I l _ _ P d₁ q₁ H T M k N v₀ c₀ D₀ hcol hv₀ hcollar hphys hamp hpaid
  obtain ⟨_,hA,hmesh⟩ := probe hp hQ hprobe hs hcol hν hS
  obtain ⟨a',ha',κ,_,W,_,hb,hR⟩ := Packet.Signed.Restart.restored hp hQ hc hP hw hu hv
    ha₀ hr hcol.center hA hζ' hmesh (hcol.real.mono fun i hi => ⟨H i,T i,hi⟩)
  have hG : ∀ᶠ i in l, Reference.Generates (H i) (P i) := hcol.real.mono fun _ hi => hi.magnetic
  have hd := amplitude (Spherical.base v hν hS hp hQ) hG hphys hb hamp
  refine ⟨W,?_⟩
  filter_upwards [hG,hb,hR,hcollar,hd,hgap hA,hpaid] with i hg hb hr hc hd hs hpaid
  exact hgood ha'.2 hw.action hg hb hr hv₀ hc hd hs hpaid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
