module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Mark

/-! The actual spectral probes and the true canonical experiment recover every priced stationary panel on the common reader columns. -/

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
    [BorelSpace (A × Tag.Bits)] {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {P : I → FieldLaw 2} {d₁ : I → ℝ} {q₁ : I → Letters (A × Tag.Bits)}
    {H : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}

variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {M : Seminorm ℝ (SpinTest 2)} {k : I → Critical.Interaction.Kernel 2}
    {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r₁ : Carrier.Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {J : Word (A × Tag.Bits) m → Law Y} {g₁ : Y → A × Tag.Bits}
    {B' : Carrier.Balance.Book (Word (A × Tag.Bits) m) Y}
    {s : List (Stage (Word (A × Tag.Bits) m × Y))}
    {u : Carrier.Balance.Track (A × Tag.Bits) r₁ J g₁ B'} {o : Parameters}
    {g₀ : ℕ} {c₀ a₀ e₀ r₀ D₀ ε₀ : ℝ}

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 1024 in
theorem column (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hP : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (hu : Cell (bits ρ) (rebase Q c (reader h ψ ξ)))
    (hv : Packet.SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ)
    (hactive : SiteData.SignedActive Q Δ (Packet.probe Q c ψ) e ξ τ)
    (hprobe : Pack.Probe (Q.map fun ω => c.val • ω) ψ)
    (hs : Network.Flow.Spectrum Q Δ)
    (hcol : Columns l Q Δ v (rebase Q c (reader h ψ ξ)) P d₁ q₁ H T)
    (hp₀ : 0 < entry v.system v.W 0 0) (hper : F.period = (width m:ℝ))
    (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε₀) (hg : 0 < g₀) (hε : 16 ≤ (g₀:ℝ)*ε₀)
    (hr : r₁.kernel = Meet.Terminal.rule v.interior 0)
    (hca : Passage.Cover.Canonical (A × Tag.Bits) r₁ J s)
    (hexp : ∀ᶠ i in l, o.Realizes ν v.U.letter v.K u s (q₁ i))
    (hphys : ∀ᶠ i in l, Spherical.Physical Q M c₀ (H i) (P i) (k i) (d₁ i))
    (hamp : ∀ᶠ i in l, k i 2 ![0,0] ![0,Pi.single 0 1] = 1)
    (ht : 4 ≤ a₀) (hη : 0 < e₀) (hρ : 0 < r₀) (ha : a₀^2*r₀ < 1) (hD : 0 ≤ D₀)
    (hpaid : ∀ᶠ i in l, Product.Paid (q₁ i) a₀ e₀ r₀ D₀) :
    Recovered l g₀ v.K q₁ (entry v.system v.W 0 0)⁻¹ k d₁ b ε₀ F := by
  obtain ⟨htest,ζ,hζ,hζ',lo,hl,hi,hh,L,hL,a,_,W,hb,hR,hgap⟩ :=
    selected hp hQ hc hP hw hu hv hactive hprobe hs hcol
  have hreg := SiteData.calibrated_field htest hζ' (half_pos hζ) hL hl hh hper hτ he hg hε v.K
  have hG : ∀ᶠ i in l, Reference.Generates (H i) (P i) := hcol.real.mono fun _ hi => hi.magnetic
  exact family (one_le_two.trans hP.wide) hper v.interior hr hτ he hg hε (inv_pos.mpr hp₀)
    (Spherical.base v hν hS hp hQ) hG hphys hamp hca hexp hb hR hreg hζ' (half_pos hζ)
    (le_refl a) hw.action hgap ht hη hρ ha hD hpaid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
