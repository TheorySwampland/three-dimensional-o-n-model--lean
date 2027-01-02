module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Markov

/-! Evaluate the original stationary product along the locus covered by the locally realized sources. -/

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

section

variable [BorelSpace (A × Tag.Bits)] {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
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
theorem column_local (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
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
    (hexp : ∀ᶠ i in l, o.LocalRealizes ν v.U.letter v.K u s (q₁ i))
    (hphys : ∀ᶠ i in l, Spherical.Physical Q M c₀ (H i) (P i) (k i) (d₁ i))
    (hamp : ∀ᶠ i in l, k i 2 ![0,0] ![0,Pi.single 0 1] = 1)
    (ht : 4 ≤ a₀) (hη : 0 < e₀) (hρ : 0 < r₀) (ha : a₀^2*r₀ < 1) (hD : 0 ≤ D₀)
    (hpaid : ∀ᶠ i in l, Product.Paid (q₁ i) a₀ e₀ r₀ D₀) :
    Recovered l g₀ v.K q₁ (entry v.system v.W 0 0)⁻¹ k d₁ b ε₀ F := by
  obtain ⟨htest,ζ,hζ,hζ',lo,hl,hi,hh,L,hL,a,_,W,hb,hR,hgap⟩ :=
    selected hp hQ hc hP hw hu hv hactive hprobe hs hcol
  have hreg := SiteData.calibrated_field htest hζ' (half_pos hζ) hL hl hh hper hτ he hg hε v.K
  have hG : ∀ᶠ i in l, Reference.Generates (H i) (P i) := hcol.real.mono fun _ hi => hi.magnetic
  exact family_local (one_le_two.trans hP.wide) hper v.interior hr hτ he hg hε (inv_pos.mpr hp₀)
    (Spherical.base v hν hS hp hQ) hG hphys hamp hca hexp hb hR hreg hζ' (half_pos hζ)
    (le_refl a) hw.action hgap ht hη hρ ha hD hpaid

end

variable [BorelSpace (A × Tag.Bits)] {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated]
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

variable {X : Type} [NormedAddCommGroup X] {φ : I → X} {Z : Detector (A × Tag.Bits) I}

set_option maxRecDepth 6144 in
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxSize 1024 in
theorem stationary_local (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hP : Lookup.Prepared hν hS p Q Δ c h hψ ρ ξ θ δ τ η γ t g D m)
    (hw : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v)
    (hu : Cell (bits ρ) (rebase Q c (reader h ψ ξ)))
    (hv : Packet.SignedValid Q Δ c ψ (bits ρ) (reader h ψ ξ)
      (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) τ)
    (hactive : SiteData.SignedActive Q Δ (Packet.probe Q c ψ) e ξ τ)
    (hprobe : Pack.Probe (Q.map fun ω => c.val • ω) ψ)
    (hs : Network.Flow.Spectrum Q Δ)
    (Φ : Reference.Family v.K Z φ (fun _ => rebase Q c (reader h ψ ξ)) H T)
    (hcol : Columns (𝓝[{x | φ x = 0}] (0:I)) Q Δ v (rebase Q c (reader h ψ ξ))
      Φ.field d₁ Φ.letter H T)
    (hp₀ : 0 < entry v.system v.W 0 0) (hper : F.period = (width m:ℝ))
    (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε₀) (hg : 0 < g₀) (hε : 16 ≤ (g₀:ℝ)*ε₀)
    (hr : r₁.kernel = Meet.Terminal.rule v.interior 0)
    (hca : Passage.Cover.Canonical (A × Tag.Bits) r₁ J s)
    (hexp : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0:I)), o.LocalRealizes ν v.U.letter v.K u s (Φ.letter i))
    (hphys : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0:I)), Spherical.Physical Q M c₀ (H i) (Φ.field i) (k i) (d₁ i))
    (hamp : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0:I)), k i 2 ![0,0] ![0,Pi.single 0 1] = 1)
    (ht : 4 ≤ a₀) (hη : 0 < e₀) (hρ : 0 < r₀) (ha : a₀^2*r₀ < 1) (hD : 0 ≤ D₀)
    (hpaid : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0:I)), Product.Paid (Φ.letter i) a₀ e₀ r₀ D₀)
    (P₀ : ℕ → ℝ) (N : ℕ → ℕ) :
    ∀ x : ℕ → I, Tendsto x l (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      ∃ C ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ L ≥ (0:ℝ), ∃ c₁ > (0:ℝ),
        ∀ᶠ i in l, ∀ t : F.Tone, F.size t ≤ P₀ i →
          ∀ j ∈ Finset.Icc (Meet.Weight.start C (F.size t)) (N i), ∀ w, Geometry.Ready ε₀ t j w →
            let T' := Survey.panel v.K (Survey.shell m g₀ (Survey.thickness 4 j))
              (Seed.mark v) (Contact.marks b t j w)
            let P' := Meet.Mixing.mean (Φ.letter (x i)) T'.sites
            T'.Positive P' ∧ T'.Priced P'
              (Contact.stationaryPoint (k (x i)) (d₁ (x i)) b t w) j B L c₁ (Real.exp (B*F.size t)) := by
  intro x hx hx₀
  have hx' : Tendsto x l (𝓝[{x | φ x = 0}] (0:I)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx,.of_forall fun i => (hx₀ i).2⟩
  obtain ⟨C,hC,B,hB,L,hL,c₁,hc₁,h⟩ :=
    column_local (k := k ∘ x) hp hQ hc hP hw hu hv hactive hprobe hs (hcol.along hx')
      hp₀ hper hτ he hg hε hr hca (hx'.eventually hexp) (hx'.eventually hphys)
      (hx'.eventually hamp) ht hη hρ ha hD (hx'.eventually hpaid)
  exact ⟨C,hC,B,hB,L,hL,c₁,hc₁,h.mono fun _ hi t _ j hj w hw =>
    hi t j (Finset.mem_Icc.mp hj).1 w hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
