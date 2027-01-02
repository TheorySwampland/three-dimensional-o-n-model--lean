module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Trial

/-! Supply the conditional Markov identity, uniform collar, and restoration for the same family of actual laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

section

open Critical Reference MeasureTheory Filter
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Strict Shielded)
open Joining.Passage (Annular Parameters)
open Joining.Passage.Cover (Canonical)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Joining.Packet.Signed.Restart (Bundle)
open Joining.History (Stage)
open Carrier.Tier (Route)
open Carrier.Balance (Book Track)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A Y : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : ℕ} {K : Channel (width m) A} {r : Route A (Word A m)} {J : Word A m → Law Y}
    {b : Y → A} {G : Book (Word A m) Y} {s : List (Stage (Word A m × Y))}
    {t : Track A r J b G} {o : Parameters} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {U W : Reader A} {q : Letters A}
    {μ : FieldLaw 2} {Δ a u κ τ : ℝ}

theorem markov_local (hm : 1 ≤ m) (h : o.LocalRealizes ν β K t s q)
    (hb : Bundle μ Δ K q β U W a u κ τ)
    (hr : Restores μ (fun n => fine Δ n W)) (hM : Moments μ) : Product.Markov μ := by
  obtain ⟨_,_,hc⟩ := h.collar hm
  have hw := hb.fixed.actual
  intro x R hR
  have hd := Joining.Collar.divides hb.conformal (hw.inside.tight hw.narrow.le)
    hb.base.strict hw.draw (half_pos o.rate) hc hR
  exact Joining.Division.recenter hb.conformal (hd.conditional hr hM) x

open Joining.Passage (screened)
open Joining.Passage.Cover (price_pos)

variable {I : Type} {l : Filter I} {P : I → FieldLaw 2} {d : I → ℝ}
    {p : I → Letters A} {V : I → Reader A}

theorem barrier_local (hm : 1 ≤ m) (hK : Meet.Mixing.Interior K)
    (hr : r.kernel = Meet.Terminal.rule hK 0) (hca : Canonical A r J s)
    (h : ∀ᶠ i in l, o.LocalRealizes ν β K t s (p i))
    (hb : ∀ᶠ i in l, Bundle (P i) (d i) K (p i) β U (V i) a u κ τ) :
    ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∃ B > (0:ℝ),
      ∀ᶠ i in l, Shielded r (p i) c D ∧ Annular (p i) (o.d/2) B := by
  obtain ⟨z,hz,hf⟩ := K.positive
  obtain ⟨c,hc,D,hD,B,hB,hs⟩ :=
    screened hK hr o.rate (price_pos o.depth o.d o.E) hz
  refine ⟨c,hc,D,hD,B,hB,?_⟩
  filter_upwards [h,hb] with i hi hb'
  have hl := K.lower (p i) hz.le hf
  rw [hb'.base.fixed] at hl
  have hv := hs (p i) hb'.base.homogeneous hl hb'.base.fixed (hi.covered hm hca)
  exact ⟨hv.1,hv.2.2⟩

end

open Critical Reference MeasureTheory Filter Finset
open Chain.Scale.Report.Gain
open Joining
open Joining.Packet.Signed.Restart (Bundle)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Survey (shell thickness)
open Contact (marks stationaryPoint)
open Meet.Mixing (mean)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology
open Chain.Scale.Report.Gain.Trace (Shielded)
open Joining.Passage (Annular Parameters)
open Joining.Passage.Cover (Canonical)
open Joining.History (Stage)
open Carrier.Tier (Route)
open UniqueCFT.Report (Law)

variable {A κ I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m g : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {F : Frame κ} {b : Book κ} {l : Filter I}
    {P : I → FieldLaw 2} {δ : I → ℝ} {H : I → Reference.Source}
    {q : I → Letters (A × Tag.Bits)} {k : I → Critical.Interaction.Kernel 2}
    {A₀ : Seminorm ℝ (SpinTest 2)} {Q : FieldLaw 2} {D : ℝ}
    {U : Reader (A × Tag.Bits)} {W : I → Reader (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {α : Group3 →* Equiv.Perm A}
    {z u h τ ε : ℝ}
    {r₁ : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {d B C L c ρ e E v b₀ : ℝ}
variable {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {J : Word (A × Tag.Bits) m → Law Y} {b' : Y → A × Tag.Bits}
    {G' : Carrier.Balance.Book (Word (A × Tag.Bits) m) Y}
    {s : List (Stage (Word (A × Tag.Bits) m × Y))}
    {t' : Carrier.Balance.Track (A × Tag.Bits) r₁ J b' G'} {o : Parameters}

variable {ψ : RealTest} {p σ lo hi a t η r D₀ : ℝ}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem family_local (hm : 1 ≤ m) (hper : F.period = (width m:ℝ))
    (hK : Meet.Mixing.Interior K) (hr : r₁.kernel = Meet.Terminal.rule hK 0)
    (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε) (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) (hd : 0 < d)
    (hQ : Spherical.Base (normalizedLaw Q))
    (hG : ∀ᶠ i in l, Reference.Generates (H i) (P i))
    (hphys : ∀ᶠ i in l, Spherical.Physical Q A₀ D (H i) (P i) (k i) (δ i))
    (hamp : ∀ᶠ i in l, k i 2 ![0,0] ![0,Pi.single 0 1] = 1)
    (hca : Canonical (A × Tag.Bits) r₁ J s)
    (hexp : ∀ᶠ i in l, o.LocalRealizes ν β K t' s (q i))
    (hb : ∀ᶠ i in l, Bundle (P i) (δ i) K (q i) β U (W i) z u h τ)
    (hR : ∀ᶠ i in l, Restores (P i) (fun n => fine (δ i) n (W i)))
    (hreg : SiteData.PricedFamily ψ p σ L lo hi m g K b ε F)
    (hp : p ≤ 1) (hσ : 0 < σ) (ha : τ ≤ a) (hβ : β = bits α)
    (hs : ∀ᶠ i in l, 0 < δ i ∧ δ i + σ ≤ p ∧ SiteData.Supports (P i) (δ i) ψ U α a lo hi p L)
    (ht : 4 ≤ t) (hη : 0 < η) (h₀ : 0 < r) (h₁ : t^2 * r < 1) (hD₀ : 0 ≤ D₀)
    (hsp : ∀ᶠ i in l, Product.Paid (q i) t η r D₀) :
    Recovered l g K q d k δ b ε F := by
  have hM : ∀ᶠ i in l, Product.Markov (P i) := by
    filter_upwards [hexp,hb,hR,hG] with i hi hb hr hg
    exact markov_local hm hi hb hr (Passage.field_moments hg)
  have ht' := amplitude hQ hG hphys hb hamp
  obtain ⟨B,hB,C,hC,M,hM',c,hc,ρ,hρ,hcal⟩ :=
    regular hreg hp hσ ha hβ hG hb hR hM ht' hs ht hη h₀ h₁ hD₀ hsp
  obtain ⟨e,he',E,hE,b₀,hb₀,hb'⟩ := barrier_local hm hK hr hca hexp hb
  exact recovered hm hper hK hr hτ he hg hε hB hC hM' hc hρ hd (half_pos o.rate)
    hb₀.le he' hE.le hb' hG hb hR hM hcal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
