module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.ExtensionSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Subtraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Shut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Printed
/-! Every contact with a marked exterior satisfies the same two recurrences as the ordinary templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves lower)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Magnetic.Recovery (Values pair exteriorRead)
open Flow.Mark (Book)
open Flow.Joint.Density (row localRead Gauged read Moved)
open Flow.Joint.Change (power array)
open scoped Matrix Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Neutral s)
    {α : ℝ} (U : Fields a α) {n M : ℕ} (hn : n ≤ M)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Family → ℝ}
    {η : Wide} (h : Slot.Room F (1/3) η (F.ratio.val^3))
    (G : F.Solvable τ N r o V) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M))

local notation "J" => Jet ℂ n
local notation "ξ₁" => velocity a ψ
local notation "P₁" => exteriorRead hn φ h.fit.one h.upper η o x

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024


variable {p w U hn φ ψ h G x W}

namespace Station

variable (b : Station p w U hn φ ψ h G x W)


local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (lower a (M+1) ψ)
local notation "φ₁" => Selection.Return.Local.Pair.jetRead a M φ
local notation "χ" => (Φ) ∘ U.charge (M+1)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => b.sheet.dual
local notation "R₁" => Flow.Joint.Density.word a.drift M (π₁) o η x
open Flow.Mark (Space)
open Letter.Period.Magnetic.Germ (specialize)

open Flow.Joint.Density (Closes Refines)
open Flow.Room (Terminal focus)
open Letter.Period.Magnetic.Axis.Mixed (Laws)
variable (d : Matrix κ κ (Jet ℂ n))
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a (M+1) ψ))
local notation "H₁" => Chain.scaled b.sheet.book F₁ b.sheet.dual d (Chain.pulse K₁) F
local notation "I₁" => Chain.field b.sheet.book F₁ b.sheet.dual d (Chain.pulse K₁) F
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁

open Flow.Joint.Density (ContactData RemoteData)
open Flow.Joint.Density.Annulus (Total total remote far outer socket)
open UniqueCFT.Rigidity.Profile (Vector)
open Module
open QFTInfra.Foundation (radius)
open Letter.Period.Magnetic.Short (locations)
open Flow.Mark (Interior)
open Flow.Room (ClearAt Enclosure)
local notation "C₀" => Flow.Joint.Density.Annulus.close
local notation "T₀" => Flow.Joint.Density.Annulus.plain
local notation "B₀" => (χ) F.ratio.val
local notation "e₀" => (χ) (Subtype.val (F.finer N.soft))
variable {θ : Vector → Jet ℂ n}
    (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ (velocity a ψ) θ)
local notation "m₀" => total (band 0 F.ratio.val⁻¹ 1) θ

open Flow.Joint.Density (Sums halo)
open Flow.Room (Proper)
open Flow.Mark (moment)
open Weak (Approach)
local notation "M₁" => Flow.Joint.Density.result a.drift M (π₁) (T₁) η x
local notation "M₀" => G.motor
local notation "q₀" => (χ) F.ratio.val
variable {δ : Jet ℂ n}

include hl

variable [Nonempty κ]

theorem measured_husk {O : Family} {q : Sphere} (hc : ClearAt F O q) (c : Fin 2) (j : ℕ) :
    Total (C₀ F N (O,q,c) j) (I₁ (F.husk N ((O,q,c),j)))
      (total (C₀ F N (O,q,c) j) (I₁ (F.husk N ((O,q,c),j)))) := by
  have t := b.actual d hl
  have hv := halo a.drift M (π₁) (T₁) G.density rfl t.analytic t.base t.sound t.vacuum
    t.ample t.fit t.placement G.motor.zeroth G.motor.zeroth_weight hc c
  have hs := t.gauged.zeroth (s := G) t.analytic t.base t.paid
  rw [funext hs] at hv
  exact hv.total (fun l => (t.character.unit F.ratio.property).pow l) j

include hθ

omit [Nonempty κ] in
theorem simple_inner {O : Family} {q : Sphere} (hc : ClearAt F O q) (hp : Plain O)
    (c : Fin 2) :
    Weak.Regular (C₀ F N (O,q,c)) (I₁ (T₀ (O,q,c))) (m₀ * moment (F₁) (T₀ (O,q,c))) := by
  refine ⟨b.tip_total d hc hp c,fun μ => ?_⟩
  have h₀ := Chain.inner_sum b.sheet.book (F₁) b.sheet.dual d h.fit (Chain.pulse K₁)
    K₁ (ordinary (p := p) (w := w) (U := U) (ψ := ψ)) (density_total p w U ψ ξ₁)
    N hc hp c 1 (m₀) μ (fun {_} hi {_} hr i hh =>
      whole_near p w U b.moves hθ hl hi (Flow.Room.of_fit h.fit).large hr i hh)
  simpa only [Flow.Joint.Density.Annulus.near,one_mul] using h₀

theorem inner {O : Family} {q : Sphere} {c : Fin 2} (hc : ClearAt F O q)
    (hp : Proper F (T₀ (O,q,c))) :
    Flow.Joint.Density.Annulus.Local F N (moment (F₁)) (R₁) I₁ (q₀) (e₀) m₀
      (Matrix.of (Book.entry b.sheet.dual)) (Flow.Joint.Density.Wall.pointColumn F (F₁) e₀)
      (O,q,c) (R₁ (T₀ (O,q,c))) ∧
    Weak.Regular (C₀ F N (O,q,c)) (I₁ (T₀ (O,q,c))) (m₀ * R₁ (T₀ (O,q,c))) := by
  have t := b.actual d hl
  obtain ⟨r⟩ := Chain.reduce_at (A₀ := Chain.clamp F (Book.entry b.sheet.dual))
    (Z₀ := R₁) h.fit b.sheet.placement hc
  have hv v hv h := b.simple_inner d hl hθ (O := v) (q := q) hv h c
  refine ⟨Chain.legal_contact b.sheet.book (F₁) b.sheet.dual d h.fit (Chain.pulse K₁)
      t.printed t.ends t.placement t.character (Chain.normalize_pulse p w U ψ ξ₁)
      t.ample r hc (Chain.normalize_form U ψ) t.similar t.centered c hp (m₀) hv
      (fun _ h _ => b.measured_husk d hl h c) (fun _ h h' => (b.contact_data d hl hθ _ _ h h' c).1),
    Chain.marked_regular b.sheet.book (F₁) b.sheet.dual d h.fit (Chain.pulse K₁)
      t.printed t.ends t.placement t.character (Chain.normalize_pulse p w U ψ ξ₁)
      t.ample r hc (Chain.normalize_form U ψ) t.similar t.centered c hp (m₀) hv⟩

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
