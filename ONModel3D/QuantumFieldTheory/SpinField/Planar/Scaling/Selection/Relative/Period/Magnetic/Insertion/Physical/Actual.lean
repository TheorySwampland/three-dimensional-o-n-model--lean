module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Opens
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Shut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Printed
/-! The genuine insertion motor on a legal word coincides with the marked field at every paid sphere. -/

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

open Flow.Joint.Density (Actual lifted atPlace)

include hl in
theorem paid_read {c : Family × Sphere} (hc : Flow.Room.SoundAt F N F.bound c) :
    atPlace η x a.drift M (π₁) (T₁) G.density c = lifted I₁ c.1 c.2 := by
  rw [b.motor (H₁) (fun h₀ => b.clear d hl h₀) (b.closing d) (b.refining d) hc]
  rw [lifted,Chain.field_legal b.sheet.book (F₁) b.sheet.dual d h.fit (Chain.pulse K₁) hc.proper.legal]
  rfl

theorem empty {v : Family} (hv : v.1 = 0) (g : Sphere) : lifted I₁ v g = 0 := by
  have he : Flow.Mark.Interior v := by
    obtain ⟨m,W⟩ := v
    change m = 0 at hv
    subst m
    exact ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  have hx (i : Fin v.1) : Short.locations v i ≠ g.1 := by
    have hn : i.val < 0 := hv ▸ i.isLt
    exact (Nat.not_lt_zero _ hn).elim
  rw [lifted,Chain.field_plain b.sheet.book (F₁) b.sheet.dual d (Chain.pulse K₁) he.1]
  dsimp only
  rw [Chain.pulse_word K₁ (fun {_ _} h => Recovery.Local.Word.exchange p w U ψ (velocity a ψ) h)
      g.1 he hx,empty_density p w U b.moves hv,smul_zero]


include hl in
theorem actual : Actual G η x a.drift M (π₁) (T₁) b.sheet.book (F₁) b.sheet.dual χ I₁ := by
  refine ⟨b.sheet.analytic,b.base,h.fit,b.sheet.placement,b.ample.ample,b.paid,
    b.sheet.eq,U.character (M+1) Φ,b.lower_gauge,b.lower_similar,
    U.center (M+1) Φ,?_,b.lower_print,b.dual,fun hc => b.paid_read d hl hc,
    fun _ hv g _ => b.empty d hv g⟩
  rw [← b.lower_form]
  exact ⟨_,b.sheet.dilates⟩

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
