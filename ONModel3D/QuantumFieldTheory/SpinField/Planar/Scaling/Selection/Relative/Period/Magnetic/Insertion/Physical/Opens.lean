module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Shut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Printed
/-! The actual root column obeys the scalar opening and refinement rules at every legal intermediate word. -/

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

theorem closing : Closes η x a.drift M (π₁) (H₁) (F.clamp G.twin rfl) :=
  Chain.closes b.sheet.book (F₁) b.sheet.dual d h.fit (Chain.pulse K₁)
    b.sheet.eq b.lower_print b.clamp

theorem refining : Refines η x a.drift M (π₁) (H₁) N
    (F.climb G.steady N.finer G.fine G.fine') :=
  Chain.refines (s := G) b.sheet.book (F₁) b.sheet.dual d h.fit (Chain.pulse K₁)
    (U.character (M+1) Φ) (Chain.normalize_form U ψ)
    (Chain.normalize_pulse p w U ψ (velocity a ψ)) b.lower_gauge
    b.sheet.analytic b.base b.paid

include hl b in
theorem covariant : Insertion.Tree.Route.Affine.Covariant (Chain.pulse K₁) :=
  fun y g x => Chain.pulse_affine K₁
    (fun {_ _} h => Recovery.Local.Word.exchange p w U ψ (velocity a ψ) h) y
    (fun _ ho _ hy q => Recovery.Local.Word.affine p w U b.moves hl ho hy q.1 q.2) g x

include hl in
theorem clear {c : Family × Sphere} (h₀ : Terminal F F.bound c) :
    H₁ c.1 c.2 = pair (P₁ (focus c.2 c.1)) b.column :=
  Chain.terminal (Recovery.Full.chart hn φ h.fit.one h.upper η o b.sheet.analytic)
    b.column b.sheet.book (F₁) b.sheet.dual d h.fit b.sheet.eq b.lower_print
    h.upper b.sheet.placement K₁
    (fun {_ _} h => Recovery.Local.Word.exchange p w U ψ (velocity a ψ) h)
    b.lower_similar (b.covariant hl) b.recognizes h₀

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
