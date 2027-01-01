module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Reassemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Pins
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
/-! Read the whole cutoff on a housed diagram with an arbitrary terminal subtraction. -/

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
open Flow.Room (Proper Housed Pane)
open Flow.Mark (moment)
open Weak (Approach)
local notation "A₀" => Flow.Joint.Density.result a.drift M (π₁) (T₁) η x
local notation "M₀" => G.motor
local notation "q₀" => (χ) F.ratio.val
variable {δ : Jet ℂ n}

open Flow.Joint.Density.Actual (Aligned)

open Clip (Pins)
local notation "L₀" => Aligned F N (F₁) I₁ (e₀) m₀ δ
local notation "P" => Weak.peel
local notation "T" => Network.Flow.root
variable [Nonempty κ]

open Flow.Joint.Density (pointSet tipAt cap)
open Flow.Motor (capped)
open Flow.Mark (Space)
local notation "X₀" => row (π₁) (T₁) (Flow.Joint.Density.read o η x a.drift M G.motor.drift)
local notation "K₀" => (fun (d₀ : J) j y => Clip.test (Clip.charge F N j y) (F₁)
  (Chain.pulse K₁ y) (j • m₀ + δ + d₀))
local notation "Y₀" => (fun (C : ℕ → Vector → Matrix κ κ J) d₀ v j y =>
  Chain.root b.sheet.book (F₁) (K₀ d₀ j y) b.sheet.dual y (C j y) (F := F) v)

include hl hθ

theorem limit_body {v : Family} {g : Sphere} (hv : Housed F N v g) :
    Total (Clip.smooth F N (Clip.original v).unit Set.univ) (I₁ v)
      (A₀ G.motor.bulk (v,g) + A₀ G.motor.away (v,g)) := by
  have t := b.actual d hl
  rw [Clip.whole N h.fit hv.enclosure]
  refine Weak.union ?_ (b.tail_total d hl hθ hv.enclosure) (Clip.measurable_tail ..)
    (Clip.body_disjoint ..)
  exact Weak.unscale (Flow.Joint.Density.bulk a.drift M (π₁) (T₁) G.motor t.analytic t.base
    t.sound t.vacuum t.fit t.placement b.ample hv)

theorem whole_approach (ha : L₀) {v : Family} {g : Sphere} (hv : Housed F N v g)
    (C : ℕ → Vector → Matrix κ κ J) (d₀ : J) :
    Approach Set.univ (Y₀ C d₀ v)
      (A₀ G.motor.raw (v,g) - pointCount v • (d₀ * R₁ v)) := by
  have t := b.actual d hl
  have hu (i : pointSet v) := b.occurrence d hl hθ ha hv.proper (Clip.pin_index i)
  have hu' (i : pointSet v) :
      let q := (Clip.original v).unit i
      let u := P q.1 (F.pit N q) F.ratio.val
      Sums (fun j => total (u j) (I₁ v) - m₀ * R₁ v)
        (A₀ G.motor.touch (tipAt v i.val) + δ * R₁ v) := by
    rw [Clip.tip_index i]
    exact (hu i).2
  rw [Flow.Joint.Density.raw a.drift M (π₁) (T₁) G.motor t.analytic t.base t.ample,
    Flow.Joint.Density.touches a.drift M (π₁) (T₁) G.motor t.analytic t.base t.ample h.fit
      (v,g) hv.proper, add_right_comm, ← Clip.cardinality]
  exact Clip.reassemble (Clip.original v) b.sheet.book (F₁) (Chain.pulse K₁)
    b.sheet.dual d h.fit t.ends t.placement b.lower_print hv.proper MeasurableSet.univ
    (fun _ => Set.subset_univ _) (b.limit_body d hl hθ hv) (fun i => (hu i).1)
    hu' (fun _ _ _ => Clip.sum_real _ _) d₀ C

theorem answer_limit (ha : L₀) {v : Family} {g : Sphere} (hv : Housed F N v g)
    (C : ℕ → Vector → Matrix κ κ J) :
    Approach Set.univ (Y₀ C X₀ v) (A₀ G.motor.answer (v,g)) := by
  have t := b.actual d hl
  rw [Flow.Joint.Density.answer a.drift M (π₁) (T₁) G.motor t.analytic t.base t.ample,
    neg_smul,Nat.cast_smul_eq_nsmul,← sub_eq_add_neg,mul_comm (R₁ v)]
  have hs := b.whole_approach d hl hθ ha hv C X₀
  exact hs

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
