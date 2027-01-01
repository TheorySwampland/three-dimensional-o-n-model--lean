module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Clamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.All

/-! At a point of the paid region the physical insertion is identified
by the terminal, opening and refinement identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Short.Free (Fields)
open Selection.Return.Local (Level Projection)
open Selection.Return.Local.Response (Moves)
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

theorem clamp (q : Fin F.ends.count × Fin F.ends.count) :
    ((realForm n).val.comp (Separated.evaluate hn φ)) (read o η x a.drift M (F.clamp G.twin rfl) q) =
      Chain.clamp F (Book.entry b.sheet.dual) q := by
  rw [clamp_read G a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) b.sheet.analytic b.base]
  have he := congrArg (fun A : Matrix κ κ (Jet ℂ n) => Chain.clamp F A q) b.dual
  exact he

theorem vacant_read :
    row ((realForm n).val.comp (Separated.evaluate hn φ)) ((Separated.along hn φ).mapMatrix W *ᵥ ξ₁) (localRead G h b.sheet.placement b.spread x a.drift M Flow.vacant) = 0 := by
  have he : Flow.Mark.Exterior Flow.vacant :=
    ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hr : Book.Remote F Flow.vacant :=
    ⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  rw [← b.paired,b.recognizes Flow.vacant he hr]
  exact empty_density p w U b.moves rfl 0

open Flow.Joint.Density (atPlace Closes Refines)
open Flow.Room (Terminal SoundAt focus)

theorem motor (H : Family → Sphere → Jet ℂ n)
    (ht : ∀ {c : Family × Sphere}, Terminal F F.bound c →
      H c.1 c.2 = pair (P₁ (focus c.2 c.1)) b.column)
    (hc : Closes η x a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) H (F.clamp G.twin rfl))
    (hr : Refines η x a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) H N (F.climb G.steady N.finer G.fine G.fine'))
    {c : Family × Sphere} (ha : SoundAt F N F.bound c) :
    atPlace η x a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) ((Separated.along hn φ).mapMatrix W *ᵥ ξ₁) G.density c = H c.1 c.2 := by
  obtain ⟨l,hl,hw⟩ := b.period
  have hu := along_fixed w hn b.agrees b.moves
  exact Flow.Joint.Density.motor (W := W) (ξ := ξ₁) (B := 1 + a.measured M w.increment)
    b.data h b.sheet.placement b.sheet.analytic b.base a.drift M ((realForm n).val.comp (Separated.evaluate hn φ)) H b.spread_eq b.moved
    hl hw hu b.vacant_read (fun h' => (ht h').trans (b.paired _)) hc hr ha

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
