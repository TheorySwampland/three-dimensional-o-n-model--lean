module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Shelter

/-! At the next order the physical sheet is printed by the initial
formal series. A facing pair has no edge term. -/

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

open UniqueCFT.Rigidity.Profile (Vector)
open Insertion.Tree
open Insertion.Tree.Route (Test Adjacent)
open Magnetic.Germ (specialize)
open Insertion.Weak (Approach)
open Flow.Room (Proper Housed)
open Flow.Joint.Density (seamAt)

variable {p w U hn φ ψ h G x W}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Family → MvPowerSeries (Fin r) ℝ}
    {t : Station p w U hn φ ψ h G x W}
    (ht : t.Printed D X)
    {K : ℕ → Vector → Route.Test n} {C : ℕ → Vector → Matrix κ κ (Jet ℂ n)} {H : Route.Test n}

local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ ξ₁
local notation "A₀" => Flow.Joint.Density.result a.drift M (π₁) (T₁) η x
local notation "U₁" => U.read (M+1) (Selection.Return.Local.Pair.jetRead a (M+1) ψ)
local notation "D₁" => Matrix.of (fun i j => -Jet.dot n (specialize ψ (Book.entry D i j)))
local notation "r₁" => (fun l y => Route.sample t.sheet.book t.sheet.form (K l y) t.sheet.dual (C l y) y F)
local notation "R₁" => (fun l y => Template.read t.sheet.form (K l y))

variable (hK : ∀ z, Approach Set.univ (fun l y => K l y z) (H z))
    (hC : ∀ i j, Approach Set.univ (fun l y => C l y i j) (-Jet.dot n (specialize ψ (Book.entry D i j))))
    (ha : Route.Adjacent (U.read (M+1) (Selection.Return.Local.Pair.jetRead a (M+1) ψ)) t.sheet.form H)

include ht hK hC ha in
theorem Station.Printed.certify {v : Family} (hv : Proper F v)
    {A₁ : Jet ℂ n} {E : ℕ → Jet ℂ n}
    (hr : Approach Set.univ (fun l y => (R₁ l y).root (r₁ l y v)) A₁)
    (he : ∀ m, IsMark v m →
      Approach Set.univ (fun l y => (R₁ l y).edge (r₁ l y v) (markSphere F.ratio v m)) (E m)) :
    Jet.dot n (specialize ψ (X v)) = A₁ + ∑ m ∈ Flow.Room.markSet v, E m := by
  let d := Print.change (specialize ψ).toRingHom D
  have hd : Route.Dual d t.sheet.dual (D₁) := by
    constructor
    · intro i j
      rw [ht.dual,Print.change_entry]
      unfold d
      rw [Print.change_entry]
      exact t.agrees _
    intro i j
    unfold d
    rw [Print.change_entry]
    rfl
  have hw : t.sheet.book.Printed (U₁) d F (specialize ψ ∘ X) :=
    (U.aligned (M+1) (Selection.Return.Local.Pair.jetRead a (M+1) ψ)).printed ht.words
  exact compare_limits h.fit hv hw ha hd hK hC hr he

private theorem plain_no_edge {v : Family} (hp : Plain v) {m : ℕ} (hm : IsMark v m) :
    False := by
  have h := hm.1
  rw [slot,dite_eq_left (Flow.Room.mark_index hm),hp] at h
  exact Nat.lt_irrefl _ h

variable [Nonempty κ]
    (hAnswer : ∀ v g, Housed F N v g →
      Approach Set.univ (fun l y => (Template.read t.sheet.form (K l y)).root
        (Route.sample t.sheet.book t.sheet.form (K l y) t.sheet.dual (C l y) y F v))
        (Flow.Joint.Density.result a.drift M ((realForm n).val.comp (Separated.evaluate hn φ))
          ((Separated.along hn φ).mapMatrix W *ᵥ velocity a ψ) η x G.motor.answer (v,g)))

include ht hK hC ha hAnswer in
theorem Station.Printed.facing_answer (q : Fin F.ends.count × Fin F.ends.count) :
    A₀ G.motor.answer (Motor.facing F N q) =
      Jet.dot n (specialize ψ (X (F.bridge q.1 q.2 0))) := by
  have hq := t.ample.ample.margins.facing h.fit t.sheet.placement q
  have hp : Proper F (F.bridge q.1 q.2 0) :=
    Flow.Room.facing_proper h.fit t.sheet.placement q.1 q.2
  have hpl : Plain (F.bridge q.1 q.2 0) :=
    (F.topWord_plain q.1 Network.Flow.Frame.unit.2).join (F.lowWord_plain q.2)
  have hv := ht.certify hK hC ha hp (E := fun _ => 0)
    (hAnswer _ _ hq) (fun _ hm => (plain_no_edge hpl hm).elim)
  rw [Finset.sum_const_zero,add_zero] at hv
  exact hv.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
