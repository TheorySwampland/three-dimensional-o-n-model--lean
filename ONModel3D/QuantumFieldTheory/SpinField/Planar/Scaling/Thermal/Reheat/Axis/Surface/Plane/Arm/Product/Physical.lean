module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Pairing.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates.Algebra
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Clause
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Action.Basic

/-! The two thermal holes have conditional coordinates given by field records.
Both controlled resets act through positive factors, and exchanges
between their control windows descend to these coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Light (Index)
open Light.Plane (nested nested_le)
open Light.Recover (pullback)
open Planar.Recovery.Plane.Arm.Collar (omitted)
open Planar.Recovery.Plane.Arm.Product.Physical (exchange)
open Reset (Ringed weighted reset clip_bound)
open Lower.Frame (Record Resetting union_pair)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ
local notation "Ω" => origin β v₀ τ
local notation "N" => localNet β v₀ τ
local notation "D₀" => Planar.Recovery.Plane.Arm.Diagonal.net P N J
variable (hg : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)
    (hp : SeparatedProducts t (realize β (nested_le U hW) (ht.mono_left hu)))
    (hcorner : Guard.Corner) (hscr : Opening.Buffer.Screens)
    {X Y Z Z' X' Y' : Set ℂ}

/-- The compression of a clipped reset. The clips reduce the physical space. -/
theorem weighted_pullback {A B Q : Set ℂ} (hQ : Disjoint A Q)
    (hr : Reduces P D₀ (Law.op V (Reset.clip β a A Q B) (clip_bound β a A Q B))) :
    pullback P (weighted β V a A Q B hQ) = pullback P (Law.op V (Reset.clip β a A Q B) (clip_bound β a A Q B)) *
      pullback P (Light.Ultra.operator V (reset β a A Q hQ)) *
        pullback P (Law.op V (Reset.clip β a A Q B) (clip_bound β a A Q B)) := by
  rw [weighted, hr.right, hr.left]

set_option maxHeartbeats 900000 in
include r hS hβ he l hg hi hp hcorner hscr in
theorem resetting (h : Holes ρ β μ π G a X Y Z Z' X' Y') :
    Nonempty (Resetting Ω N D₀ J X Y X' Y') := by
  obtain ⟨F⟩ := exists_realized r hS hβ hu hW ht he l hg hi hcorner hscr h
  obtain ⟨e, hι⟩ := exists_coordinates r hS hβ hu hW ht he l hg hi hp hcorner hscr h F
  have hopen (i : Fin 2) : IsOpen (omitted X Y i) := by
    fin_cases i
    · exact h.second.open_hole
    · exact h.first.open_hole
  have hne (i : Fin 2) : (omitted X Y i).Nonempty := by
    fin_cases i
    · exact h.nonempty_second
    · exact h.nonempty_first
  have hbd (i : Fin 2) : Bornology.IsBounded (omitted X Y i) := by
    fin_cases i
    · exact h.second.bounded_hole
    · exact h.first.bounded_hole
  have hreg (i : Fin 2) : Opening.Regular ρ β μ π G a (omitted X Y i) := by
    fin_cases i
    · exact h.regular_second
    · exact h.regular_first
  have hside (i : Fin 2) := side_physical r hS hβ hu hW ht he l hg hi F.I e hι i (hopen i) (hne i) (hbd i) (hreg i)
  have hmul : e.In D₀ := e.in_of_sides D₀ fun i s hs => (hside i s hs).1
  let record : Record ![X, Y] e := {
    c := F.I.codes.c
    x := F.I.codes.x
    measurable_c := by rw [union_pair]; exact F.I.codes.measurable_c
    measurable_x := fun i => by rw [others_pair]; exact F.I.codes.measurable_x i
    generates_c := by rw [union_pair]; exact F.I.codes.generates_c
    generates_x := fun i => by rw [others_pair]; exact F.I.codes.generates_x i
    base := rfl
    joint := fun i => F.I.codes.chart_slot _ _ i
    marks := fun i s hs => (hside i s hs).2.2 }
  obtain ⟨_, _, hR, _⟩ := (Reset.factors r hS hβ hu hW ht he l hg hi hcorner hscr
    h.first.open_hole h.first.bounded_hole
    h.second.open_hole h.nonempty_second h.second.bounded_hole h.first.bounded_ring h.first.hole_ring h.first.apart
    h.first.ring_apart h.first.collar h.regular_first h.regular_second h.regular_union h.regular_ring_first).1
  obtain ⟨_, _, hS', _⟩ := (Reset.factors r hS hβ hu hW ht he l hg hi hcorner hscr
    h.second.open_hole h.second.bounded_hole
    h.first.open_hole h.nonempty_first h.first.bounded_hole h.second.bounded_ring h.second.hole_ring h.second.apart
    h.second.ring_apart h.second.collar h.regular_second h.regular_first (Set.union_comm X Y ▸ h.regular_union)
    h.regular_ring_second).1
  let R := pullback P (Law.op V (Reset.clip β a X Z Y) (clip_bound β a X Z Y))
  let S' := pullback P (Law.op V (Reset.clip β a Y Z' X) (clip_bound β a Y Z' X))
  let A := pullback P (Light.Ultra.operator V (reset β a X Z h.first.hole_ring))
  let B := pullback P (Light.Ultra.operator V (reset β a Y Z' h.second.hole_ring))
  have hA : A ∈ N X' := (local_reset β hu hW ht he hp h.first.hole_ring h.second.hole_ring h.window_first
    h.window_second h.open_first h.open_second h.bounded_first h.bounded_second h.inside_first h.inside_second
    h.windows).mem
  have hB : B ∈ N Y' := (local_reset β hu hW ht he hp h.second.hole_ring h.first.hole_ring h.window_second
    h.window_first h.open_second h.open_first h.bounded_second h.bounded_first h.inside_second h.inside_first
    h.windows.symm).mem
  have hab {T T' : Hilbert β v₀ τ →L[ℂ] Hilbert β v₀ τ} (hT : T ∈ D₀) (hT' : T' ∈ D₀) : Commute T T' :=
    VonNeumannAlgebra.mem_commutant_iff.mp (Planar.Recovery.Plane.Arm.Diagonal.abelian hT') T hT
  have hac {X Y Z : Set ℂ} (k : Ringed X Y Z) : Disjoint (X ∪ Z) Y :=
    Set.disjoint_union_left.mpr ⟨k.disjoint, k.ring_apart⟩
  have hRB : Commute R B := by
    have hc := Reset.reset_outside β a Y Z' h.second.hole_ring V _ (clip_bound β a X Z Y)
      (Reset.clip_outside β a X Z Y V (hac h.first))
    change R * B = B * R
    rw [← hR.left, ← hR.right, hc.eq]
  have hSA : Commute S' A := by
    have hc := Reset.reset_outside β a X Z h.first.hole_ring V _ (clip_bound β a Y Z' X)
      (Reset.clip_outside β a Y Z' X V (hac h.second))
    change S' * A = A * S'
    rw [← hS'.left, ← hS'.right, hc.eq]
  let E := (F.factors.slots F.I.q).trans e.U
  have hfirst : E.conjStarAlgEquiv F.first = R * A * R := by
    rw [← weighted_pullback (J := J) hu hW ht h.first.hole_ring hR]
    refine ContinuousLinearMap.ext fun y => (pullback_vector ?_).symm
    have hy := F.first_embed (E.symm y)
    rw [← hι, ← hι] at hy
    change weighted β V a X Z Y h.first.hole_ring (P (E (E.symm y))) = P (E (F.first (E.symm y))) at hy
    rwa [LinearIsometryEquiv.apply_symm_apply] at hy
  have hsecond : E.conjStarAlgEquiv F.second = S' * B * S' := by
    rw [← weighted_pullback (J := J) hu hW ht h.second.hole_ring hS']
    refine ContinuousLinearMap.ext fun y => (pullback_vector ?_).symm
    have hy := F.second_embed (E.symm y)
    rw [← hι, ← hι] at hy
    change weighted β V a Y Z' X h.second.hole_ring (P (E (E.symm y))) = P (E (F.second (E.symm y))) at hy
    rwa [LinearIsometryEquiv.apply_symm_apply] at hy
  exact ⟨{
    q := F.I.q
    e := e
    multipliers := hmul
    record := record
    first := fun s hs => (hside 0 s hs).2.1
    second := fun s hs => (hside 1 s hs).2.1
    T := F.factors.table F.I.q
    base := rfl
    slot_first := rfl
    slot_second := rfl
    left := F.first
    right := F.second
    acts_left := fun f _ _ x hx => F.first_ae x f hx
    acts_right := fun f _ _ x hx => F.second_ae x f hx
    clause := fun m hm hb => by
      intro L E' hwin
      change L 0 * E.conjStarAlgEquiv F.first * L 1 * E.conjStarAlgEquiv F.second * L 2 =
        L 3 * E.conjStarAlgEquiv F.second * L 4 * E.conjStarAlgEquiv F.first * L 5
      rw [hfirst, hsecond]
      exact exchange (hab hR.mem hS'.mem) hRB hSA L (fun i => hab (hmul _ (hm i) (hb i)) hR.mem)
        (fun i => hab (hmul _ (hm i) (hb i)) hS'.mem) (hwin A hA B hB) }⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical
end
