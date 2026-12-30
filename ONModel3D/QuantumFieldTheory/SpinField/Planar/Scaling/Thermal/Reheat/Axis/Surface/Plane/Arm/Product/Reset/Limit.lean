module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict

/-! Both factors of a controlled reset preserve the thermal physical space.
They are represented there by exterior readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane
open Hole (Reading)
open scoped Topology
open Light (Index)
open Light.Plane (nested nested_le)
open Planar.Recovery.Plane.Arm (side)
open Planar.Recovery.Plane.Arm.Product.Reset (limit_vector)
open Limit (balance balance_bound balance_near)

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

include l in
omit [IsProbabilityMeasure ρ] in
theorem reads_range {b : ℕ → Reading} {f : Field 2 → ℝ} {D : Set ℂ} (hb : Collar.Reads ρ π G a U D b f) :
    Magnetic.op V b (P Ω) ∈ Set.range P := by
  obtain ⟨x,hx⟩ := limit_vector (μ := μ) hb
  exact ⟨J x,(l.represented_along b x hx hb.2.2.2).symm⟩

variable (hg : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)
    (hcorner : Guard.Corner) (hscr : Opening.Buffer.Screens)

set_option maxHeartbeats 900000 in
include hS hβ he l hi hcorner hscr in
theorem balance_range {X Q Q' : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hXQ : Disjoint (closure X) (closure Q)) (hXQ' : Disjoint (closure X) (closure Q'))
    (hZ : Bornology.IsBounded (X ∪ Q) ∨ Bornology.IsBounded (X ∪ Q)ᶜ)
    (hZ' : Bornology.IsBounded (X ∪ Q') ∨ Bornology.IsBounded (X ∪ Q')ᶜ)
    (hrX : Opening.Regular ρ β μ π G a X) (hrZ : Opening.Regular ρ β μ π G a (X ∪ Q))
    (hrZ' : Opening.Regular ρ β μ π G a (X ∪ Q')) :
    Law.op V (balance β a X Q Q') (balance_bound β a X Q Q') (P Ω) ∈ Set.range P := by
  refine (P).isometry.isClosedEmbedding.isClosed_range.closure_subset
    (Metric.mem_closure_iff.mpr fun δ hδ => ?_)
  obtain ⟨b, f, hb, hn'⟩ := balance_near r hS hβ hu ht he hi hcorner hscr v₀ hoX hbX hXQ hXQ' hZ hZ'
    hrX hrZ hrZ' (half_pos hδ)
  refine ⟨_, reads_range hu hW ht l hb, ?_⟩
  rw [dist_eq_norm, realize_origin]
  exact hn'.trans_lt (half_lt_self hδ)

set_option maxHeartbeats 900000 in
include hS hβ he l hg hi hcorner hscr in
/-- The two factors of the reset of X with ring Z, when Y is a second hole. -/
theorem factors {X Y Z : Set ℂ} (hoX : IsOpen X) (hbX : Bornology.IsBounded X)
    (hoY : IsOpen Y) (hneY : Y.Nonempty) (hbY : Bornology.IsBounded Y) (hbZ : Bornology.IsBounded Z)
    (hdZ : Disjoint X Z) (hXY : Disjoint (closure X) (closure Y)) (hZY : Disjoint Z Y)
    (hring : Disjoint (closure X) (closure (X ∪ Z)ᶜ))
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y)
    (hrXY : Opening.Regular ρ β μ π G a (X ∪ Y))
    (hrZ : Opening.Regular ρ β μ π G a Zᶜ) :
    (∃ b ∈ side ρ π G a U Y, Reduces P D₀ (Law.op V (clip β a X Z Y) (clip_bound β a X Z Y)) ∧
      ∀ x, Law.op V (clip β a X Z Y) (clip_bound β a X Z Y) (P x) = Magnetic.op V b (P x)) ∧
    ∃ b ∈ side ρ π G a U Y, Reduces P D₀ (Law.op V (shrink β a X Z Y) (shrink_bound β a X Z Y)) ∧
      ∀ x, Law.op V (shrink β a X Z Y) (shrink_bound β a X Z Y) (P x) = Magnetic.op V b (P x) := by
  have hd : Disjoint X Y := hXY.mono subset_closure subset_closure
  have hYQ : Y ⊆ (X ∪ Z)ᶜ := fun y hy h =>
    h.elim (fun h => Set.disjoint_left.mp hd h hy) fun h => Set.disjoint_left.mp hZY h hy
  have hset : X ∪ (X ∪ Z)ᶜ = Zᶜ := by
    ext y
    simp only [Set.mem_union, Set.mem_compl_iff, not_or]
    constructor
    · exact fun h => h.elim (fun h => Set.disjoint_left.mp hdZ h) And.right
    · exact fun h => (em (y ∈ X)).imp_right fun hx => ⟨hx, h⟩
  have hrW : Opening.Regular ρ β μ π G a (X ∪ (X ∪ Z)ᶜ) := hset ▸ hrZ
  have hbW : Bornology.IsBounded (X ∪ (X ∪ Z)ᶜ) ∨ Bornology.IsBounded (X ∪ (X ∪ Z)ᶜ)ᶜ :=
    .inr (by rwa [hset, compl_compl])
  have hbXY : Bornology.IsBounded (X ∪ Y) ∨ Bornology.IsBounded (X ∪ Y)ᶜ := .inl (hbX.union hbY)
  constructor
  · have h := balance_range r hS hβ hu hW ht he l hi hcorner hscr hoX hbX hring hXY hbW hbXY hrX hrW hrXY
    obtain ⟨b, hb, _, hr, hx⟩ := Diagonal.reduces_of_range (J := J) r hS hβ hu hW ht he l hg hi hoY hneY hbY hrY
      (balance β a X (X ∪ Z)ᶜ Y) (balance_bound β a X (X ∪ Z)ᶜ Y)
      (balance_outside β V a hd hYQ subset_rfl) h
    simp only [clip_balance β a hdZ Y]
    exact ⟨b, hb, hr, hx⟩
  · have h := balance_range r hS hβ hu hW ht he l hi hcorner hscr hoX hbX hXY hring hbXY hbW hrX hrXY hrW
    obtain ⟨b, hb, _, hr, hx⟩ := Diagonal.reduces_of_range (J := J) r hS hβ hu hW ht he l hg hi hoY hneY hbY hrY
      (balance β a X Y (X ∪ Z)ᶜ) (balance_bound β a X Y (X ∪ Z)ᶜ)
      (balance_outside β V a hd subset_rfl hYQ) h
    simp only [shrink_balance β a hdZ Y]
    exact ⟨b, hb, hr, hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
