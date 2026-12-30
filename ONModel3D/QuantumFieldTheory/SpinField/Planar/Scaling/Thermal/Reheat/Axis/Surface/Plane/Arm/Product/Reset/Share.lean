module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical.Local

/-! The thermal shrink factor becomes a strictly positive multiplier
of the exterior code. -/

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
open Equator.Loop.Time.Light
open Equator.Plane (data)
open Light.Plane (nested nested_le)
open Collar (Reads)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Arm.Product (Code)
open Planar.Recovery.Plane.Arm.Product.Reset.Finite (factor_mem)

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
    (hcorner : Guard.Corner) (hscr : Opening.Buffer.Screens)

set_option maxHeartbeats 900000 in
include hS hβ he l hg hi hcorner hscr in
theorem share
    {X Y Z : Set ℂ} (g : Ringed X Y Z) (hoY : IsOpen Y) (hneY : Y.Nonempty) (hbY : Bornology.IsBounded Y)
    (hrX : Opening.Regular ρ β μ π G a X) (hrY : Opening.Regular ρ β μ π G a Y)
    (hrXY : Opening.Regular ρ β μ π G a (X ∪ Y))
    (hrZ : Opening.Regular ρ β μ π G a Zᶜ) {x : Field 2 → Code}
    (hx : Planar.Recovery.Plane.Arm.Record.Generates μ.toMeasure (Footprint.J μ (closure Y)ᶜ) x) :
    ∃ (s : ℕ → Reading) (σ : Field 2 → ℝ) (R : Code → ℝ), Reads ρ π G a U Y s σ ∧ Measurable R ∧
      (∀ c, 0 < R c ∧ R c ≤ 1) ∧ σ =ᵐ[μ.toMeasure] R ∘ x ∧
      Law.op (nested U W) (shrink β a X Z Y) (shrink_bound β a X Z Y) (Ultra.vector (nested U W) (Surface.state β)) =
        Magnetic.op (nested U W) s (Ultra.vector (nested U W) (Surface.state β)) := by
  classical
  have hv := nested_le U hW
  obtain ⟨_, b, hb, _, hbx⟩ := factors r hS hβ hu hW ht he l hg hi hcorner hscr
    g.open_hole g.bounded_hole hoY hneY hbY
    g.bounded_ring g.hole_ring g.apart g.ring_apart g.collar hrX hrY hrXY hrZ
  obtain ⟨σ₀, hσ₀⟩ := Collar.mem_reads hb
  have hstate := hbx (origin β hv (ht.mono_left hu))
  rw [realize_origin] at hstate
  obtain ⟨s, σ, hs, hσ, h⟩ := exists_nonneg r hv hσ₀ (shrink_bound β a X Z Y) (fun p w =>
    (factor_mem (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p)
      (Law.bits_le a Z p) (Law.bits a Y p) w).1) hstate
  have hpos : ∀ᵐ φ ∂μ.toMeasure, 0 < σ φ := by
    have hrW : Opening.Regular ρ β μ π G a (X ∪ (X ∪ Z)ᶜ) := g.far ▸ hrZ
    have h' := h
    simp only [shrink_balance β a g.hole_ring Y] at h'
    exact strict r hS hβ hu hW ht he l hi hcorner hscr g.open_hole g.bounded_hole g.disjoint g.collar
      (.inr (by rw [g.far, compl_compl]; exact g.bounded_ring)) hrX hrY hrW
      (balance_outside β _ a g.disjoint subset_rfl g.outside) hs hσ h'
  have hm : MemLp σ 2 μ.toMeasure :=
    MemLp.of_bound (hs.2.1.mono zeroRecord_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hs.2.2.1 φ))
  have hJ := Action.strong_record r hu hrY hm s hs.1 hs.2.2.2
  obtain ⟨F, hF, _, hFx⟩ := hx.bounded (Footprint.J_le μ _) hJ.stronglyMeasurable_mk.measurable zero_le_one
    (hJ.ae_eq_mk.mono fun φ hφ => by rw [← hφ]; exact hs.2.2.1 φ)
  let R (c : Code) : ℝ := if 0 < F c ∧ F c ≤ 1 then F c else 1
  have hset : MeasurableSet {c | 0 < F c ∧ F c ≤ 1} :=
    (measurableSet_lt measurable_const hF).inter (measurableSet_le hF measurable_const)
  refine ⟨s, σ, R, hs, Measurable.ite hset hF measurable_const, fun c => ?_, ?_, h⟩
  · by_cases hc : 0 < F c ∧ F c ≤ 1
    · simp only [R, hc, and_self, ite_true]
    · simp only [R, hc, ite_false, zero_lt_one, le_refl, and_self]
  · filter_upwards [hJ.ae_eq_mk, hFx, hpos] with φ h₁ h₂ h₃
    have hval : F (x φ) = σ φ := (h₁.trans h₂).symm
    change σ φ = if 0 < F (x φ) ∧ F (x φ) ≤ 1 then F (x φ) else 1
    rw [hval, ite_eq_left ⟨h₃, (le_abs_self _).trans (hs.2.2.1 φ)⟩]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
