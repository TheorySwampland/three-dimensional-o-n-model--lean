module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed.Codes
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code

/-! The shrink factor of a reset is represented by a strictly positive
function of the code outside the other hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le)
open Hole (Reading)
open Collar (Reads)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

/-- The geometry of a hole X with the control ring Z next to a second hole Y. -/
structure Ringed (X Y Z : Set ℂ) : Prop where
  open_hole : IsOpen X
  bounded_hole : Bornology.IsBounded X
  bounded_ring : Bornology.IsBounded Z
  hole_ring : Disjoint X Z
  apart : Disjoint (closure X) (closure Y)
  ring_apart : Disjoint Z Y
  collar : Disjoint (closure X) (closure (X ∪ Z)ᶜ)

theorem Ringed.disjoint {X Y Z : Set ℂ} (g : Ringed X Y Z) : Disjoint X Y :=
  g.apart.mono subset_closure subset_closure

theorem Ringed.outside {X Y Z : Set ℂ} (g : Ringed X Y Z) : Y ⊆ (X ∪ Z)ᶜ := fun _ hy h =>
  h.elim (fun h => Set.disjoint_left.mp g.disjoint h hy) fun h => Set.disjoint_left.mp g.ring_apart h hy

theorem Ringed.far {X Y Z : Set ℂ} (g : Ringed X Y Z) : X ∪ (X ∪ Z)ᶜ = Zᶜ := by
  ext y
  simp only [Set.mem_union, Set.mem_compl_iff, not_or]
  constructor
  · exact fun h => h.elim (fun h => Set.disjoint_left.mp g.hole_ring h) And.right
  · exact fun h => (em (y ∈ X)).imp_right fun hx => ⟨hx, h⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include r hν hS ha hl hn hu in
theorem share {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y Z : Set ℂ} (g : Ringed X Y Z) (hoY : IsOpen Y) (hneY : Y.Nonempty) (hbY : Bornology.IsBounded Y)
    (hrX : Regular ρ ν μ π G a X) (hrY : Regular ρ ν μ π G a Y) (hrXY : Regular ρ ν μ π G a (X ∪ Y))
    (hrZ : Regular ρ ν μ π G a Zᶜ) {x : Field 2 → Code}
    (hx : Record.Generates μ.toMeasure (Footprint.J μ (closure Y)ᶜ) x) :
    ∃ (s : ℕ → Reading) (σ : Field 2 → ℝ) (R : Code → ℝ), Reads ρ π G a U Y s σ ∧ Measurable R ∧
      (∀ c, 0 < R c ∧ R c ≤ 1) ∧ σ =ᵐ[μ.toMeasure] R ∘ x ∧
      Law.op (nested U W) (shrink a X Z Y) (shrink_bound a X Z Y) (Ultra.vector (nested U W) Wave.state) =
        Magnetic.op (nested U W) s (Ultra.vector (nested U W) Wave.state) := by
  classical
  have hv := nested_le U hW
  obtain ⟨_, b, hb, _, hbx⟩ := factors r hν hS ha hl hn hu hW ht he g.open_hole g.bounded_hole hoY hneY hbY
    g.bounded_ring g.hole_ring g.apart g.ring_apart g.collar hrX hrY hrXY hrZ
  obtain ⟨σ₀, hσ₀⟩ := Collar.mem_reads hb
  have hstate := hbx (Light.Plane.origin hν hv (ht.mono_left hu))
  rw [Light.Plane.realize_origin] at hstate
  obtain ⟨s, σ, hs, hσ, h⟩ := exists_nonneg r hv hσ₀ (shrink_bound a X Z Y) (fun p w =>
    (Finite.factor_mem (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits a Y p) w).1) hstate
  have hpos : ∀ᵐ φ ∂μ.toMeasure, 0 < σ φ := by
    have hrW : Regular ρ ν μ π G a (X ∪ (X ∪ Z)ᶜ) := g.far ▸ hrZ
    have h' := h
    simp only [shrink_balance a g.hole_ring Y] at h'
    exact strict r hν hS ha hl hn hu hW ht he g.open_hole g.bounded_hole g.disjoint g.collar
      (.inr (by rw [g.far, compl_compl]; exact g.bounded_ring)) hrX hrY hrW
      (balance_outside _ a g.disjoint subset_rfl g.outside) hs hσ h'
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
