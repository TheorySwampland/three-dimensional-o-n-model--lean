module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Sector.Physical

/-! Commuting with the local magnetic readings determines a
diagonal operator on the embedded plane from its vacuum vector.
The finite covering result completes the sector axioms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Planar.Recovery.Plane (space vacuum)
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Embedding (realVector)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong
open StatisticalMechanics.PhaseDiagram
open Planar.Recovery.Plane

open Set
open Equator.Contact.Outer (sites)
open Light.Recover (pullback)
open Light.Plane (nested nested_le)
open Magnetic (op op_self)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Diagonal (net generators mem_net)


open StatisticalMechanics
open Arm (Link)

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ
local notation "N" => localNet β v₀ τ
local notation "H" => Hilbert β v₀ τ
local notation "Ω" => origin β v₀ τ

variable {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)
    (hg₀ : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)

local notation "D₀" => net P N J

open Planar.Recovery.Plane.Sheet (multiplier multiplier_apply)
open Lower.Frame (Sector Marks Restricts)

private theorem zero_event {E : Set (Field 2)} {y : space μ}
    (hy : ⇑y.val =ᵐ[μ.toMeasure] E.indicator (fun _ => (1:ℂ))) :
    ∃ E₀, MeasurableSet[zeroRecord] E₀ ∧ E =ᵐ[μ.toMeasure] E₀ := by
  obtain ⟨g,hg,hyg⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp y.property
  refine ⟨g ⁻¹' {1},hg.measurable (measurableSet_singleton 1),?_⟩
  filter_upwards [hy,hyg] with φ h₁ h₂
  change φ ∈ E ↔ g φ = 1
  rw [← h₂,h₁]
  by_cases h : φ ∈ E <;> simp [h]

include r hS hβ he l hg₀ hi

private theorem restrict_physical {E : Set (Field 2)} {X : H →L[ℂ] H} (hX : X ∈ D₀)
    (hE : Marks J E (X Ω)) : Restricts J E X := by
  obtain ⟨y₀,hy₀,hv⟩ := hE
  obtain ⟨E₀,hE₀,hEE⟩ := zero_event hy₀
  let f : Field 2 → ℝ := E₀.indicator fun _ => 1
  have hf : Measurable[zeroRecord] f := measurable_const.indicator hE₀
  have hb (φ : Field 2) : |f φ| ≤ 1 := by
    by_cases h : φ ∈ E₀ <;> simp [f,h]
  let Q := Planar.Recovery.Plane.Sheet.multiplier μ f hf hb
  have hj := l.j_vacuum
  have hclosed : IsClosed {x : space μ | X (J x) = J (Q x)} :=
    isClosed_eq (X.continuous.comp (J).continuous) ((J).continuous.comp Q.continuous)
  have hall (x : space μ) : X (J x) = J (Q x) := by
    refine Planar.Recovery.Plane.Arm.Action.ext_unit (X.comp (J).toContinuousLinearMap)
      ((J).toContinuousLinearMap.comp Q) ?_ x
    intro u hu' hub
    obtain ⟨F,hF,bF,heF⟩ := Planar.Recovery.Plane.Sheet.exists_bounded_representative μ u hu' hub
    change Planar.Recovery.Plane.Embedding.realVector u hu' ∈ {x : space μ | X (J x) = J (Q x)}
    rw [← Planar.Recovery.Plane.Sheet.multiplier_vacuum μ F hF bF u hu' heF]
    refine hclosed.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
    obtain ⟨C,g,b,hC,_,hg,bg,hd,hfit,hsq⟩ :=
      Arm.Exhaust.approximate r hS hβ hu hi he hF bF hε
    obtain ⟨hmem,hact⟩ := Arm.Diagonal.lift r hS hβ hu hW ht l hg₀ hC hfit hg bg hsq
    refine ⟨Planar.Recovery.Plane.Sheet.multiplier μ g hg bg (Planar.Recovery.Plane.vacuum μ),?_,?_⟩
    · have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp
        (Planar.Recovery.Plane.Arm.Diagonal.abelian hX) _ hmem
      have h₁ := DFunLike.congr_fun hcomm Ω
      change (pullback P (Magnetic.op V b)) (X Ω) = X ((pullback P (Magnetic.op V b)) Ω) at h₁
      rw [← hv,← hj,hact,hact] at h₁
      change X (J _) = J _
      rw [← h₁]
      apply congrArg J
      apply Subtype.ext
      rw [multiplier_apply,multiplier_apply]
      apply Lp.ext
      filter_upwards [Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure g (hg.mono zeroRecord_le le_rfl) bg y₀.val,
        Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure f (hf.mono zeroRecord_le le_rfl) hb
          (Planar.Recovery.Plane.Sheet.multiplier μ g hg bg (Planar.Recovery.Plane.vacuum μ)).val,
        Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure g (hg.mono zeroRecord_le le_rfl) bg (Planar.Recovery.Plane.vacuum μ).val,
        Planar.Recovery.Plane.vacuum_ae μ,hy₀,hEE.mem_iff] with φ a₁ a₂ a₃ a₄ a₅ a₆
      rw [a₁,a₂,multiplier_apply,a₃,a₄,a₅]
      by_cases h : φ ∈ E₀
      · simp [f,h,a₆.mpr h]
      · simp [f,h,mt a₆.mp h]
    · rw [Planar.Recovery.Plane.Arm.Diagonal.distance]
      exact hd
  intro x
  refine ⟨Q x,hall x,?_⟩
  rw [multiplier_apply]
  filter_upwards [Planar.Recovery.Plane.Sheet.mul_ae μ.toMeasure f (hf.mono zeroRecord_le le_rfl) hb x.val,
    hEE.mem_iff] with φ a₁ a₂
  rw [a₁]
  by_cases h : φ ∈ E₀
  · simp [f,h,a₂.mpr h]
  · simp [f,h,mt a₂.mp h]

/-- The magnetic multipliers of the physical net form a sector. -/
theorem sector : Sector Ω N D₀ J where
  ambient := l.ambient
  vacuum := l.j_vacuum
  abelian := Planar.Recovery.Plane.Arm.Diagonal.abelian
  restrict := restrict_physical r hS hβ hu hW ht he l hg₀ hi
  cover := cover_finite r hS hβ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame
end
