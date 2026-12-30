module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum

/-! The reset of the vacuum lies in the physical space. On the
independent root it replaces the interior reading by its forecast,
which acts on the physical space as an exterior multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Loop.Time.Light.Plane (nested nested_le Hilbert realize origin localNet)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Planar.Recovery
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Collar (pairVector Reads predicted)
open Planar.Recovery.Plane.Hole (Reading)
open scoped Classical Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ}

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Equator.Loop.Time.Light.Plane.realize hν v₀ τ
local notation "Ω" => Equator.Loop.Time.Light.Plane.origin hν v₀ τ

include r hν hS ha hl hn hu hW ht he

theorem read_range {D : Set ℂ} (ho : IsOpen D) (hne : D.Nonempty) {b : ℕ → Reading}
    (hb : b ∈ side ρ π G a U D) {x : Ultra.Space V Wave.Layer} (hx : x ∈ Set.range P) :
    Magnetic.op V b x ∈ Set.range P := by
  obtain ⟨f,hf⟩ := Collar.mem_reads hb
  obtain ⟨v,rfl⟩ := hx
  have h := Diagonal.exterior r hν hS ha hl hn hu hW ht he ho hne hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
  exact ⟨_,(h.act v).symm⟩

private theorem reset_pair (e : Exhaustion ρ ν μ π G a X Y)
    {b c : ℕ → Reading} (hb : b ∈ side ρ π G a U Y) (hc : c ∈ side ρ π G a U X) :
    Ultra.operator V (reset a X (X ∪ Y)ᶜ (hole_ring X Y)) (pairVector V a X Y e.disjoint b c)
      ∈ Set.range P := by
  obtain ⟨f,hf⟩ := Collar.mem_reads hb
  obtain ⟨v,g,hv,hg,hb',_,hl',hfor⟩ := Collar.forecast r hν hS ha hl hn hu (.inr e.ring)
    e.joint b hf.2.1 hf.2.2.1 hf.2.2.2
  have hw : Reads ρ π G a U (X ∪ Y) v g := ⟨.of_forall hv,hg,hb',hl'⟩
  let wb : Law.FunctionSpace := fun p => (b p.1).wave p
  have hwb : ∀ p w, |wb p w| ≤ 1 := fun p => (b p.1).abs_wave_le_one p
  have h₀ : Law.op V (predicted a (X ∪ Y) wb) (predicted_bound _ hwb)
      (Ultra.vector V Wave.state) = Magnetic.op V v (Ultra.vector V Wave.state) := by
    rw [← op_reading]
    exact (state_eq_iff V _ _ _ _).mpr (hfor.mono_left v₀)
  have h₁ := root_of_state V a e.disjoint _ _ _ (fun p => (v p.1).abs_wave_le_one p)
    (predicted_outside V a Set.subset_union_right _)
    (reading_outside v₀ (hw.mono Set.subset_union_right).1) h₀
  have h₂ := root_reset a V e.disjoint (hole_ring X Y) wb (fun p => (c p.1).wave p) hwb
    (fun p => (c p.1).abs_wave_le_one p) (reading_outside v₀ hb.1) (reading_outside v₀ hc.1)
  rw [op_reading] at h₁
  rw [op_reading,op_reading,h₁] at h₂
  rw [pairVector,h₂]
  exact read_range r hν hS ha hl hn hu hW ht he e.interior e.inhabited hc
    (read_range r hν hS ha hl hn hu hW ht he e.interior e.inhabited
      (hw.mono Set.subset_union_left).mem (physical_root r hν hS ha hl hn hu hW ht he e))

theorem reset_range (e : Exhaustion ρ ν μ π G a X Y) :
    Ultra.operator V (reset a X (X ∪ Y)ᶜ (hole_ring X Y)) (P Ω) ∈ Set.range P := by
  let T := Ultra.operator V (reset a X (X ∪ Y)ᶜ (hole_ring X Y))
  let K := (P).toLinearMap.range.comap T.toLinearMap
  have hk : IsClosed (K : Set (Ultra.Space V Wave.Layer)) :=
    (P).isometry.isClosedEmbedding.isClosed_range.preimage T.continuous
  have h := Collar.vacuum_mem r hν hS ha hl hn hu hW ht he e.interior e.bounded e.apart
    e.disjoint (.inr e.ring) e.regular e.joint
  rw [Equator.Loop.Time.Light.Plane.realize_origin]
  change Ultra.vector V Wave.state ∈ K
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hk h
  rintro _ ⟨_,⟨b,hb,rfl⟩,_,⟨_,⟨c,hc,rfl⟩,_,rfl,rfl⟩,rfl⟩
  exact reset_pair r hν hS ha hl hn hu hW ht he e hb hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus
end
