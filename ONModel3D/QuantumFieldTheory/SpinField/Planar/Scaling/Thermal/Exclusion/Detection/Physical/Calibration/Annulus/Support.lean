module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Physical.Coordinates

/-! The conditional reference with a whole exterior hole is a
physical vector by exhaustion with bounded annular holes. -/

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

open Planar.Recovery.Plane.Arm.Product.Physical
  (Holes op_one one_reads exists_first exists_realized exists_coordinates)

structure Exhaustion (ρ : Measure Ξ) (ν : ProbabilityMeasure Config) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Config) (G : Ξ → Field 2) (a : ℕ → Spacing) (X Y : Set ℂ) : Prop where
  interior : IsOpen X
  inhabited : X.Nonempty
  bounded : Bornology.IsBounded X
  exterior : IsOpen Y
  outside : Y.Nonempty
  apart : Disjoint (closure X) (closure Y)
  ring : Bornology.IsBounded (X ∪ Y)ᶜ
  regular : Regular ρ ν μ π G a X
  joint : Regular ρ ν μ π G a (X ∪ Y)
  annuli : ∀ m : ℕ, ∃ B Z R D E : Set ℂ, B ⊆ Y ∧
    (∀ y ∈ Y \ B, (m:ℝ) < ‖y‖) ∧ Holes ρ ν μ π G a X B Z R D E

omit [IsProbabilityMeasure ρ] in
theorem Exhaustion.disjoint (e : Exhaustion ρ ν μ π G a X Y) : Disjoint X Y :=
  e.apart.mono subset_closure subset_closure

theorem hole_ring (X Y : Set ℂ) : Disjoint X (X ∪ Y)ᶜ :=
  Set.disjoint_left.mpr fun _ hx h => h (.inl hx)

include r hν hS ha hl hn hu hW ht he in
theorem bounded_root {B Z R D E : Set ℂ} (h : Holes ρ ν μ π G a X B Z R D E) :
    Ultra.vector V (root a X B h.first.disjoint) ∈ Set.range P := by
  obtain ⟨F⟩ := exists_realized r hν hS ha hl hn hu hW ht he h
  obtain ⟨e,he'⟩ := exists_coordinates r hν hS ha hl hn hu hW ht he h F
  obtain ⟨w,hb,hc⟩ := exists_first r hu F.I.codes h.regular_second (one_reads B)
    h.regular_first (one_reads X)
  refine ⟨_,(he' _).trans ((F.I.read w).trans ?_)⟩
  rw [pairVector,hb,hc,op_one,one_apply_eq_self,one_apply_eq_self]

include r hν hS ha hl hn hu hW ht he in
theorem physical_root (e : Exhaustion ρ ν μ π G a X Y) :
    Ultra.vector V (root a X Y e.disjoint) ∈ Set.range P := by
  refine (P).isometry.isClosedEmbedding.isClosed_range.closure_subset
    (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨m,hm⟩ := root_distance hν ha e.bounded e.disjoint hu v₀ hε
  obtain ⟨B,Z,R,D,E,hB,hfar,h⟩ := e.annuli m
  exact ⟨_,bounded_root r hν hS ha hl hn hu hW ht he h,(dist_comm ..).trans_lt (hm B hB hfar)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus
end
