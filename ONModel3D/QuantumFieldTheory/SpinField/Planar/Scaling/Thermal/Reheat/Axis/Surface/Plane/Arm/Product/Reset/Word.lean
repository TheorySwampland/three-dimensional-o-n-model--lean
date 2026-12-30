module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Physical.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Word

/-! The weighted reset of either hole acts on the corresponding slot
by a weighted conditional mean. -/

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
open Collar (Reads pairVector)
open Planar.Recovery.Plane.Arm.Product (Code)
open Planar.Recovery.Plane.Arm.Product.Reset (reset_eq)
open Planar.Recovery.Plane.Arm.Collar (Word Codes)
open Planar.Recovery.Plane.Arm.Diagonal (op_commute)

export Planar.Recovery.Plane.Arm.Product.Reset (slotReset slotReset_measurable slotReset_le)

variable {β : ℕ → Length.Band} {V : Ultrafilter Index}

theorem pair_symm (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y) (b c : ℕ → Reading) :
    pairVector β V a X Y hd b c = pairVector β V a Y X hd.symm c b := by
  have h : Law.root β a X Y hd = Law.root β a Y X hd.symm := Subtype.ext (funext fun p => by
    change Law.rootVector β a X Y p = Law.rootVector β a Y X p
    rw [Law.rootVector, Law.rootVector, Law.reference_symm])
  rw [pairVector, pairVector, h]
  exact congrArg (fun T => T (Ultra.vector V (Law.root β a Y X hd.symm))) (op_commute V b c).eq

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hscr : Opening.Buffer.Screens)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (hv : (V : Filter Index) ≤ mesh U)

include r hS hβ hscr hu hv in
theorem left_word {X Y Z : Set ℂ} (k : Ringed X Y Z) (hbY : Bornology.IsBounded Y)
    (hrXY : Opening.Regular ρ β μ π G a (X ∪ Y)) (C : Codes μ X Y) {s : ℕ → Reading} {σ : Field 2 → ℝ} {R : Code → ℝ}
    (hs : Reads ρ π G a U Y s σ) (hRm : Measurable R) (hR : ∀ c, 0 < R c ∧ R c ≤ 1)
    (hσ : σ =ᵐ[μ.toMeasure] R ∘ C.x 0)
    (h : Law.op V (shrink β a X Z Y) (shrink_bound β a X Z Y) (Ultra.vector V (Surface.state β)) =
      Magnetic.op V s (Ultra.vector V (Surface.state β))) (w : Word ρ π G a U C) :
    ∃ w' : Word ρ π G a U C, w'.F = slotReset C 0 R w.F ∧ w'.H = w.H ∧
      weighted β V a X Z Y k.hole_ring (pairVector β V a X Y k.disjoint w.b w.c) =
        pairVector β V a X Y k.disjoint w'.b w'.c := by
  obtain ⟨e, g, he, hg, hact⟩ := weighted_pair r hS hβ hscr hu hv k.hole_ring k.disjoint k.ring_apart
    (.inl (k.bounded_hole.union hbY)) hrXY hs w.reads_b h
  refine ⟨{ w with
    b := fun i => Magnetic.multiply (s i) (e i)
    F := slotReset C 0 R w.F
    measurable_F := slotReset_measurable C 0 hRm w.measurable_F
    F_le := slotReset_le C 0 hR w.F_le
    f := fun φ => σ φ * g φ
    reads_b := Collar.Reads.multiply r.mesh r.field hs (he.mono Set.subset_union_right)
    f_eq := reset_eq C 0 hRm hR w.measurable_F w.F_le hσ w.f_eq hg }, rfl, rfl, hact w.c w.g w.reads_c⟩

include r hS hβ hscr hu hv in
theorem right_word {X Y Z : Set ℂ} (k : Ringed Y X Z) (hbX : Bornology.IsBounded X)
    (hrXY : Opening.Regular ρ β μ π G a (X ∪ Y)) (C : Codes μ X Y) {s : ℕ → Reading} {σ : Field 2 → ℝ} {R : Code → ℝ}
    (hs : Reads ρ π G a U X s σ) (hRm : Measurable R) (hR : ∀ c, 0 < R c ∧ R c ≤ 1)
    (hσ : σ =ᵐ[μ.toMeasure] R ∘ C.x 1)
    (h : Law.op V (shrink β a Y Z X) (shrink_bound β a Y Z X) (Ultra.vector V (Surface.state β)) =
      Magnetic.op V s (Ultra.vector V (Surface.state β))) (w : Word ρ π G a U C) :
    ∃ w' : Word ρ π G a U C, w'.F = w.F ∧ w'.H = slotReset C 1 R w.H ∧
      weighted β V a Y Z X k.hole_ring (pairVector β V a X Y k.disjoint.symm w.b w.c) =
        pairVector β V a X Y k.disjoint.symm w'.b w'.c := by
  obtain ⟨e, g, he, hg, hact⟩ := weighted_pair r hS hβ hscr hu hv k.hole_ring k.disjoint k.ring_apart
    (.inl (k.bounded_hole.union hbX)) (Set.union_comm X Y ▸ hrXY) hs w.reads_c h
  rw [Set.union_comm Y X] at hg
  refine ⟨{ w with
    c := fun i => Magnetic.multiply (s i) (e i)
    H := slotReset C 1 R w.H
    measurable_H := slotReset_measurable C 1 hRm w.measurable_H
    H_le := slotReset_le C 1 hR w.H_le
    g := fun φ => σ φ * g φ
    reads_c := Collar.Reads.multiply r.mesh r.field hs (he.mono Set.subset_union_right)
    g_eq := reset_eq C 1 hRm hR w.measurable_H w.H_le hσ w.g_eq hg }, rfl, rfl, ?_⟩
  rw [pair_symm, hact w.b w.f w.reads_b, ← pair_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
