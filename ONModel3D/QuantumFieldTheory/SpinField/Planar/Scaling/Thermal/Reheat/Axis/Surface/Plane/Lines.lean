module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Lines
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Lines

/-! A strict separation along one coordinate gives a uniform
lattice gap. The strip test then separates the compressed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Recover
open Light.Plane (At nested nested_le)
open Equator.Contact.Outer.Multiply (Separates Lines coordinate_gap sample_coordinate)
open Recovery.Plane.Hole.Rectangle (coord)
open Surface.Strip (StripTest)

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ} {A B : Set ℂ}
    {β : ℕ → Band} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {ht : Tendsto t U atTop}

private theorem strip_separates (hs : StripTest β hW ht) (hA : IsCompact A) (hB : IsCompact B)
    {j : Fin 2} (hg : ∀ x ∈ A, ∀ y ∈ B, coord x j < coord y j) :
    Separates (realize β (nested_le U hW) ht) t A B := by
  intro X Y hx hy
  obtain ⟨P,_,⟨Z,hZ,rfl⟩,hP⟩ := hx
  obtain ⟨Q,_,⟨T,hT,rfl⟩,hQ⟩ := hy
  have h₁ : At (nested U W) t A P := ⟨A,hA,Set.Subset.rfl,hP⟩
  have h₂ : At (nested U W) t B Q := ⟨B,hB,Set.Subset.rfl,hQ⟩
  obtain ⟨δ,hδ,he⟩ := coordinate_gap hA hB hg
  have hgap : ∀ᶠ p : Index in nested U W, ∀ x ∈ P p.1 p.2.1, ∀ y ∈ Q p.1 p.2.1,
      δ * Real.exp (t p.1) ≤ 1 * ((y j:ℝ) - (x j:ℝ)) := by
    filter_upwards [hP,hQ] with p hp hq x hx y hy
    have h := mul_le_mul_of_nonneg_right (he _ (hp x hx) _ (hq y hy)) (Real.exp_pos (t p.1)).le
    rw [one_mul]
    rwa [sub_mul,sample_coordinate,sample_coordinate] at h
  obtain ⟨s,hs',hw⟩ := hs h₁.framed h₂.framed (Or.inl rfl) hδ hgap Z T hZ hT
  have hd : ∀ᶠ p : Index in nested U W, Disjoint (P.bits p) (Q.bits p) := by
    filter_upwards [hP,hQ] with p hp hq
    exact Equator.Plane.block_disjoint _ (Finset.disjoint_left.mpr fun x hx hy =>
      (hg _ (hp x hx) _ (hq x hy)).false)
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [pullback_inner,realize_observe,realize_observe]
  exact (tested_product β (nested_le U hW) ht hs'
    (hZ.commute hT hd) hw h₁.framed hZ x y).1

theorem lines_of_strip (hs : StripTest β hW ht) :
    Lines (realize β (nested_le U hW) ht) t := by
  rintro A B hA hB ⟨j,z,⟨ha,hb⟩|⟨hb,ha⟩⟩
  · exact strip_separates (hW := hW) hs hA hB (j := j) fun x hx y hy => (ha x hx).trans (hb y hy)
  exact (strip_separates (hW := hW) hs hB hA (j := j) fun y hy x hx => (hb y hy).trans (ha x hx)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
