module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus.Support
import Mathlib.Tactic.Linarith

/-! An independent distant window allows the same full control ring
to be used in a bounded two-hole chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout

open Critical Filter MeasureTheory StatisticalMechanics Set Metric
open NonGaussian (betaChi)
open Equator.Loop.Time.Lower.Frame (Halo holes_physical group_singleton)
open Equator.Plane.Bridge (Config)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Arm (Regular)
open Planar.Recovery.Plane.Arm.Product.Physical (Holes)
open Planar.Recovery.Plane.Arm.Product.Reset (Ringed)
open scoped Topology Classical

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {s b : ℝ} {F : Finset ℂ}

open Equator.Loop.Time.Lower.Contact (openSquare)

variable (hb : 0 < b)

private theorem distant_windows (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ D E : Set ℂ, IsOpen D ∧ IsOpen E ∧ Bornology.IsBounded D ∧ Bornology.IsBounded E ∧
      closure (openSquare 0 (2*b)) ⊆ D ∧
      closure ((border hb (distant b)).outer s) ⊆ E ∧ Disjoint (closure D) (closure E) := by
  have h := border_away hb (distant_away hb (c := 4*b) le_rfl) hs (c := 3*b) (by linarith)
  have h₀ := h.mono_left (axis_closed (show 2*b < 3*b by linarith))
  have hx : IsCompact (closure (openSquare 0 (2*b))) := axis_small.isCompact_closure
  obtain ⟨d,hd,hsep⟩ := h₀.exists_cthickenings hx isClosed_closure
  exact ⟨_,_,isOpen_thickening,isOpen_thickening,axis_small.closure.thickening,
    (Halo.outer_window _ _).bounded.closure.thickening,self_subset_thickening hd _,
    self_subset_thickening hd _,hsep.mono (closure_thickening_subset_cthickening _ _)
      (closure_thickening_subset_cthickening _ _)⟩

include r hν hS ha hl hn hW ht he in
theorem control (hs : s ∈ Ioo (0:ℝ) 1)
    (hv : Halo.Valid ![innerHalo hb,border hb (distant b)] μ s)
    {Y : Set ℂ} (hy : IsOpen Y)
    (hap : Disjoint (closure ((innerHalo hb).hole s)) (closure Y))
    (hm : Yᶜ ⊆ openSquare 0 (15*b/8))
    (hr : Regular ρ ν μ π G a ((innerHalo hb).hole s ∪ Y)) :
    ∃ B R D E : Set ℂ, Holes ρ ν μ π G a ((innerHalo hb).hole s) B
      ((innerHalo hb).hole s ∪ Y)ᶜ R D E := by
  obtain ⟨D,E,ho,ho',hd,he',hx,hk,hsep⟩ := distant_windows hb hs
  let X := (innerHalo hb).hole s
  let Z := (X ∪ Y)ᶜ
  have hi : closure ((innerHalo hb).outer s) ⊆ D := (inner_margin hb hs).trans
    ((axis_le (show 2*(7*b/8) ≤ 2*b by linarith)).trans (subset_closure.trans hx))
  have h := physical_pair r hν hS ha hl hn hW ht he hv ho ho' hd he' hi hk hsep
  have hy' : X ∪ Z = Yᶜ := by
    have hh : Disjoint X Y := hap.mono subset_closure subset_closure
    ext x
    simp only [Z,Set.mem_union,Set.mem_compl_iff]
    have hn' : x ∈ X → x ∉ Y := fun hh' => Set.disjoint_left.mp hh hh'
    tauto
  have hsub : closure (X ∪ Z) ⊆ D := by
    rw [hy']
    exact (closure_mono (hm.trans (axis_le (show 15*b/8 ≤ 2*b by linarith)))).trans hx
  have hr' : Ringed X ((border hb (distant b)).hole s) Z := by
    refine ⟨h.first.open_hole,h.first.bounded_hole,
      hd.subset (subset_union_right.trans (subset_closure.trans hsub)),
      Annulus.hole_ring X Y,h.first.apart,?_,?_⟩
    · have h₁ : Z ⊆ D := subset_union_right.trans (subset_closure.trans hsub)
      have h₂ := ((border hb (distant b)).bounds hs).2.1
      exact hsep.mono (h₁.trans subset_closure)
        (subset_closure.trans (h₂.trans (subset_closure.trans (hk.trans subset_closure))))
    rw [hy',compl_compl]
    exact hap
  refine ⟨_,_,_,_,replace_ring h hr' ?_ ?_ hsub⟩
  · exact (h.first.open_hole.union hy).measurableSet.compl
  change Regular ρ ν μ π G a (X ∪ Y)ᶜᶜ
  rw [compl_compl]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
