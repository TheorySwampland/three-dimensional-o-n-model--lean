module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Pair

/-! The rectangular collar transport also applies when the second
hole is cut off by a third, larger halo. -/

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

variable {H K L : Halo}

include r hν hS ha hl hn hW ht he in
theorem regular_joint (h : Halo.Smooth ![H,K,L] μ s) :
    Regular ρ ν μ π G a (H.hole s ∪ (L.outer s \ K.hole s)ᶜ) := by
  have hi := Planar.Recovery.Plane.Sheet.Exchange.expands_of_strip r hν hS ha hl hn hW ht he
    (fun _ u => Equator.Loop.Time.Light.Slab.Band.estimate.strip hν hW (ht.mono_left u))
  let g : Fin 3 → Halo := ![H,K,L]
  have hh : Halo.holes g {0,1} s = H.hole s ∪ K.hole s := by
    simp only [Halo.holes,biUnion_insert,biUnion_singleton,g,Matrix.cons_val_zero,Matrix.cons_val_one]
  have ho : Halo.covers g (some {2}) s = L.outer s := by
    simp only [Halo.covers,biUnion_singleton,g,Matrix.cons_val_two]
    rfl
  have hc : (H.hole s ∪ (L.outer s \ K.hole s)ᶜ)ᶜ =
      L.outer s \ (H.hole s ∪ K.hole s) := by
    ext x
    simp only [mem_compl_iff,mem_union,Set.mem_sdiff]
    tauto
  have hw : (closure (H.hole s ∪ (L.outer s \ K.hole s)ᶜ))ᶜ =
      L.outer s \ closure (H.hole s ∪ K.hole s) := by
    rw [← interior_compl,hc,Set.sdiff_eq,interior_inter,(L.outer_open s).interior_eq,interior_compl]
    rfl
  have hr := Halo.collar r hν hS ha hl hn hi (g := g) h {0,1} {2}
  rw [hh,ho] at hr
  unfold Regular
  rw [hc,hw]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
