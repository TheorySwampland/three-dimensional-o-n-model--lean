module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Reset

/-! Two halo windows give the hypotheses of a physical chart.
A regular control ring in the first window may replace its collar. -/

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

omit [IsProbabilityMeasure ρ] in
theorem replace_ring {X Y Z R D E Z' : Set ℂ} (h : Holes ρ ν μ π G a X Y Z R D E)
    (hr : Ringed X Y Z') (hm : MeasurableSet Z') (hreg : Regular ρ ν μ π G a Z'ᶜ)
    (hs : closure (X ∪ Z') ⊆ D) : Holes ρ ν μ π G a X Y Z' R D E :=
  ⟨hr,h.second,h.nonempty_first,h.nonempty_second,hm,h.measurable_second,
    h.regular_first,h.regular_second,h.regular_union,hreg,h.regular_ring_second,
    h.open_first,h.open_second,h.bounded_first,h.bounded_second,hs,h.inside_second,h.windows⟩

variable {H K : Halo}

include r hν hS ha hl hn hW ht he

theorem physical_pair (hv : Halo.Valid ![H,K] μ s)
    {D E : Set ℂ} (ho : IsOpen D) (ho' : IsOpen E)
    (hb : Bornology.IsBounded D) (hb' : Bornology.IsBounded E)
    (hi : closure (H.outer s) ⊆ D) (hi' : closure (K.outer s) ⊆ E)
    (hd : Disjoint (closure D) (closure E)) :
    Holes ρ ν μ π G a (H.hole s) (K.hole s)
      (H.outer s \ H.hole s) (K.outer s \ K.hole s) D E := by
  have hc : ({0} : Set (Fin 2))ᶜ = {1} := by
    ext i
    fin_cases i <;> simp
  have h := holes_physical r hν hS ha hl hn hW ht he hv (I := {0})
    (singleton_nonempty _) ⟨1,by simp⟩ ho ho' hb hb' (by rw [group_singleton]; exact hi)
      (by rw [hc,group_singleton]; exact hi') hd
  rw [hc] at h
  simp only [group_singleton,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  exact h

theorem bounded_pair (hv : Halo.Valid ![H,K] μ s) :
    ∃ Z R D E : Set ℂ, Holes ρ ν μ π G a (H.hole s) (K.hole s) Z R D E := by
  obtain ⟨U,hU,hm⟩ := hv.enlarge
  exact ⟨_,_,_,_,physical_pair r hν hS ha hl hn hW ht he hv
    (hU 0).1 (hU 1).1 (hU 0).2.1 (hU 1).2.1 (hU 0).2.2 (hU 1).2.2 (hm (by decide : (0:Fin 2) ≠ 1))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
