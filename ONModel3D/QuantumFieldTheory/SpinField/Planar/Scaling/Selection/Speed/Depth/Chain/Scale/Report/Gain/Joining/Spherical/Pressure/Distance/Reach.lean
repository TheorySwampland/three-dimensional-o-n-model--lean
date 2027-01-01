module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Root
import Mathlib.Tactic.Linarith

/-! Measure the spatial reach of a registered component in terms
of its support cost. The estimate is uniform in the grid width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Finset Translation.Vacuum Fusion Geometry
open Projection (height)
open scoped Classical

variable {X Y J : Type} {H : Gas Y} {F : Gas (Object X)}
    {S : Finset (Finset (Object X))} {T : Finset (Finset Y)}
    {q : Registration (blocks F) S H T J}
    {r : X → ℝ} {s : Y → ℝ} {l : J → ℕ}
    {t : Finset J} {y : Y}


structure Reach (q : Registration (blocks F) S H T J)
    (r : X → ℝ) (s : Y → ℝ) (l : J → ℕ) : Prop where
  connected : ∀ i ∈ T, H.Connected i
  size : ∀ j ∈ q.domain, (q.site j).card ≤ l j
  touch : ∀ i j, H.clash i j → dist (s i) (s j) ≤ 1/8
  moved : ∀ j ∈ q.domain, ∀ x ∈ unionChild (q.label j), ∃ y ∈ q.site j, s y ≤ r x + 1/8

namespace Reach

variable (h : Reach q r s l)
include h

theorem cost (ht : t ∈ sets H q.domain q.site) :
    (t.biUnion q.site).card ≤ volume l t := by
  have hu := mem_powerset.mp (mem_filter.mp ht).1
  exact card_biUnion_le.trans (sum_le_sum fun j hj => h.size j (hu hj))

theorem spread (ht : t ∈ sets H q.domain q.site)
    (hy : y ∈ t.biUnion q.site) {w : Y} (hw : w ∈ t.biUnion q.site) :
    s w ≤ s y + (volume l t:ℝ)/8 := by
  let u := t.biUnion q.site
  have he := growth (h.connected u (q.support t ht)) h.touch hy (volume l t)
  rw [min_eq_left ((h.cost ht).trans (Nat.le_succ _))] at he
  have hu := eq_of_subset_of_card_le (filter_subset _ _) he
  have hx := (mem_filter.mp (hu.symm.subset hw)).2
  rw [Real.dist_eq] at hx
  linarith only [hx,le_abs_self (s w-s y)]

end Reach

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
