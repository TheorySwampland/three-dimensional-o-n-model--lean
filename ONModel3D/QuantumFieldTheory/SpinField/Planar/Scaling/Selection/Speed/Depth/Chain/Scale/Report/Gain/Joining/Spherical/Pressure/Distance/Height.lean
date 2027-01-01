module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Reach
import Mathlib.Tactic.Linarith

/-! The row height controls both the highest registered output
and the lowest possible contributing input. -/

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


namespace Reach

variable (h : Reach q r s l)
include h

theorem extent (ht : t ∈ sets H q.domain q.site) (hy : y ∈ t.biUnion q.site) :
    height s (t.biUnion q.site) ≤ s y + (volume l t:ℝ)/4 := by
  have he : (t.biUnion q.site).Nonempty := ⟨y,hy⟩
  obtain ⟨z,hz,hv⟩ := exists_mem_eq_sup' he s
  rw [height,dite_eq_left he,hv]
  linarith only [h.spread ht hy hz,Nat.cast_nonneg (α := ℝ) (volume l t)]

theorem input (ht : t ∈ sets H q.domain q.site) (hy : y ∈ t.biUnion q.site)
    {j : J} (hj : j ∈ t) {x : X} (hx : x ∈ unionChild (q.label j)) :
    s y - (volume l t:ℝ)/4 ≤ r x := by
  have hu := mem_powerset.mp (mem_filter.mp ht).1
  obtain ⟨z,hz,he⟩ := h.moved j (hu hj) x hx
  have hs := h.spread ht (mem_biUnion.mpr ⟨j,hj,hz⟩) hy
  have hv : 1 ≤ volume l t := (show 1 ≤ (t.biUnion q.site).card from card_pos.mpr ⟨y,hy⟩).trans (h.cost ht)
  have hw : (1:ℝ) ≤ volume l t := by exact_mod_cast hv
  linarith only [hs,he,hw]

end Reach

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
