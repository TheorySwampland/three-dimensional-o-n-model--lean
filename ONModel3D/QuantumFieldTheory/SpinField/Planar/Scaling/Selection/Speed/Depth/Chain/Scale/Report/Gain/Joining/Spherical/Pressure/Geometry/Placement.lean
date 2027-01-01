module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Move
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Each fine position remains within a quarter of the parent
contact radius of a registered center. Hence every old exclusion
survives the two possible choices of placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

open Translation.Vacuum

variable {u v : Finset (Object (Cell (n*b)))} {s t : Finset (Cell n)}


theorem Move.located {hb : 0 < b} (hm : Move hb u s)
    (hn : 0 < n) (hA : 16 ≤ A) (hu : u ∈ source n b A ha)
    {x : Cell (n*b)} (hx : x ∈ unionChild u) :
    ∃ y ∈ s, dist x.center y.center ≤ A/(4*n) := by
  rcases hm with rfl|⟨a,i,rfl,hi,hs,rfl⟩
  · refine ⟨_,parent_mem _ hx,(Cell.parent_dist hb x).trans ?_⟩
    field_simp
    linarith
  have hm := mem_powerset.mp (mem_filter.mp hu).1 (mem_singleton_self _)
  have ha' : a ∈ active (n*b) A ha := inl_mem_disjSum.mp hm
  rw [child_singleton] at hx
  exact ⟨_,mem_singleton_self _,distance hn hb hA (active_connected _ ha') hs hi hx⟩

theorem Move.preserves {hb : 0 < b} (hm : Move hb u s) (hm' : Move hb v t)
    (hn : 0 < n) (hA : 16 ≤ A) (hu : u ∈ source n b A ha) (hv : v ∈ source n b A ha)
    (he : (blocks (graph (close n b A ha))).clash u v) :
    ¬ (contact n A ha).Apart s t := by
  obtain ⟨x,hx,y,hy,hxy⟩ := output_witness active_connected hu hv he
  obtain ⟨i,hi,h₁⟩ := hm.located hn hA hu hx
  obtain ⟨j,hj,h₂⟩ := hm'.located hn hA hv hy
  intro hs
  refine hs i hi j hj ?_
  change dist x.center y.center ≤ A/(3*n) at hxy
  change dist i.center j.center ≤ A/n
  rw [dist_comm] at h₁
  refine (dist_triangle _ x.center _).trans ((add_le_add h₁
    ((dist_triangle _ y.center _).trans (add_le_add hxy h₂))).trans ?_)
  field_simp
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
