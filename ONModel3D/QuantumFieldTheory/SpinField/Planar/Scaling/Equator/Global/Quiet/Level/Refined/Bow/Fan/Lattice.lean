module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Result

/-! Nesting and boundary conditions for the endpoint operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open Latitude (widths belt)

variable {θ d : ℝ} {X Y : ℝ → Set ℂ}

theorem Sheet.union (hx : Sheet X) (hy : Sheet Y) : Sheet (fun r => X r ∪ Y r) := by
  refine ⟨fun _ hr => (hx.open_set _ hr).union (hy.open_set _ hr),
    fun _ hr => union_subset (hx.bounded _ hr) (hy.bounded _ hr),
    fun _ hr => (hx.support _ hr).frontier_union (hy.support _ hr),?_,?_⟩
  · intro r hr s hs hh
    rw [closure_union]
    exact union_subset_union (hx.nested _ hr _ hs hh) (hy.nested _ hr _ hs hh)
  intro r hr x he a ha
  exact he.imp (fun h => hx.radial r hr x h a ha) (fun h => hy.radial r hr x h a ha)

theorem Sheet.inter (hx : Sheet X) (hy : Sheet Y) : Sheet (fun r => X r ∩ Y r) := by
  refine ⟨fun _ hr => (hx.open_set _ hr).inter (hy.open_set _ hr),
    fun _ hr => inter_subset_left.trans (hx.bounded _ hr),
    fun _ hr => (hx.support _ hr).frontier_inter (hy.support _ hr),?_,?_⟩
  · intro r hr s hs hh
    exact subset_inter ((closure_mono inter_subset_left).trans (hx.nested _ hr _ hs hh))
      ((closure_mono inter_subset_right).trans (hy.nested _ hr _ hs hh))
  intro r hr x he a ha
  exact ⟨hx.radial r hr x he.1 a ha,hy.radial r hr x he.2 a ha⟩

theorem single (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (u : ℝ) :
    Sheet (fun r => cap (θ,r) d u) := by
  have he (r : ℝ) : upper (θ,r) d u u = cap (θ,r) d u := by
    ext x
    simp [upper]
  simpa only [he] using upper_sheet ht hd u u

theorem pair (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (a b : ℝ) :
    Sheet (fun r => join (θ,r) d a b) :=
  (single ht hd a).union (single ht hd b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
