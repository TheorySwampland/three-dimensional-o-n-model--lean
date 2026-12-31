module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One choice of uniform constants for both pencil cuts and all normalized latitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

theorem bottom_pair (ha : Small a) (ht : θ ∈ belt) : Pair a θ base left := by
  refine ⟨fun r hr => ⟨(boundaries ha ht hr).1,(boundaries ha ht hr).2.1⟩,
    fun _ _ => ⟨inter_subset_left,subset_union_left⟩,?_,
    fun _ hr _ hs he => (later ha hr hs he).2⟩
  exact fun _ _ _ hz => ⟨hz.1,fun h => hz.2 ⟨hz.1,.inl h⟩⟩

theorem upper_pair (ha : Small a) (ht : θ ∈ belt) : Pair a θ top wide := by
  refine ⟨fun r hr => (boundaries ha ht hr).2.2,?_,?_,?_⟩
  · exact fun _ _ => ⟨union_subset subset_union_right
      (inter_subset_left.trans subset_union_left),Subset.rfl⟩
  · intro r _ z hz
    have hn : z ∉ right a r := fun he => hz.2 (.inl he)
    exact ⟨Or.resolve_right hz.1 hn,hn⟩
  exact fun _ hr _ hs he => (later ha hr hs he).1.trans subset_union_left

theorem shapes : Shapes := by
  refine ⟨3,100,by norm_num,1/1000,by norm_num,1/10000,by norm_num,?_⟩
  intro a ha θ ht
  have hh : |delta| ≤ delta := by norm_num [delta]
  have hb : |-delta| ≤ delta := by rwa [abs_neg]
  refine ⟨(bottom_pair ha ht).cut ha ht hb ?_ _,(upper_pair ha ht).cut ha ht hh ?_ _,
    left_motion ha ht,top_motion ha ht,fun _ hr => buffer ha ht hr⟩
  · intro r hr
    rw [← sub_eq_add_neg]
    exact ⟨(bottom_pair ha ht).change r hr,fun _ h => (h.2 h.1).elim⟩
  intro r _
  exact ⟨fun _ h => (h.2 (.inl h.1)).elim,fun _ h => ⟨Or.resolve_right h.1 h.2,h.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
