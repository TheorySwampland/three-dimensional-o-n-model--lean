module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reach

/-! Translate a common finite contact chart into exact equality of the active Taylor lists at two different trial depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {f : Test A} {s B c : ℝ} {m a k : ℕ}

namespace Launch

variable (x : Launch T f s B c m a)

def roots := x.grid.hits T.zone (fun i => {i}) (x.register.current 0)

def links := x.grid.neighbors T.zone (fun i => {i})

/-- Only the sets reachable within the prescribed order are compared. -/
structure Common (x : Launch T f s B c m a) (z : Launch T' f s B c m a)
    (k : ℕ) (W : ℕ → Set Site) : Prop where
  grow : Monotone W
  first : (x.roots : Set Site) ⊆ W 0
  step : ∀ j < k, ∀ i ∈ W j, (x.links i : Set Site) ⊆ W (j+1)
  inside : ∀ i ∈ W k, i ∈ T.zone → i ∈ T'.zone
  root : ∀ i ∈ W k, i ∈ x.roots → i ∈ z.roots
  link : ∀ i ∈ W k, ∀ j ∈ W k, j ∈ x.links i → j ∈ z.links i

variable {x} {z : Launch T' f s B c m a} {W W' : ℕ → Set Site}

theorem Common.subset (h : Common x z k W) {r : ℕ} (hr : r ≤ k) :
    x.active r ⊆ z.active r := by
  intro V hV
  obtain ⟨he,hv⟩ := mem_filter.mp hV
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  have ht : Attached x.links x.roots V := hb
  have hu := reachable ht W h.grow h.first h.step (by omega)
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_powerset.mpr (fun i hi => h.inside i (hu hi) (mem_powerset.mp ha hi)),
      transport ht (fun i hi => h.root i (hu hi)) (fun i hi j hj => h.link i (hu hi) j (hu hj))⟩,hv⟩

theorem Common.eq (h : Common x z k W) (h' : Common z x k W') {r : ℕ} (hr : r ≤ k) :
    x.active r = z.active r := Subset.antisymm (h.subset hr) (h'.subset hr)

end Launch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
