module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Rates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Read

/-! For a batch satisfying the layout separation, every sub-batch
selects a disjoint collection of raw subtrees. The same charge per
task works on the selected batch and its singleton restrictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {T : Type} {m k d n : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    {M : Layout T} {r₀ : ℕ} {u : Region M L.Index r₀} {I : Finset T}

structure Frames (L : Experiment.Layout m) (u : Region M L.Index r₀) (k d : ℕ) where
  closed : ∀ i, Closed (u.marks i)
  cut : T → ℕ
  upper : ∀ i, M.level i + d < M.pivot → k+1 ≤ cut i

namespace Frames

variable (F : Frames L u k d) (G : Shadows L k Z)

def slice (I : Finset T) (ha : (I : Set T).Pairwise M.apart) : Slice L I :=
  ⟨u.marks,F.cut,fun i _ => F.closed i,fun _ hi _ hj he => u.separate _ _ (ha hi hj he)⟩

def overlap (n : ℕ) :=
  ∀ i, M.pivot ≤ M.level i + d → M.level i ≤ M.last →
    (univ.filter fun z => ¬ Disjoint (G.sites z) (u.marks i)).card ≤ n

theorem count (ha : (I : Set T).Pairwise M.apart) (h : overlap (u := u) (d := d) G n)
    (hp : ∀ i ∈ I, M.pivot ≤ M.level i + d) (hl : ∀ i ∈ I, M.level i ≤ M.last) :
    ((F.slice I ha).removed G).card ≤ n * I.card :=
  (F.slice I ha).removed_count G (fun i hi => h i (hp i hi) (hl i hi))

theorem one (ha : (I : Set T).Pairwise M.apart) (h : overlap (u := u) (d := d) G n)
    {i : T} (hi : i ∈ I) (hp : M.pivot ≤ M.level i + d) (hl : M.level i ≤ M.last) :
    (((F.slice I ha).one i hi).removed G).card ≤ n := by
  have hc := ((F.slice I ha).one i hi).removed_count G (n := n) (by
    intro j hj
    obtain rfl := mem_singleton.mp hj
    exact h _ hp hl)
  simpa only [card_singleton,mul_one] using hc

theorem singleton_in (ha : (I : Set T).Pairwise M.apart) {i : T} (hi : i ∈ I) :
    ((F.slice I ha).one i hi).bottom ⊆ (F.slice I ha).before := by
  intro x hx
  apply (F.slice I ha).included
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,(singleton_subset_iff.mpr hi) hj,he⟩

end Frames

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
