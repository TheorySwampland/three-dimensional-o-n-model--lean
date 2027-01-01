module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Band

/-! The strict half of the split uses only nodes of the original
tree. The other half uses only the unchanged private prefix. The
number of positions depends on the request itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Layer (Spot Room Issue ScaleMap)
open Layer.Issue (source)
open Shield.Lattice (point size)

namespace Physical.Window

variable {T : Type} {m n j k d K N ℓ r₀ a u : ℕ} {R c ε δ τ : ℝ}
    {L P : Experiment.Layout m} {Λ : Finset Site}
    {M : Layout T} {q : T → Spot P u}
    {H : Shield.Lattice.Mesh T R K} {π₀ : ScaleMap H τ r₀}
    {g : Room q H π₀ M} {E : Epoch P q M N k d}
    {I : Finset T} {ha : (I : Set T).Pairwise M.apart}


variable (h : Experiment.Extends (region L Λ) P n)

theorem strict (he : n+1+j = k) (hp : ∀ i ∈ I, M.level i+d < M.pivot)
    {x : L.Index} (hx : x ∈ chosen h ((frames g E).slice I ha).bottom) :
    j+2 ≤ L.level x := by
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp (send_member h hx)
  have ht : P.level (send h x) = P.level (source (q i).home)-d := (mem_filter.mp hh).2
  have := hp i hi
  have := send_level h hx
  have := E.rank i
  have := E.pivot
  omega

private theorem earlier_of_level (x : L.Index) (hx : L.level x ≤ j+1) : x ∈ earlier L j :=
  mem_filter.mpr ⟨mem_univ _,hx⟩

theorem early (he : n+1+j = k) (hk : k ≤ N)
    (hp : ∀ i ∈ I, M.pivot ≤ M.level i+d) :
    chosen h ((frames g E).slice I ha).bottom ⊆ earlier L j := by
  intro x hx
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp (send_member h hx)
  have ht : P.level (send h x) = P.level (source (q i).home)-d := (mem_filter.mp hh).2
  have := hp i hi
  have := send_level h hx
  have := E.rank i
  have := E.pivot
  have := E.top i
  apply earlier_of_level (L := L) (j := j) x
  omega

theorem count (hm : 0 < m) (hx : g.cell = point P ℓ N)
    (hs : ∀ i, H.side i = size m ℓ N (P.level (source (q i).home))) :
    (chosen h ((frames g E).slice I ha).bottom).card ≤ I.card * slots m d R := by
  refine (chosen_le h _).trans (card_biUnion_le.trans ?_)
  refine le_trans (b := ∑ _i ∈ I, slots m d R) (sum_le_sum fun i _ => ?_) ?_
  · refine (card_le_card ?_).trans (band_count g hm hx hs i d)
    intro x hh
    obtain ⟨ht,hh⟩ := mem_filter.mp hh
    change P.level x = P.level (source (q i).home)-d at hh
    exact mem_filter.mpr ⟨ht,by omega⟩
  rw [sum_const,smul_eq_mul]

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
