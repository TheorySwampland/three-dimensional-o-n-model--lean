module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Request

/-! A bounded request uses a bounded number of cells. All stopped
positions lie above one common generation, uniformly in the number
of extra rows used to supply the angular test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Layer (Spot Room Issue ScaleMap)
open Layer.Issue (source)
open Shield.Lattice (point size)

namespace Physical.Cut

variable {T : Type} {m k d K N ℓ r₀ a n : ℕ} {R c ε δ τ : ℝ}
    {L : Experiment.Layout m} {M : Layout T} {q : T → Spot L n}
    {H : Shield.Lattice.Mesh T R K} {π₀ : ScaleMap H τ r₀}
    {g : Room q H π₀ M} {E : Epoch L q M N k d}
    {I : Finset T} {ha : (I : Set T).Pairwise M.apart}

theorem Request.band (h : Request M a c ε I δ)
    (hm : 0 < m) (hx : g.cell = point L ℓ N)
    (hs : ∀ i, H.side i = size m ℓ N (L.level (source (q i).home))) :
    ((frames g E).slice I ha).bottom.card ≤ (a+1) * slots m d R := by
  refine card_biUnion_le.trans ?_
  refine le_trans (b := ∑ _i ∈ I, slots m d R) (sum_le_sum fun i _ => ?_) ?_
  · refine (card_le_card ?_).trans (band_count g hm hx hs i d)
    intro x hh
    obtain ⟨ht,hh⟩ := mem_filter.mp hh
    change L.level x = L.level (source (q i).home)-d at hh
    exact mem_filter.mpr ⟨ht,by omega⟩
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h.count

theorem Request.level (h : Request M a c ε I δ) (hk : k ≤ N)
    {x : L.Index} (hx : x ∈ ((frames g E).slice I ha).bottom) :
    k + 1 ≤ L.level x + (2*M.width*a + d) := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  have hu := (mem_filter.mp hx).2
  change L.level x = L.level (source (q i).home)-d at hu
  have hh := h.depth hi
  have hp := E.pivot
  have hr := E.rank i
  have ht := E.top i
  omega

end Physical.Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
