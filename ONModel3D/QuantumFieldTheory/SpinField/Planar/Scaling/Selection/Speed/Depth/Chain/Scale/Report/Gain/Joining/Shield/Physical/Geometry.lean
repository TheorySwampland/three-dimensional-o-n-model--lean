module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Lower

/-! Translate the stopping epoch of a raw task to the layer number
of the ordered history. One extra generation before the first
complete private record is reserved for stopped letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Layer (Spot Room Issue ScaleMap)
open Layer.Issue (source)
open Shield.Lattice (point size size_pos size_later size_strict directory Archive)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

namespace Physical

variable {T : Type} {m n k K N ℓ d r₀ : ℕ} {R c : ℝ} {L : Experiment.Layout m}
    {M : Layout T} {q : T → Spot L n} {G : Shield.Lattice.Mesh T R K}
    {p : ScaleMap G c r₀} {Z : Finset Site}
    (g : Room q G p M)

structure Epoch (L : Experiment.Layout m) (q : T → Spot L n) (M : Layout T)
    (N k d : ℕ) : Prop where
  pivot : M.pivot = N-k
  rank : ∀ i, M.level i = N+1 - L.level (source (q i).home)
  top : ∀ i, L.level (source (q i).home) ≤ N
  above : ∀ i, M.level i ≤ M.last → (q i).Above (L.level (source (q i).home)-d)

variable (h : Epoch L q M N k d)

def frames (h : Epoch L q M N k d) : Frames L g.region k d where
  closed i := (q i).closed
  cut i := L.level (source (q i).home)-d
  upper i hi := by
    have := h.rank i
    have := h.pivot
    omega

include h in
theorem overlap (hm : 0 < m) (hx : g.cell = point L ℓ N)
    (hs : ∀ i, G.side i = size m ℓ N (L.level (source (q i).home)))
    (hl : L.Separate) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    Frames.overlap (u := g.region) (d := d) (shadows hz) (2*slots m d R) := by
  intro i hi hu
  refine price_count g hm hx hs hl hz i (h.above i hu) ?_
  have := h.top i
  have := h.rank i
  have := h.pivot
  omega

theorem later_count (hm : 0 < m) (hx : g.cell = point L ℓ N)
    (hs : ∀ i, G.side i = size m ℓ N (L.level (source (q i).home)))
    {i : T} (ha : (({i} : Finset T) : Set T).Pairwise M.apart) :
    ((frames g h).slice {i} ha).after.card ≤ slots m d R := by
  refine (card_le_card ?_).trans (band_count g hm hx hs i d)
  intro x hx
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp hx
  rw [mem_singleton.mp hj] at hm
  obtain ⟨ht,hx⟩ := mem_filter.mp hm
  change L.level (source (q i).home)-d < L.level x at hx
  exact mem_filter.mpr ⟨ht,by omega⟩

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
