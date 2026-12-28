module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Flow
import Mathlib.Tactic.Linarith

/-! A path spending time in a window with bounded time per cell
must hit many different cells. Only time in the forbidden strip
is discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory Finset
open NonGaussian.Bridge NonGaussian.Bridge.Occupation
open NonGaussian.Relative (Clock clock)

variable {Ω : Type} [MeasurableSpace Ω] {U V : Finset Site} {A B L : ℝ}

def tile (V : Finset Site) (cell : Site → Site) (z : Site) : Finset Site :=
  V.filter (fun i => cell i = z)

theorem spent_mono (F : Clock Ω) (h : Ω) (hv : V ⊆ U) : F.spent V h ≤ F.spent U h :=
  sum_le_sum_of_subset_of_nonneg hv (fun i _ _ => (F.bound i h).1)

theorem spent_cells (F : Clock Ω) (h : Ω) (V : Finset Site) (cell : Site → Site)
    {D : Finset Site} (hd : ∀ i ∈ V, F.w i h ≠ 0 → cell i ∈ D)
    (hb : ∀ z ∈ D, F.spent (tile V cell z) h ≤ B) :
    F.spent V h ≤ D.card * B := by
  let W := V.filter (fun i => cell i ∈ D)
  have hw : ∀ i ∈ W, cell i ∈ D := fun i hi => (mem_filter.mp hi).2
  have he : F.spent W h = F.spent V h := by
    refine sum_subset (filter_subset _ _) fun i hi hn => ?_
    by_contra hc
    exact hn (mem_filter.mpr ⟨hi,hd i hi hc⟩)
  rw [← he,Clock.spent,← sum_fiberwise_of_maps_to hw]
  refine (sum_le_sum fun z hz => le_trans ?_ (hb z hz)).trans_eq ?_
  · exact spent_mono F h (filter_subset_filter _ (filter_subset _ _))
  rw [sum_const,nsmul_eq_mul]

theorem count_of_time (F : Clock Ω) (h : Ω) (cell : Site → Site)
    {D : Finset Site} (hv : V ⊆ U) (hd : ∀ i ∈ V, F.w i h ≠ 0 → cell i ∈ D)
    (hu : A ≤ F.spent U h) (he : F.spent (U \ V) h ≤ A/2)
    (hb : ∀ z ∈ D, F.spent (tile V cell z) h ≤ B)
    (hp : 0 < B) (hl : L * (2*B) ≤ A) : L ≤ D.card := by
  have hs : F.spent (U \ V) h + F.spent V h = F.spent U h := sum_sdiff hv
  have ht := spent_cells F h V cell hd hb
  apply le_of_mul_le_mul_right _ hp
  linarith only [hs,ht,hu,he,hl]

variable {Λ : Finset Site} {f : Site → ↥Λ}

def cells (V : Finset Site) (cell : Site → Site) (s : Finset ↥Λ) : Finset Site :=
  (s.filter fun i => i.val ∈ V).image fun i => cell i.val

theorem cells_subset (V : Finset Site) (cell : Site → Site) (s : Finset ↥Λ) :
    cells V cell s ⊆ V.image cell := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem cell (mem_filter.mp hi).2

theorem spent_support (cell : Site → Site) (h : History ↥Λ)
    (hf : ∀ z ∈ V, (f z).val = z) (i : Site) (hi : i ∈ V)
    (ht : (clock f).w i h ≠ 0) : cell i ∈ cells V cell (visited (h 0)) := by
  have hm : f i ∈ visited (h 0) := by
    rw [mem_visited]
    by_contra! hh
    have hs := sub_nonpos.mpr hh
    apply ht
    exact max_eq_left (le_trans (min_le_right ..) hs)
  exact mem_image.mpr ⟨f i,mem_filter.mpr ⟨hm,by rwa [hf i hi]⟩,congrArg cell (hf i hi)⟩

/-- The cell cap is checked on the whole deterministic list of candidates.
The lower bound counts a cell only once, including on paths with returns. -/
theorem visited_count (cell : Site → Site) (h : History ↥Λ)
    (hv : V ⊆ U) (hf : ∀ z ∈ V, (f z).val = z)
    (hu : A ≤ (clock f).spent U h) (he : (clock f).spent (U \ V) h ≤ A/2)
    (hb : ∀ z ∈ V.image cell, (clock f).spent (tile V cell z) h ≤ B)
    (hp : 0 < B) (hl : L * (2*B) ≤ A) :
    L ≤ (cells V cell (visited (h 0))).card :=
  count_of_time (clock f) h cell hv (spent_support cell h hf) hu he
    (fun z hz => hb z (cells_subset V cell _ hz)) hp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
end
