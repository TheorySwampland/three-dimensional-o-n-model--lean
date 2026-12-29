module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Cell
public import UniqueCFT.Entropy.SweepSample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A finite family of closed inset tiles and its union of open panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid

open Recovery.Plane.Footprint.Exterior.Grid (Cell lower inset mem_inset)
open Recovery.Plane.Hole.Rectangle (coord)
open Recovery.Plane.Local (rectangle)
open UniqueCFT.Entropy Set

def tiles (l w : ℝ) (s : Finset Cell) : Set ℂ := ⋃ p ∈ s, inset l p w

def panels (l w : ℝ) (s : Finset Cell) : Set ℂ := ⋃ p ∈ s, interior (inset l p w)

theorem mem_tiles {l w : ℝ} {s : Finset Cell} {z : ℂ} :
    z ∈ tiles l w s ↔ ∃ p ∈ s, z ∈ inset l p w := by simp only [tiles,mem_iUnion,exists_prop]

theorem mem_panels {l w : ℝ} {s : Finset Cell} {z : ℂ} :
    z ∈ panels l w s ↔ ∃ p ∈ s, z ∈ interior (inset l p w) := by simp only [panels,mem_iUnion,exists_prop]

private theorem rectangle_compact (a b : ℂ) : IsCompact (rectangle a b) := by
  let e := Complex.equivRealProdCLM
  have he : rectangle a b = e ⁻¹' Icc (a.re,a.im) (b.re,b.im) := by
    ext z
    change (a.re ≤ z.re ∧ z.re ≤ b.re) ∧ (a.im ≤ z.im ∧ z.im ≤ b.im) ↔
      (a.re ≤ z.re ∧ a.im ≤ z.im) ∧ (z.re ≤ b.re ∧ z.im ≤ b.im)
    tauto
  rw [he]
  exact e.toHomeomorph.isCompact_preimage.mpr isCompact_Icc

theorem tiles_compact (l w : ℝ) (s : Finset Cell) : IsCompact (tiles l w s) :=
  s.isCompact_biUnion fun _ _ => rectangle_compact _ _

theorem tiles_closed (l w : ℝ) (s : Finset Cell) : IsClosed (tiles l w s) :=
  (tiles_compact l w s).isClosed

theorem panels_open (l w : ℝ) (s : Finset Cell) : IsOpen (panels l w s) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior

theorem tiles_mono (l w : ℝ) {s t : Finset Cell} (h : s ⊆ t) : tiles l w s ⊆ tiles l w t := by
  intro z hz
  obtain ⟨p,hp,hi⟩ := mem_tiles.mp hz
  exact mem_tiles.mpr ⟨p,h hp,hi⟩

theorem panels_mono (l w : ℝ) {s t : Finset Cell} (h : s ⊆ t) : panels l w s ⊆ panels l w t := by
  intro z hz
  obtain ⟨p,hp,hi⟩ := mem_panels.mp hz
  exact mem_panels.mpr ⟨p,h hp,hi⟩

theorem panels_subset_tiles (l w : ℝ) (s : Finset Cell) : panels l w s ⊆ tiles l w s := by
  intro z hz
  obtain ⟨p,hp,hi⟩ := mem_panels.mp hz
  exact mem_tiles.mpr ⟨p,hp,interior_subset hi⟩

theorem tiles_window (l w : ℝ) (s : Finset Cell) : Sweep.Window (tiles l w s) :=
  ⟨(tiles_closed l w s).measurableSet,(tiles_compact l w s).isBounded⟩

theorem panels_window (l w : ℝ) (s : Finset Cell) : Sweep.Window (panels l w s) :=
  ⟨(panels_open l w s).measurableSet,(tiles_window l w s).bounded.subset (panels_subset_tiles l w s)⟩

@[simp] theorem tiles_empty (l w : ℝ) : tiles l w ∅ = ∅ := by ext z; simp [mem_tiles]

@[simp] theorem panels_empty (l w : ℝ) : panels l w ∅ = ∅ := by ext z; simp [mem_panels]

@[simp] theorem tiles_singleton (l w : ℝ) (p : Cell) : tiles l w {p} = inset l p w := by
  ext z
  simp [mem_tiles]

@[simp] theorem panels_singleton (l w : ℝ) (p : Cell) :
    panels l w {p} = interior (inset l p w) := by
  ext z
  simp [mem_panels]

private theorem cells_union (F : Cell → Set ℂ) (s t : Finset Cell) :
    (⋃ p ∈ s ∪ t, F p) = (⋃ p ∈ s, F p) ∪ (⋃ p ∈ t, F p) := by
  ext z
  simp only [mem_iUnion,Finset.mem_union,mem_union]
  constructor
  · rintro ⟨p,hp|hp,hz⟩
    · exact Or.inl ⟨p,hp,hz⟩
    · exact Or.inr ⟨p,hp,hz⟩
  · rintro (⟨p,hp,hz⟩|⟨p,hp,hz⟩)
    · exact ⟨p,Or.inl hp,hz⟩
    · exact ⟨p,Or.inr hp,hz⟩

theorem tiles_union (l w : ℝ) (s t : Finset Cell) :
    tiles l w (s ∪ t) = tiles l w s ∪ tiles l w t :=
  cells_union _ s t

theorem panels_union (l w : ℝ) (s t : Finset Cell) :
    panels l w (s ∪ t) = panels l w s ∪ panels l w t :=
  cells_union _ s t

theorem lower_succ_le {l : ℝ} (hl : 0 ≤ l) {p q : Cell} {j : Fin 2} (h : p j < q j) :
    lower l p j+l ≤ lower l q j := by
  have hc : (p j:ℝ)+1 ≤ (q j:ℝ) := by
    exact_mod_cast (show p j+1 ≤ q j by omega)
  simpa only [lower,add_mul,one_mul] using mul_le_mul_of_nonneg_right hc hl

theorem inset_disjoint {l w : ℝ} (hw : 0 < w) {p q : Cell} (h : p ≠ q) :
    Disjoint (inset l p w) (inset l q w) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [Set.disjoint_left]
  intro z hp hq
  obtain ⟨hpl,hpu⟩ := mem_inset.mp hp j
  obtain ⟨hql,hqu⟩ := mem_inset.mp hq j
  have hl : 0 ≤ l := by linarith only [hpl,hpu,hw]
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · linarith only [hpu,hql,lower_succ_le hl hlt,hw]
  · linarith only [hqu,hpl,lower_succ_le hl hlt,hw]

theorem tiles_disjoint {l w : ℝ} (hw : 0 < w) {s t : Finset Cell} (hd : Disjoint s t) :
    Disjoint (tiles l w s) (tiles l w t) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨p,hp,hz⟩ := mem_tiles.mp hz
  obtain ⟨q,hq,hz'⟩ := mem_tiles.mp hz'
  have hne : p ≠ q := fun he => Finset.disjoint_left.mp hd (he ▸ hp) hq
  exact Set.disjoint_left.mp (inset_disjoint hw hne) hz hz'

theorem closure_panels_subset_tiles (l w : ℝ) (s : Finset Cell) :
    closure (panels l w s) ⊆ tiles l w s :=
  closure_minimal (panels_subset_tiles l w s) (tiles_closed l w s)

private theorem inset_subset_interior {l v w : ℝ} (hvw : v < w) (p : Cell) :
    inset l p w ⊆ interior (inset l p v) := by
  let O : Set ℂ :=
    (Complex.re ⁻¹' Ioo (lower l p 0+v) (lower l p 0+l-v)) ∩
      (Complex.im ⁻¹' Ioo (lower l p 1+v) (lower l p 1+l-v))
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hi : O ⊆ inset l p v := by
    intro z hz
    apply mem_inset.mpr
    intro j
    fin_cases j
    · exact ⟨hz.1.1.le,hz.1.2.le⟩
    · exact ⟨hz.2.1.le,hz.2.2.le⟩
  intro z hz
  apply interior_maximal hi hO
  have h (j : Fin 2) : lower l p j+v < coord z j ∧ coord z j < lower l p j+l-v := by
    obtain ⟨hlo,hhi⟩ := mem_inset.mp hz j
    exact ⟨by linarith only [hlo,hvw],by linarith only [hhi,hvw]⟩
  exact ⟨h 0,h 1⟩

theorem tiles_subset_panels {l v w : ℝ} (hvw : v < w) (s : Finset Cell) :
    tiles l w s ⊆ panels l v s := by
  intro z hz
  obtain ⟨p,hp,hi⟩ := mem_tiles.mp hz
  exact mem_panels.mpr ⟨p,hp,inset_subset_interior hvw p hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid
end
