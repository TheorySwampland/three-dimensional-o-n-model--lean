module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Cell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A missing point is near a grid line. Away from the corners, its
small neighbourhood is covered by the retained cells and the same line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid

open Set
open Hole.Rectangle (coord)

variable {D : Set ℂ}

abbrev Line (g : Cover D) := g.cells × Fin 2 × Bool
abbrev Corner (g : Cover D) := g.cells × (Fin 2 → Bool)

def other (q : Fin 2) : Fin 2 := ![1,0] q

theorem other_ne (q : Fin 2) : other q ≠ q := by fin_cases q <;> decide

theorem eq_or_other (j q : Fin 2) : j = q ∨ j = other q := by
  fin_cases j <;> fin_cases q <;> decide

def edgeIndex (p : Cell) (q : Fin 2) (s : Bool) : ℤ := p q + if s then 1 else 0

def edge (l : ℝ) (p : Cell) (q : Fin 2) (s : Bool) : ℝ := (edgeIndex p q s : ℝ)*l

@[simp] theorem edge_false (l : ℝ) (p : Cell) (q : Fin 2) :
    edge l p q false = lower l p q := by simp [edge,edgeIndex,lower]

@[simp] theorem edge_true (l : ℝ) (p : Cell) (q : Fin 2) :
    edge l p q true = lower l p q+l := by simp [edge,edgeIndex,lower,add_mul]

def line (g : Cover D) (w d : ℝ) (i : Line g) : Set ℂ :=
  {z | z ∈ D \ patch g w ∧ z ∈ inset g.side i.1.val 0 ∧
    |coord z i.2.1-edge g.side i.1.val i.2.1 i.2.2| ≤ w ∧
    lower g.side i.1.val (other i.2.1)+2*d ≤ coord z (other i.2.1) ∧
    coord z (other i.2.1) ≤ lower g.side i.1.val (other i.2.1)+g.side-2*d}

def corner (g : Cover D) (w d : ℝ) (i : Corner g) : Set ℂ :=
  {z | z ∈ D \ patch g w ∧ ∀ j, |coord z j-edge g.side i.1.val j (i.2 j)| ≤ 2*d}

private theorem near_edge {l x c w : ℝ} (hx : c ≤ x ∧ x ≤ c+l)
    (hn : ¬ (c+w ≤ x ∧ x ≤ c+l-w)) :
    |x-c| ≤ w ∨ |x-(c+l)| ≤ w := by
  rcases not_and_or.mp hn with h | h
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith only [lt_of_not_ge h]
  · right
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith only [lt_of_not_ge h]

private theorem edge_exists {l w : ℝ} {p : Cell} {z : ℂ} {q : Fin 2}
    (hp : z ∈ inset l p 0)
    (hn : ¬ (lower l p q+w ≤ coord z q ∧ coord z q ≤ lower l p q+l-w)) :
    ∃ s, |coord z q-edge l p q s| ≤ w := by
  rcases near_edge (by simpa only [add_zero,sub_zero] using mem_inset.mp hp q) hn with h | h
  · exact ⟨false,by simpa only [edge_false] using h⟩
  · exact ⟨true,by simpa only [edge_true] using h⟩

theorem missing_piece (g : Cover D) {w d : ℝ} (hw : w ≤ 2*d) {z : ℂ}
    (hz : z ∈ D \ patch g w) :
    (∃ i : Line g, z ∈ line g w d i) ∨ ∃ i : Corner g, z ∈ corner g w d i := by
  have hp := tile_mem g.side_pos z
  let p : g.cells := ⟨tile g.side z, (g.selected _).mpr
    ⟨z,hp,Metric.mem_thickening_iff.mpr ⟨z,hz.1,by simpa using g.side_pos⟩⟩⟩
  have hn : z ∉ inset g.side p.val w :=
    fun h => hz.2 (Set.mem_iUnion.mpr ⟨p,h⟩)
  obtain ⟨q,hq⟩ := not_forall.mp fun h => hn (mem_inset.mpr h)
  obtain ⟨s,hs⟩ := edge_exists hp hq
  by_cases hm : lower g.side p.val (other q)+2*d ≤ coord z (other q) ∧
      coord z (other q) ≤ lower g.side p.val (other q)+g.side-2*d
  · exact Or.inl ⟨(p,q,s),hz,hp,hs,hm⟩
  obtain ⟨t,ht⟩ := edge_exists hp hm
  refine Or.inr ⟨(p,fun j => if j = q then s else t),hz,?_⟩
  intro j
  rcases eq_or_other j q with rfl | rfl
  · simpa only [p,ite_eq_left rfl,ite_true] using hs.trans hw
  · simpa only [ite_eq_right (other_ne q)] using ht

private theorem dist_of_coords {x y : ℂ} {d : ℝ}
    (h : ∀ j, |coord x j-coord y j| ≤ d) : dist x y ≤ 2*d := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have h₀ : |x.re-y.re| ≤ d := h 0
  have h₁ : |x.im-y.im| ≤ d := h 1
  linarith only [h₀,h₁]

/-- A neighbour of a line piece is either retained or in the same
line band. The cell on each side is selected by the original region. -/
theorem line_near (g : Cover D) {w d b : ℝ} (hw : 0 ≤ w)
    (hwd : w ≤ d) (hwb : w ≤ b) (hd : 4*d < g.side)
    {i : Line g} {x y : ℂ} (hy : y ∈ line g w d i)
    (hxy : ∀ j, |coord x j-coord y j| ≤ d) :
    x ∈ patch g w ∨ |coord x i.2.1-edge g.side i.1.val i.2.1 i.2.2| ≤ b := by
  let q := i.2.1
  let c := edge g.side i.1.val q i.2.2
  let k := edgeIndex i.1.val q i.2.2
  have hc : c = (k:ℝ)*g.side := rfl
  have hxD : x ∈ Metric.thickening g.side D := by
    refine Metric.mem_thickening_iff.mpr ⟨y,hy.1.1,(dist_of_coords hxy).trans_lt ?_⟩
    linarith only [hd,hw,hwd]
  have hxmid : lower g.side i.1.val (other q)+w ≤ coord x (other q) ∧
      coord x (other q) ≤ lower g.side i.1.val (other q)+g.side-w := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hxy (other q))
    exact ⟨by linarith only [hl,hy.2.2.2.1,hwd],
      by linarith only [hr,hy.2.2.2.2,hwd]⟩
  have hxline : |coord x q-c| ≤ d+w := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hxy q)
    have he : |coord y q-c| ≤ w := hy.2.2.1
    obtain ⟨hyl,hyr⟩ := abs_le.mp he
    exact abs_le.mpr ⟨by linarith only [hl,hyl],by linarith only [hr,hyr]⟩
  have hin (j : ℤ) (hj : (j:ℝ)*g.side+w ≤ coord x q ∧
        coord x q ≤ (j:ℝ)*g.side+g.side-w) : x ∈ patch g w := by
    let p := Function.update i.1.val q j
    have hp : x ∈ inset g.side p w := by
      refine mem_inset.mpr fun r => ?_
      rcases eq_or_other r q with rfl | rfl
      · simpa only [lower,p,Function.update_self] using hj
      · simpa only [lower,p,Function.update_of_ne (other_ne q)] using hxmid
    have hs : p ∈ g.cells := (g.selected p).mpr ⟨x,inset_anti _ _ hw hp,hxD⟩
    exact Set.mem_iUnion.mpr ⟨⟨p,hs⟩,hp⟩
  by_cases h : |coord x q-c| ≤ b
  · exact Or.inr h
  left
  obtain ⟨hxl,hxr⟩ := abs_le.mp hxline
  rcases lt_abs.mp (lt_of_not_ge h) with h | h
  · apply hin k
    exact ⟨by linarith only [h,hwb,hc],by linarith only [hxr,hc,hd,hw,hwd]⟩
  · apply hin (k-1)
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← hc]
    exact ⟨by linarith only [hxl,hd,hw,hwd],by linarith only [h,hwb]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid
end
