module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Piece
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite grids selected by a fixed neighbourhood of a bounded region,
with small mutually separated inset rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid

open Finset Set
open Hole.Rectangle (coord shift mem_rectangle_coord LineSeparated)

abbrev Cell := Fin 2 → ℤ

def lower (l : ℝ) (p : Cell) (q : Fin 2) : ℝ := (p q : ℝ)*l

def lo (l : ℝ) (p : Cell) : ℂ := ⟨lower l p 0, lower l p 1⟩

def hi (l : ℝ) (p : Cell) : ℂ := ⟨lower l p 0+l, lower l p 1+l⟩

def inset (l : ℝ) (p : Cell) (w : ℝ) : Set ℂ :=
  Local.rectangle (shift (lo l p) w) (shift (hi l p) (-w))

def tile (l : ℝ) (z : ℂ) : Cell := fun q => ⌊coord z q/l⌋

theorem mem_inset {l w : ℝ} {p : Cell} {z : ℂ} :
    z ∈ inset l p w ↔ ∀ q,
      lower l p q+w ≤ coord z q ∧ coord z q ≤ lower l p q+l-w := by
  have e₁ (q : Fin 2) : coord (lo l p) q = lower l p q := by fin_cases q <;> rfl
  have e₂ (q : Fin 2) : coord (hi l p) q = lower l p q+l := by fin_cases q <;> rfl
  rw [inset, mem_rectangle_coord]
  simp only [Hole.Rectangle.coord_shift, e₁,e₂, sub_eq_add_neg]

theorem tile_mem {l : ℝ} (hl : 0 < l) (z : ℂ) : z ∈ inset l (tile l z) 0 := by
  apply mem_inset.mpr
  intro q
  have hlo := (le_div_iff₀ hl).mp (Int.floor_le (coord z q/l))
  have hhi := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (coord z q/l))
  dsimp only [lower,tile]
  constructor <;> linarith only [hlo,hhi]

theorem inset_anti (l : ℝ) (p : Cell) : Antitone (inset l p) := by
  intro w w' h z hz
  refine mem_inset.mpr fun j => ?_
  obtain ⟨hl,hu⟩ := mem_inset.mp hz j
  exact ⟨by linarith only [hl,h],by linarith only [hu,h]⟩

theorem dist_inset {l w : ℝ} {p : Cell} {x y : ℂ} (hw : 0 ≤ w)
    (hx : x ∈ inset l p w) (hy : y ∈ inset l p w) : dist x y ≤ 2*l := by
  have h (j : Fin 2) : |coord x j - coord y j| ≤ l := by
    obtain ⟨hxl,hxu⟩ := mem_inset.mp hx j
    obtain ⟨hyl,hyu⟩ := mem_inset.mp hy j
    exact abs_le.mpr ⟨by linarith only [hxl,hyu,hw],by linarith only [hyl,hxu,hw]⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have hx' : |x.re-y.re| ≤ l := h 0
  have hy' : |x.im-y.im| ≤ l := h 1
  linarith only [hx',hy']

structure Cover (D : Set ℂ) where
  side : ℝ
  side_pos : 0 < side
  cells : Finset Cell
  selected : ∀ p, p ∈ cells ↔
    ∃ z ∈ inset side p 0, z ∈ Metric.thickening side D

theorem finite_candidates {D : Set ℂ} (hD : Bornology.IsBounded D)
    {l : ℝ} (hl : 0 < l) :
    {p : Cell | ∃ z ∈ inset l p 0, z ∈ Metric.thickening l D}.Finite := by
  classical
  obtain ⟨R,hR⟩ := hD.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_ge ((R+2*l)/l)
  let big : Finset Cell := Fintype.piFinset fun _ => Finset.Icc (-(N:ℤ)) (N:ℤ)
  refine big.finite_toSet.subset fun p hp => ?_
  obtain ⟨z,hp,hz⟩ := hp
  obtain ⟨y,hy,hzy⟩ := Metric.mem_thickening_iff.mp hz
  have hzn : ‖z‖ ≤ R+l := by
    rw [dist_eq_norm] at hzy
    linarith only [norm_sub_norm_le z y, hR y hy, hzy]
  have hb (q : Fin 2) : |coord z q| ≤ R+l := by
    fin_cases q
    · exact (Complex.abs_re_le_norm _).trans hzn
    · exact (Complex.abs_im_le_norm _).trans hzn
  refine Fintype.mem_piFinset.mpr fun q => Finset.mem_Icc.mpr ?_
  have hN' := (div_le_iff₀ hl).mp hN
  obtain ⟨h₁,h₂⟩ := mem_inset.mp hp q
  obtain ⟨hzl,hzu⟩ := abs_le.mp (hb q)
  dsimp only [lower] at h₁ h₂
  have hlow : -(N:ℝ) ≤ p q := by
    refine le_of_mul_le_mul_right ?_ hl
    linarith only [hN',h₂,hzl]
  have hhigh : (p q:ℝ) ≤ N := by
    refine le_of_mul_le_mul_right ?_ hl
    linarith only [hN',h₁,hzu,hl]
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

def Cover.ofBounded {D : Set ℂ} (hD : Bornology.IsBounded D) (l : ℝ) (hl : 0 < l) :
    Cover D where
  side := l
  side_pos := hl
  cells := (finite_candidates hD hl).toFinset
  selected _ := Set.Finite.mem_toFinset _

variable {D V : Set ℂ}

def piece (g : Cover D) (w : ℝ) (p : g.cells) : Set ℂ := inset g.side p.val w

def patch (g : Cover D) (w : ℝ) : Set ℂ := ⋃ p : g.cells, piece g w p

theorem patch_anti (g : Cover D) : Antitone (patch g) := by
  intro w w' hw x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨p,inset_anti _ _ hw hp⟩

theorem patch_subset (g : Cover D) {η w : ℝ} (hη : 3*g.side ≤ η) (hw : 0 ≤ w)
    (hV : Metric.thickening η D ⊆ V) : patch g w ⊆ V := by
  intro x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
  obtain ⟨z,hz,hD⟩ := (g.selected p).mp p.property
  obtain ⟨y,hy,hzy⟩ := Metric.mem_thickening_iff.mp hD
  have hxz := dist_inset (w := 0) le_rfl (inset_anti _ _ hw hp) hz
  apply hV
  exact Metric.mem_thickening_iff.mpr ⟨y,hy,
    (dist_triangle x z y).trans_lt (by linarith only [hxz,hzy,hη])⟩

theorem piece_dist (g : Cover D) {δ w : ℝ} (hδ : 2*g.side < δ) (hw : 0 ≤ w)
    (p : g.cells) {x y : ℂ} (hx : x ∈ piece g w p) (hy : y ∈ piece g w p) :
    dist x y < δ := (dist_inset hw hx hy).trans_lt hδ

theorem piece_line (g : Cover D) {w : ℝ} (hw : 0 < w)
    {p q : g.cells} (hpq : p ≠ q) : LineSeparated (piece g w p) (piece g w q) := by
  have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne hj with h | h
  · have hcast : (p.val j:ℝ)+1 ≤ (q.val j:ℝ) := by
      exact_mod_cast (show p.val j+1 ≤ q.val j by omega)
    have hgap : lower g.side p j + g.side ≤ lower g.side q j := by
      simpa only [lower,add_mul,one_mul] using mul_le_mul_of_nonneg_right hcast g.side_pos.le
    refine ⟨j,lower g.side q j, Or.inl ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
    · linarith only [(mem_inset.mp hx j).2, hgap, hw]
    · linarith only [(mem_inset.mp hy j).1, hw]
  · have hcast : (q.val j:ℝ)+1 ≤ (p.val j:ℝ) := by
      exact_mod_cast (show q.val j+1 ≤ p.val j by omega)
    have hgap : lower g.side q j + g.side ≤ lower g.side p j := by
      simpa only [lower,add_mul,one_mul] using mul_le_mul_of_nonneg_right hcast g.side_pos.le
    refine ⟨j,lower g.side p j, Or.inr ⟨fun y hy => ?_, fun x hx => ?_⟩⟩
    · linarith only [(mem_inset.mp hy j).2, hgap, hw]
    · linarith only [(mem_inset.mp hx j).1, hw]

theorem exists_small (hD : Bornology.IsBounded D) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ g : Cover D, 3*g.side ≤ η ∧ 2*g.side < δ := by
  let t := min η δ / 4
  have ht : 0 < t := div_pos (lt_min hη hδ) (by positivity)
  refine ⟨Cover.ofBounded hD t ht, ?_⟩
  change 3*t ≤ η ∧ 2*t < δ
  dsimp only [t]
  exact ⟨by linarith only [min_le_left η δ,hη],by linarith only [min_le_right η δ,hδ]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid
end
