module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Cut.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fine grid covers and the coordinate lines along which shrinking the cells loses points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid

open Filter Metric Set
open scoped Topology
open Recovery.Plane.Hole.Rectangle (coord)
open Recovery.Plane.Footprint.Exterior.Grid
  (Cell Cover lower inset tile tile_mem mem_inset patch patch_subset dist_inset)

def centers (l : ℝ) (s : Finset Cell) (q : Fin 2) : Finset ℝ := by
  classical
  exact s.image (fun p => lower l p q) ∪ s.image (fun p => lower l p q+l)

theorem missing_center {E : Set ℂ} (g : Cover E) {w : ℝ} {z : ℂ}
    (hz : z ∈ E \ tiles g.side w g.cells) :
    ∃ q : Fin 2, ∃ c ∈ centers g.side g.cells q, |coord z q-c| ≤ w := by
  classical
  let p := tile g.side z
  have hzero : z ∈ inset g.side p 0 := tile_mem g.side_pos z
  have hp : p ∈ g.cells := (g.selected p).mpr
    ⟨z,hzero,Metric.mem_thickening_iff.mpr ⟨z,hz.1,by simpa using g.side_pos⟩⟩
  have hmiss : z ∉ inset g.side p w := fun h => hz.2 (mem_tiles.mpr ⟨p,hp,h⟩)
  obtain ⟨q,hq⟩ := not_forall.mp (fun h => hmiss (mem_inset.mpr h))
  have hzero' := mem_inset.mp hzero q
  simp only [add_zero,sub_zero] at hzero'
  rcases not_and_or.mp hq with hlo | hhi
  · refine ⟨q,lower g.side p q,?_,?_⟩
    · exact Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hp))
    · rw [abs_of_nonneg (sub_nonneg.mpr hzero'.1)]
      linarith only [lt_of_not_ge hlo]
  · refine ⟨q,lower g.side p q+g.side,?_,?_⟩
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hp))
    · rw [abs_of_nonpos (sub_nonpos.mpr hzero'.2)]
      linarith only [lt_of_not_ge hhi]

theorem choose_grid {B B' D : Set ℂ} (hB' : IsClosed B') (hB'bd : Bornology.IsBounded B')
    (hsub : B' ⊆ interior B) (hne : B'.Nonempty) (hBD : B ⊆ D) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop,
      let l := Recovery.Plane.Local.width m
      let g := Cover.ofBounded hB'bd l (Recovery.Plane.Local.width_pos m)
      (∀ p ∈ g.cells, inset l p 0 ⊆ B ∧
        ∀ x ∈ inset l p 0, ∀ y ∈ inset l p 0, dist x y < d) ∧
      tiles l 0 g.cells ⊆ B ∧ tiles l 0 g.cells ⊆ D ∧ 2 ≤ g.cells.card ∧
      ∀ {w : ℝ}, 0 < w → ∀ z ∈ B' \ tiles l w g.cells,
        ∃ q : Fin 2, ∃ c ∈ centers l g.cells q, |coord z q-c| ≤ w := by
  have hK : IsCompact B' := isCompact_iff_isClosed_bounded.mpr ⟨hB',hB'bd⟩
  obtain ⟨η,hη,hthick⟩ := hK.exists_thickening_subset_open isOpen_interior hsub
  filter_upwards [
    Recovery.Plane.Local.width_tendsto.eventually_lt_const (div_pos hη (by positivity : (0:ℝ)<3)),
    Recovery.Plane.Local.width_tendsto.eventually_lt_const (half_pos hd)] with m hm hd'
  let l := Recovery.Plane.Local.width m
  let g := Cover.ofBounded hB'bd l (Recovery.Plane.Local.width_pos m)
  have hpatch : patch g 0 ⊆ B :=
    patch_subset g (by change 3*l ≤ η; linarith only [hm]) le_rfl (hthick.trans interior_subset)
  have ht : tiles l 0 g.cells ⊆ B := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_tiles.mp hz
    exact hpatch (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hz⟩)
  refine ⟨?_,ht,ht.trans hBD,two_le_card g hne,fun {_} _ _ hz => missing_center g hz⟩
  intro p hp
  exact ⟨fun _ hx => ht (mem_tiles.mpr ⟨p,hp,hx⟩),fun _ hx _ hy =>
    (dist_inset le_rfl hx hy).trans_lt (by linarith only [hd'])⟩

namespace Parameter

theorem width_pos (n : ℕ) (u : ℝ) : 0 < width n u :=
  (padding_pos n u).trans (padding_lt_width n u)

theorem widths_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, 0 < padding n u ∧ padding n u < width n u ∧ width n u < δ := by
  filter_upwards [Recovery.Plane.Local.width_tendsto.eventually_lt_const
    (div_pos hδ (by positivity : (0:ℝ)<3))] with n hn u
  have hle : width n u ≤ 3*Recovery.Plane.Local.width n := by
    dsimp only [width,Recovery.Plane.Local.width]
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [(clip_mem u).2]) (by positivity)
  exact ⟨padding_pos n u,padding_lt_width n u,hle.trans_lt (by linarith only [hn])⟩

theorem width_tendsto (u : ℝ) : Tendsto (fun n => width n u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [widths_small hε] with n hn
  simpa only [Real.dist_eq,sub_zero,abs_of_pos (width_pos n u)] using (hn u).2.2

end Parameter
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid
end
