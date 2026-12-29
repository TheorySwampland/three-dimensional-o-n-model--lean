module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Cut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! At every grid spacing, the common parameter enlarges the panels
and reduces the closed tiles with a positive metric margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Set Metric
open Recovery.Plane.Footprint.Exterior.Grid (Cell inset mem_inset inset_anti)
open Recovery.Plane.Hole.Rectangle (coord)

def side (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)
def width (n : ℕ) (t : ℝ) : ℝ := (2+clip t) / ((n:ℝ)+1)
def padding (n : ℕ) (t : ℝ) : ℝ := (2-clip t) / (2*((n:ℝ)+1))

theorem side_pos (m : ℕ) : 0 < side m := by unfold side; positivity

theorem padding_pos (n : ℕ) (t : ℝ) : 0 < padding n t := by
  unfold padding
  exact div_pos (by linarith only [(clip_mem t).2]) (by positivity)

theorem padding_lt_width (n : ℕ) (t : ℝ) : padding n t < width n t := by
  unfold padding width
  rw [← div_div]
  exact div_lt_div_of_pos_right (by linarith only [(clip_mem t).1]) (by positivity)

theorem width_mono (n : ℕ) : Monotone (width n) := fun _ _ h =>
  div_le_div_of_nonneg_right (by linarith only [clip_mono h]) (by positivity)

theorem padding_anti (n : ℕ) : Antitone (padding n) := fun _ _ h =>
  div_le_div_of_nonneg_right (by linarith only [clip_mono h]) (by positivity)

theorem width_lt (n : ℕ) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    width n t < width n u :=
  div_lt_div_of_pos_right (by linarith only [clip_lt ht htu]) (by positivity)

theorem padding_lt (n : ℕ) {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    padding n u < padding n t :=
  div_lt_div_of_pos_right (by linarith only [clip_lt ht htu]) (by positivity)

theorem tile_anti (m n : ℕ) (s : Finset Cell) :
    Antitone (fun t => tiles (side m) (width n t) s) := by
  intro t u h z hz
  obtain ⟨p,hp,hz⟩ := mem_tiles.mp hz
  exact mem_tiles.mpr ⟨p,hp,inset_anti _ _ (width_mono n h) hz⟩

theorem panel_mono (m n : ℕ) (s : Finset Cell) :
    Monotone (fun t => panels (side m) (padding n t) s) := by
  intro t u h z hz
  obtain ⟨p,hp,hz⟩ := mem_panels.mp hz
  exact mem_panels.mpr ⟨p,hp,interior_mono (inset_anti _ _ (padding_anti n h)) hz⟩

theorem thickening_tiles {l v w e : ℝ} (he : e ≤ w-v) (s : Finset Cell) :
    thickening e (tiles l w s) ⊆ tiles l v s := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨p,hp,hy⟩ := mem_tiles.mp hy
  rw [dist_eq_norm] at hxy
  refine mem_tiles.mpr ⟨p,hp,mem_inset.mpr fun j => ?_⟩
  have hc : |coord x j - coord y j| < e := by
    fin_cases j
    · exact ((Complex.abs_re_le_norm (x-y)).trans_lt hxy)
    · exact ((Complex.abs_im_le_norm (x-y)).trans_lt hxy)
  have h₀ := (abs_lt.mp hc).1
  have h₁ := (abs_lt.mp hc).2
  have hy' := mem_inset.mp hy j
  exact ⟨by linarith only [h₀,hy'.1,he],by linarith only [h₁,hy'.2,he]⟩

theorem thickening_panels {l v w e : ℝ} (hvw : v < w) (he : e ≤ (w-v)/2) (s : Finset Cell) :
    thickening e (panels l w s) ⊆ panels l v s := by
  let mid := (v+w)/2
  refine (thickening_subset_of_subset e (panels_subset_tiles l w s)).trans ?_
  exact (thickening_tiles (v := mid) (by dsimp [mid]; linarith only [he]) s).trans
    (tiles_subset_panels (by dsimp [mid]; linarith only [hvw]) s)

theorem thickening_sdiff_subset {U U' V V' : Set ℂ} {e : ℝ}
    (hU : thickening e U ⊆ U') (hV : thickening e V' ⊆ V) :
    thickening e (U \ V) ⊆ U' \ V' := by
  intro z hz
  obtain ⟨y,hy,hzy⟩ := mem_thickening_iff.mp hz
  exact ⟨hU (mem_thickening_iff.mpr ⟨y,hy.1,hzy⟩),fun hzV =>
    hy.2 (hV (mem_thickening_iff.mpr ⟨z,hzV,by rwa [dist_comm]⟩))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
