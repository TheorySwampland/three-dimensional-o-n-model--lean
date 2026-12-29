module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Port
import Mathlib.Tactic.Linarith

/-! A rectangular slit, with either the whole loop or any active subarcs in the conditioning data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Loop

open Set Rim

def depth (w h : ℝ) (z : ℂ) := max (|z.re|-w) (|z.im|-h)

theorem depth_le (w h : ℝ) (z y : ℂ) : depth w h z - depth w h y ≤ ‖z-y‖ := by
  rw [sub_le_iff_le_add,depth,depth]
  refine max_le ?_ ?_
  · have hr : |z.re-y.re| ≤ ‖z-y‖ := Complex.abs_re_le_norm (z-y)
    linarith only [abs_sub_abs_le_abs_sub z.re y.re,hr,le_max_left (|y.re|-w) (|y.im|-h)]
  have hi : |z.im-y.im| ≤ ‖z-y‖ := Complex.abs_im_le_norm (z-y)
  linarith only [abs_sub_abs_le_abs_sub z.im y.im,hi,le_max_right (|y.re|-w) (|y.im|-h)]

theorem abs_depth_sub_le (w h : ℝ) (z y : ℂ) : |depth w h z - depth w h y| ≤ ‖z-y‖ := by
  rw [abs_sub_le_iff]
  exact ⟨depth_le _ _ _ _,(depth_le _ _ _ _).trans_eq (norm_sub_rev y z)⟩

def W (q s w h : ℝ) (C : Set ℂ) : Set ℂ := {z ∈ C | |depth w h z| < gap q s/100}

def K (q s w h : ℝ) (C : Set ℂ) : Set ℂ := {z ∈ C | depth w h z ≤ -(gap q s/100)}

theorem subset_W (q s w h : ℝ) (C : Set ℂ) : W q s w h C ⊆ C := fun _ hz => hz.1

theorem subset_K (q s w h : ℝ) (C : Set ℂ) : K q s w h C ⊆ C \ W q s w h C :=
  fun _ hz => ⟨hz.1,fun he => (abs_lt.mp he.2).1.not_ge hz.2⟩

variable {q s w h R : ℝ} {A C T : Set ℂ}

theorem split (hq : 0 < q) (hu : q ≤ 1/8000) (hs : 0 < s)
    (ha : ∀ z ∈ A, depth w h z ≤ -(s/2)) (ht : ∀ z ∈ T, s/2 ≤ depth w h z) :
    Apart (gap q s/1000) (A ∪ K q s w h C) (T ∪ ((C \ W q s w h C) \ K q s w h C)) := by
  obtain ⟨hd,hb⟩ := Slit.cover_gap hq hu hs
  intro z hz y hy
  have hl : depth w h z ≤ -(gap q s/100) :=
    hz.elim (fun he => by linarith only [ha z he,hb,hs]) fun he => he.2
  have hr : gap q s/100 ≤ depth w h y := by
    rcases hy with hy|hy
    · linarith only [ht y hy,hb,hs]
    have he : -(gap q s/100) < depth w h y := lt_of_not_ge fun h => hy.2 ⟨hy.1.1,h⟩
    exact le_of_not_gt fun h => hy.1.2 ⟨hy.1.1,abs_lt.mpr ⟨he,h⟩⟩
  rw [norm_sub_rev]
  exact le_trans (by linarith only [hl,hr,hd]) (depth_le w h y z)

theorem guard (hq : 0 < q) (hu : q ≤ 1/8000) (hs : 0 < s)
    (ha : ∀ z ∈ A, depth w h z ≤ -(s/2)) (ht : ∀ z ∈ T, s/2 ≤ depth w h z) :
    Apart (gap q s/1000) (W q s w h C) (A ∪ T) := by
  obtain ⟨_,hb⟩ := Slit.cover_gap hq hu hs
  intro z hz y hy
  rcases hy with hy|hy
  · exact le_trans (by linarith only [(abs_lt.mp hz.2).1,ha y hy,hb,hs]) (depth_le w h z y)
  rw [norm_sub_rev]
  exact le_trans (by linarith only [(abs_lt.mp hz.2).2,ht y hy,hb,hs]) (depth_le w h y z)

theorem extent (hq : 0 < q) (hu : q ≤ 1/8000) (hs : 0 < s) (hw : s ≤ w) (hh : s ≤ h)
    (hwR : w ≤ R) (hhR : h ≤ R) (ha : ∀ z ∈ A, depth w h z ≤ -(s/2)) :
    ∀ z ∈ A ∪ K q s w h C ∪ W q s w h C, ‖z‖ ≤ 100*R := by
  obtain ⟨hd,hb⟩ := Slit.cover_gap hq hu hs
  intro z hz
  have he : depth w h z ≤ s := by
    rcases hz with (hz|hz)|hz
    · linarith only [ha z hz,hs]
    · linarith only [hz.2,hd,hs]
    linarith only [(abs_lt.mp hz.2).2,hb,hs]
  obtain ⟨he₁,he₂⟩ := max_le_iff.mp he
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (by linarith only [he₁.trans hw,he₂.trans hh,hwR,hhR,hs,hw])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Loop
end
