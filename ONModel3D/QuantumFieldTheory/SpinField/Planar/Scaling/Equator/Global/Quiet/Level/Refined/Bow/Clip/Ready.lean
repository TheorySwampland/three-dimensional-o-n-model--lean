module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lower
import Mathlib.Tactic.Linarith

/-! Use the common register on every radial interval on which
the two trimmed sets advance strictly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Real Set
open Latitude (widths belt)
open Bow.Fan (Chart Sweep reach reach_nonneg)

variable {C β w l : ℝ} {g : Family} {X Y : Region} {t : ℝ × ℝ → ℝ}

theorem swell {g : Chart} {X Y : ℝ → Set ℂ} (h : Sweep 50000 β X Y g) (he : β ≤ w) :
    Sweep 50000 w X Y g := by
  have hi (r : ℝ) (x : ℂ) : 50000*β*reach (g.start r) (g.finish r) x ≤
      50000*w*reach (g.start r) (g.finish r) x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (reach_nonneg ..)
  refine ⟨h.left,h.right,h.center,h.start,h.finish,h.radius,h.nested,?_,?_⟩
  · intro r hr
    have hh := h.rim r hr
    exact ⟨hh.center,hh.size,hh.start,hh.finish,hh.proper,hh.first,hh.second,
      fun x hx => (hh.high x hx).trans (hi r x),fun x hx => (hh.low x hx).trans (hi r x)⟩
  exact fun _ hr _ hs x hx hh => h.later _ hr _ hs x hx
    (lt_of_le_of_lt (add_le_add le_rfl (hi _ x)) hh)

theorem All.ready (h : All C β w l g X Y) (hn : Labels t w g X Y) {θ : ℝ} (ht : θ ∈ belt) :
    Edge.Ready 50000 w (g θ) (sectionAt X θ) (sectionAt Y θ) θ t := by
  intro r hr
  have hz : (θ,r) ∈ Loop.patch := ⟨ht,hr⟩
  have ha := h.inter.aligned hn.2.2.1 _ hz
  have hb := h.union.aligned hn.2.2.2 _ hz
  rw [last_inter] at ha
  rw [last_union] at hb
  exact ⟨h.left.aligned hn.1 _ hz,h.right.aligned hn.2.1 _ hz,ha,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
