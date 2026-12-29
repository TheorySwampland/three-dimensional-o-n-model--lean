module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Cover
public import UniqueCFT.Geometry.Crown.Remote
public import UniqueCFT.Geometry.Crown.SweepScale

/-! Each retained piece lives near one of the two endpoints. The span for
a fixed clearance is linear in the number of polygon sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Crown.Layout
open Set

variable {g : Layout} {n : ℕ} {N b e : ℝ} {P Q : Set ℂ}

private theorem retained {i : Bool} {z : ℂ} (hz : z ∈ g.keep i ∪ g.guard i) :
    |(|z.re| - g.X)| ≤ 2*g.d ∧ |z.im| ≤ 2*g.d := by
  obtain ⟨hx,hy,hu⟩ := retained_location hz
  exact ⟨by linarith only [hx,g.d_pos],abs_le.mpr
    ⟨by linarith only [hy,g.d_pos],by linarith only [hu,g.d_pos]⟩⟩

private theorem localize (h : g.Track n N b e) (hs : g.Separated P Q)
    (hp : ∀ z ∈ P, |(|z.re| - g.X)| ≤ 2*g.d ∧ |z.im| ≤ 2*g.d) : Localized n P Q := by
  have hn : (0:ℝ) < n := (by norm_num : (0:ℝ) < 256).trans_le (cast_large h.large)
  have hn' := h.positive
  have he : 2*span n g.δ = 20*g.d := by
    rw [span,h.guard,h.width,UniqueCFT.Geometry.Crown.depth]
    field_simp
    ring
  refine ⟨g.δ,g.positive,fun j => (axis j g.X : ℂ),?_,fun z hz => (hs z hz).2⟩
  intro z hz
  obtain ⟨j,hj⟩ := axis_choice z.re
  refine ⟨j,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    ← axis_abs j (z.re-axis j g.X),axis_sub,axis_axis,hj,he]
  linarith only [(hp z hz).1,(hp z hz).2,g.d_pos]

theorem local_guard (h : g.Track n N b e) (i : Bool) :
    Localized n (g.guard i) (g.wing (!i) ∪ g.joint) :=
  localize h (g.guard_separated i) fun _ hz => retained (.inr hz)

theorem local_band (h : g.Track n N b e) (i j : Bool) :
    Localized n (g.band i j) (g.guard i ∪ g.wing i)ᶜ :=
  localize h (g.band_separated i j) fun _ hz => retained (.inl (g.band_keep i j hz))

theorem local_group (h : g.Track n N b e) :
    Localized n (g.group true) (g.group false) := by
  apply localize h g.group_separated
  rintro z ((hw|hd)|hw)
  · exact retained hw.1
  · obtain ⟨hx,hy,hz⟩ := disk_location hd
    exact ⟨by linarith only [hx,g.d_pos],abs_le.mpr ⟨by linarith only [hy],
      by linarith only [hz,g.d_pos]⟩⟩
  · exact retained hw.1

theorem broad (h : g.Track n N b e) (hp : ∀ z ∈ P, ‖z‖ ≤ 20*N)
    (hd : ∀ z ∈ P, ∀ w ∈ Q, g.d/100 ≤ dist z w) : Localized n P Q := by
  have hn : (0:ℝ) < n := (by norm_num : (0:ℝ) < 256).trans_le (cast_large h.large)
  have he : 2*span n (g.d/100) = 200*N := by
    rw [span,h.width,UniqueCFT.Geometry.Crown.depth]
    field_simp
    ring
  refine ⟨g.d/100,div_pos g.d_pos (by norm_num),fun _ => 0,?_,hd⟩
  exact fun z hz => ⟨false,by rw [sub_zero,he]; linarith only [hp z hz,h.positive]⟩

theorem local_opening (h : g.Track n N b e) : Localized n g.opening g.patchᶜ := by
  apply broad h
  · intro z hz
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hi : |z.im| ≤ 4*g.d :=
      abs_le.mpr ⟨by linarith only [hz.2.1],by linarith only [hz.2.2.1,g.d_pos]⟩
    linarith only [hz.1,hi,g.wide,h.size,h.positive]
  intro z hz w hw
  apply le_of_not_gt
  intro hd
  apply hw
  have hr := (abs_sub_abs_le_abs_sub w.re z.re).trans
    ((re_dist _ _).trans (dist_comm w z).le)
  have hi := abs_le.mp (im_dist z w)
  exact ⟨by linarith only [hr,hz.1,hd,g.d_pos],
    by linarith only [hi.2,hz.2.1,hd,g.d_pos],by linarith only [hi.1,hz.2.2.1,hd,g.d_pos]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
