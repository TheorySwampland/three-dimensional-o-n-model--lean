module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Ruler

/-! The pulled-back mesh preserves the three separated pencils and their radial spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius

open Metric Real Set
open scoped ComplexConjugate Topology Pointwise

variable {a b k r s t θ α : ℝ} {z w c d : ℂ}

open Latitude (belt widths)
open Section (Axis)
open Cell (envelope)

def pencil (a b : ℝ) : Pencil := fun c r => (center a b c r, size a b c r)

theorem axis_gap (hc : Axis c) (hd : Axis d) (hne : c ≠ d) : 6 ≤ dist c d := by
  rw [dist_eq_norm]
  have hr := Complex.abs_re_le_norm (c-d)
  have hi := Complex.abs_im_le_norm (c-d)
  rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    norm_num at hne <;> norm_num at hr hi ⊢ <;> linarith only [hr,hi]

theorem Small.rule (h : Small a b) (hu : t ∈ Ioo (1:ℝ) 2) :
    Ruler (envelope t) (map a b) (pencil a b) := by
  have ht {z : ℂ} (hz : z ∈ envelope t) : ‖z‖ ≤ 5 := by
    have hv := mem_ball_zero_iff.mp hz
    unfold Cell.chartRadius at hv
    linarith only [hv,hu.2]
  have hv {z : ℂ} (hz : z ∈ envelope t) : ‖z‖ ≤ 6 := (ht hz).trans (by norm_num)
  refine ⟨⟨fun z hz => (h.norm_le (ht hz)).trans (by linarith only [ht hz]),
    fun _ hz _ hw => (h.distortion (hv hz) (hv hw)).1,
    fun _ hz _ hw => (h.distortion (hv hz) (hv hw)).2⟩,?_,?_,?_,?_,?_⟩
  · intro c hc r hr
    ext z
    exact and_congr_right fun hz => h.pull (Section.axis_norm hc) hr (hv hz)
  · intro c hc r hr
    have hn := Section.axis_norm hc
    have hd := h.center_close hn hr
    rw [dist_eq_norm] at hd
    refine ⟨?_,(h.size_bound hn hr).2.trans (by linarith only [hr.2])⟩
    change ‖center a b c r‖ ≤ 24
    linarith only [norm_sub_norm_le (center a b c r) c,hd,hn]
  · intro c hc r hr
    change r ≤ 2*size a b c r
    linarith only [(h.size_bound (Section.axis_norm hc) hr).1,hr.1]
  · intro c hc d hd he r hr s hs
    rw [Prod.dist_eq]
    apply le_max_of_le_left
    change 1 ≤ dist (center a b c r) (center a b d s)
    linarith only [axis_gap hc hd he,h.center_close (Section.axis_norm hc) hr,
      h.center_close (Section.axis_norm hd) hs,dist_triangle c (center a b c r) d,
      dist_triangle (center a b c r) (center a b d s) d,dist_comm c (center a b c r)]
  intro c hc r hr s hs
  rw [Prod.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two)
  change |r-s| ≤ 2*dist (size a b c r) (size a b c s)
  rcases le_total r s with hrs|hsr
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hrs),dist_comm,Real.dist_eq]
    exact (h.spread (Section.axis_norm hc) hr hs hrs).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  rw [abs_of_nonneg (sub_nonneg.mpr hsr),Real.dist_eq]
  exact (h.spread (Section.axis_norm hc) hs hr hsr).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)

theorem rule (ht : θ ∈ belt) (hr : r ∈ widths) (ha : |α| ≤ 1/100000) :
    ∃ F, Ruler (envelope (Loop.Ratio.radius (θ,r))) (normal (Level.orbit (θ,r)) (Path.tip α)) F := by
  obtain ⟨a,b,h,he⟩ := normalize (size_orbit ht hr) ha
  rw [he]
  exact ⟨_,h.rule (ratio_mem (z := (θ,r)) ⟨ht,hr⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Mobius
end
