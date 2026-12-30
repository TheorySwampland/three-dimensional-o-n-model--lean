module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chamber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The central strip of half-width d w²/512 at the moving junction
is covered by the two-circle increment of duration d around that time.
This comparison takes place on the actual spherical regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Real Set
open scoped RealInnerProductSpace

variable (f : Frame) {p : ℝ × ℝ} {w t u d : ℝ}

def width (w d : ℝ) := d*w^2/512

theorem before (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small)
    (hu : u ∈ small) (htu : t ≤ u) (hd : d/2 ≤ u-t) :
    f.chamber p w t ⊆ (f.moved hp hw hu).lower (pair w u p) w (width w d) := by
  intro z hz
  have hk := f.chamber_mono hp hw ht hu htu hz
  rw [f.chamber_eq hp hw hu] at hk
  refine ⟨⟨f.shifted_disk hp hw hu hz.1,hk.2⟩,?_⟩
  by_cases he : w/8 < ‖stereo z - (f.moved hp hw hu).base‖
  · exact .inl he
  right
  have hc := f.central hp hw hu (z := z)
    ((le_of_not_gt he).trans (by linarith only [hw.1]))
  have h := f.progress hp hw ht hu htu (stereo_unit z) (le_of_lt hz.1)
    (div_nonneg hw.1 zero_le_two) (f.central_away hp.1 hw (by norm_num) hc)
    (f.central_away hp.2.1 hw (by norm_num) hc)
  have hz0 : 0 < f.travel p w t (stereo z) := hz.2
  have ha := lt_min (mul_pos two_pos hz0) (half_pos hz0)
  rw [f.travel_eq hp hw hu] at h
  obtain ⟨ha',hb'⟩ := pair_bounds hp hw hu
  refine (f.moved hp hw hu).depth_panel ha' hb' (stereo_unit z)
    (f.in_frame hp hw hu (le_of_lt hz.1)) ?_
  have hs := mul_le_mul_of_nonneg_right hd (sq_nonneg w)
  have hs' := mul_nonneg (sub_nonneg.mpr htu) (sq_nonneg w)
  unfold width
  exact lt_min (by linarith only [ha,h,hs,hs']) (by linarith only [ha,h,hs,hs'])

theorem after (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small)
    (hu : u ∈ small) (htu : t ≤ u) (hd : d/2 ≤ u-t) :
    (f.moved hp hw ht).upper (pair w t p) w (width w d) ∩ f.disk w ⊆ f.chamber p w u := by
  intro z hz
  rcases hz.1.2 with he|he
  · refine f.chamber_mono hp hw ht hu htu ?_
    rw [f.chamber_eq hp hw ht]
    exact ⟨hz.2,he⟩
  have hc := f.central hp hw ht (z := z) (le_of_lt he.1)
  have h := f.progress hp hw ht hu htu (stereo_unit z) (le_of_lt hz.2)
    (div_nonneg hw.1 zero_le_two) (f.central_away hp.1 hw (by norm_num) hc)
    (f.central_away hp.2.1 hw (by norm_num) hc)
  have ha := (f.moved hp hw ht).panel_depth he.2
  rw [← f.travel_eq hp hw ht] at ha
  have hs := mul_le_mul_of_nonneg_right hd (sq_nonneg w)
  have hs' := mul_nonneg (sub_nonneg.mpr htu) (sq_nonneg w)
  unfold width at ha
  refine ⟨hz.2,lt_of_lt_of_le ?_ h⟩
  rw [← sub_lt_iff_lt_add,lt_min_iff]
  constructor <;> linarith only [ha,hs,hs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
