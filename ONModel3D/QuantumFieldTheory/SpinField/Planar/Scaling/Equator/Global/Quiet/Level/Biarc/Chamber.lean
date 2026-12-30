module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Travel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed chord ball cut by an advancing tangent pair. Smaller
central additions will be compared to the difference of two cuts
at a fixed time, using a slightly larger frame at that time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Real Set
open scoped RealInnerProductSpace

variable (f : Frame) {z : ℂ} {p : ℝ × ℝ} {w t u b : ℝ}

def outside (w : ℝ) : Set ℂ := {z | w < ‖stereo z - f.base‖}

def chamber (p : ℝ × ℝ) (w t : ℝ) := f.disk w ∩ {z | 0 < f.travel p w t (stereo z)}

def lower (p : ℝ × ℝ) (w b : ℝ) :=
  (f.disk (2*w) ∩ f.cut p 0) ∩ (f.outside (w/8) ∪ f.cut p b)

def upper (p : ℝ × ℝ) (w b : ℝ) :=
  f.disk (2*w) ∩ (f.cut p 0 ∪ (f.disk (w/4) ∩ f.cut p (-b)))

theorem outside_open (w : ℝ) : IsOpen (f.outside w) :=
  isOpen_lt continuous_const (stereo_continuous.sub continuous_const).norm

theorem lower_open (p : ℝ × ℝ) (w b : ℝ) : IsOpen (f.lower p w b) :=
  ((f.disk_open _).inter (f.cut_open _ _)).inter ((f.outside_open _).union (f.cut_open _ _))

theorem upper_open (p : ℝ × ℝ) (w b : ℝ) : IsOpen (f.upper p w b) :=
  (f.disk_open _).inter ((f.cut_open _ _).union ((f.disk_open _).inter (f.cut_open _ _)))

theorem lower_upper (p : ℝ × ℝ) (w b : ℝ) : f.lower p w b ⊆ f.upper p w b :=
  fun _ hz => ⟨hz.1.1,.inl hz.1.2⟩

theorem added_central (p : ℝ × ℝ) (w b : ℝ) :
    f.upper p w b \ closure (f.lower p w b) ⊆ f.disk (w/4) := by
  intro z hz
  rcases hz.1.2 with hc|hc
  · by_contra h
    have hd : w/4 ≤ ‖stereo z - f.base‖ := le_of_not_gt h
    have hp : ‖stereo z - f.base‖ < 2*w := hz.1.1
    exact hz.2 (subset_closure ⟨⟨hz.1.1,hc⟩,.inl
      (show w/8 < ‖stereo z - f.base‖ by linarith only [hd,hp])⟩)
  exact hc.1

theorem chamber_eq (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    f.chamber p w t = f.disk w ∩ (f.moved hp hw ht).cut (pair w t p) 0 := by
  ext z
  change (_ ∧ 0 < f.travel p w t (stereo z)) ↔ _ ∧ stereo z ∈ (f.moved hp hw ht).panel (pair w t p) 0
  refine and_congr_right fun hz => ?_
  obtain ⟨ha,hb⟩ := pair_bounds hp hw ht
  rw [f.travel_eq hp hw ht]
  exact ((f.moved hp hw ht).panel_iff ha hb (stereo_unit z)
    (f.in_frame hp hw ht (le_of_lt hz))).symm

theorem chamber_open (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    IsOpen (f.chamber p w t) := by
  rw [f.chamber_eq hp hw ht]
  exact (f.disk_open _).inter (cut_open _ _ _)

theorem chamber_mono (hp : p ∈ launch) (hw : w ∈ small) :
    MonotoneOn (f.chamber p w) small := by
  intro t ht u hu htu z hz
  have h := f.progress hp hw ht hu htu (stereo_unit z) (le_of_lt hz.1) le_rfl
    (norm_nonneg _) (norm_nonneg _)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,add_zero] at h
  exact ⟨hz.1,(lt_min (mul_pos two_pos hz.2) (half_pos hz.2)).trans_le h⟩

theorem shifted_disk (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small) :
    f.disk w ⊆ (f.moved hp hw ht).disk (2*w) := by
  intro z hz
  have hs := f.contact_bound hp hw ht
  rw [norm_sub_rev] at hs
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ f.base _) ?_
  change ‖stereo z - f.base‖ + ‖f.base - f.contact p w t‖ < 2*w
  linarith only [show ‖stereo z - f.base‖ < w from hz,hs,mul_le_mul_of_nonneg_right ht.2 hw.1,hw.1]

theorem central (hp : p ∈ launch) (hw : w ∈ small) (ht : t ∈ small)
    (hz : ‖stereo z - (f.moved hp hw ht).base‖ ≤ w/4) :
    ‖stereo z - f.base‖ ≤ w/2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f.contact p w t) _).trans ?_
  change ‖stereo z - f.contact p w t‖ ≤ w/4 at hz
  linarith only [hz,f.contact_bound hp hw ht,mul_le_mul_of_nonneg_right ht.2 hw.1,hw.1]

theorem central_away {a s : ℝ} (ha : |a| ≤ 10) (hw : w ∈ small) (hs : s^2 = 1)
    (hz : ‖stereo z - f.base‖ ≤ w/2) : w/2 ≤ ‖stereo z - f.anchor a w s‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (f.anchor a w s) (stereo z) f.base
  rw [f.anchor_distance ha hw hs,norm_sub_rev (f.anchor a w s)] at h
  linarith only [h,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
