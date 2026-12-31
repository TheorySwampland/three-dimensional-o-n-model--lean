module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a disk for the first comparison. The next region omits
only the part just beyond the forward endpoint. In the opposite
chart this notch lies behind the rotating fan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Biarc
open Pivot (forwardZone spin spin_norm swing)

def bridge (l : ℝ) := ball (0:ℂ) (radius l) ∪ {z : ℂ | 4*z.re < radius l} ∪ {z : ℂ | l < ‖z‖}

theorem bridge_open (l : ℝ) : IsOpen (bridge l) :=
  (isOpen_ball.union (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)).union
    (isOpen_lt continuous_const continuous_norm)

theorem bridge_disk (l : ℝ) : ball 0 (radius l) ⊆ bridge l := fun _ h => .inl (.inl h)

variable {l s t : ℝ} {z : ℂ} {R Y : Set ℂ}

theorem bridge_forward (h : Scale l s)
    (hz : z ∈ bridge l) (hf : z ∈ forwardZone (radius l) (chip l)) :
    z ∈ ball 0 (radius l) := by
  rcases hz with (hz|hz)|hz
  · exact hz
  · have hi : 4*z.re < radius l := hz
    have hh : 20*|z.im| < z.re+200*chip l := hf.2
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rcases le_total 0 z.re with hx|hx
    · rw [abs_of_nonneg hx]
      linarith only [hi,hh,h.fits,h.radius_size.1]
    rw [abs_of_nonpos hx]
    linarith only [hh,h.fits,h.radius_size.1,abs_nonneg z.im]
  have hi := mem_ball_zero_iff.mp hf.1
  unfold radius at hi
  exact False.elim (by linarith only [hi,show l < ‖z‖ from hz])

theorem rear (hl : l ∈ Ioc 0 limit) (ht : t ∈ Icc 0 turn) (hz : z ∉ bridge l) :
    spin t (swap (right l) z) ∉ fan (left l) := by
  have hn : ‖z‖ ≤ l := le_of_not_gt (fun he => hz (.inr he))
  have hx : radius l ≤ 4*z.re := le_of_not_gt fun he => hz (.inl (.inr he))
  unfold radius at hx
  have hp := right_mem hl.1
  have hu := length_small hl
  have hi := swap_position hl hp hn
  have hh := swap_bound ⟨hp.1,hp.2.trans hu⟩ (hn.trans hu)
  let y := swap (right l) z
  have hb : ‖y‖ ≤ 4*l := by
    change ‖swap (right l) z‖ ≤ _
    linarith only [hh,hn,hp.2]
  have hy : y.re ≤ -l/10 := by
    unfold y; unfold right at hi ⊢
    linarith only [(abs_le.mp hi).2,hx,hl.1]
  have hd := Pivot.spin_delta_re t y
  rw [abs_of_nonneg ht.1] at hd
  have hm : (spin t y).re ≤ -l/20 := by
    linarith only [hy,(abs_le.mp hd).2,mul_le_mul_of_nonneg_right (time_short ht).2 (norm_nonneg y),
      hb,hl.1]
  have hn' : ‖y‖ ≤ 1 := by
    have hl' := hl.2
    unfold limit at hl'
    linarith only [hl',hb]
  change ¬ -left l < stereo (spin t y) 1
  rw [stereo_one,spin_norm,not_lt,div_le_iff₀ (by positivity)]
  unfold left
  linarith only [hm,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn' 2) hl.1.le,hl.1]

theorem bridge_align (hl : l ∈ Ioc 0 limit) (ht : t ∈ Icc 0 turn) :
    swing (swap (right l) '' R) t ∩ fan (left l) ⊆ swing (swap (right l) '' (R ∩ bridge l)) t := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hx.1
  refine ⟨y,⟨hy,by_contra fun hn => rear hl ht hn ?_⟩,he⟩
  rw [he,Pivot.spin_redo]
  exact hx.2

theorem Slot.visible_second (p : Slot l s (swap (right l) '' Y)) :
    ∀ t ∈ Icc 0 turn, swing (swap (right l) '' Y) t ⊆ fan (left l) :=
  fun _ ht => p.visible ht

theorem Slot.excludes (p : Slot l s Y) : (pole (right l):ℂ) ∉ Y := by
  intro h
  have h₁ := p.small h
  have h₂ := right_mem p.size.length.1
  have h₃ := length_small p.size.length
  linarith only [pole_far (show right l ∈ Ioc 0 1 from ⟨h₂.1,h₂.2.trans h₃⟩),h₁,h₃]

theorem Slot.arc (p : Slot l s (swap (right l) '' Y))
    (h₁ : R ⊆ bottom) (h₂ : bottom \ closure Y ⊆ R) (hd : Disjoint R Y) :
    Arc (fan (left l)) (swap (right l) '' (R ∩ bridge l))
      (swap (right l) '' R) (swap (right l) '' Y) (angle l s) (chip l) := by
  refine ⟨image_mono inter_subset_left,?_,swap_full _ h₂,
    Set.disjoint_image_of_injective (swap_inj _) hd,p.near,p.far,
    p.size.angle_pos,p.size.angle_small,p.band ?_,p.visible_second,
    fun _ ht => bridge_align p.size.length ht⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (swap_bottom _ _).mpr (h₁ hx)
  linarith only [length_small p.size.length]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
