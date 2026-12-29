module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Rotate.Motion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two support families meet at the common tangent of the track.
On each side that tangent implies all the inequalities belonging to
the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet

variable {r X a L θ x t : ℝ}

open UniqueCFT.Geometry

private theorem wall {x y : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/2))
    (hθ : θ ∈ Icc (0:ℝ) (1/2)) (hp : sin a*x+cos a*y < 0)
    (hx : x * sin (θ-a) ≤ 0) :
    sin θ*x+cos θ*y < 0 := by
  have hc : 0 < cos a := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (cos_lower ⟨ha.1.le,ha.2⟩)
  have ht : 0 < cos θ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (cos_lower hθ)
  rw [sin_sub] at hx
  apply (mul_lt_mul_iff_right₀ hc).mp
  rw [mul_zero]
  linarith only [hx,mul_neg_of_pos_of_neg ht hp]

private theorem shift_line (X L a θ x y : ℝ) :
    sin θ*(x-jointX X L a)+cos θ*(y-jointY X L a) < rise X (a-θ) ↔
      sin θ*x+cos θ*y < rise X (L-θ) := by
  unfold jointX jointY rise
  rw [cos_sub,cos_sub]
  constructor <;> intro h <;> linarith only [h]

private theorem graph (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ha : a ∈ Ioo 0 L) (x y : ℝ) :
    y < (if x ≤ jointX X L a then wing r X L a x else corner X L x) ↔
      (∀ θ ∈ Icc 0 a, sin θ*(x-jointX X L a)+cos θ*(y-jointY X L a) < rise r (a-θ)) ∧
      (∀ θ ∈ Icc a L, sin θ*(x-jointX X L a)+cos θ*(y-jointY X L a) < rise X (a-θ)) := by
  have hu : a ∈ Ioc (0:ℝ) (1/2) := ⟨ha.1,ha.2.le.trans hL.2⟩
  let u := x-jointX X L a
  let v := y-jointY X L a
  change _ ↔ (∀ θ ∈ Icc 0 a, sin θ*u+cos θ*v < _) ∧ (∀ θ ∈ Icc a L, sin θ*u+cos θ*v < _)
  split
  · rename_i hx
    have he : wing r X L a x = jointY X L a + corner r a u := by
      rw [wing,corner,ite_eq_left (show u ≤ 0 from sub_nonpos.mpr hx)]
      unfold fall u
      rw [sub_neg_eq_add,sub_sub_eq_add_sub]
      ring_nf
    rw [he,← sub_lt_iff_lt_add',corner_test hr hu]
    refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
    intro θ hθ
    have ht := h a ⟨ha.1.le,le_rfl⟩
    rw [sub_self,show rise r 0 = 0 by simp [rise]] at ht
    have hs := angle_sin (β := θ-a) ⟨sub_nonneg.mpr hθ.1,by linarith only [hθ.2,hL.2,ha.1]⟩
    exact (wall hu ⟨ha.1.le.trans hθ.1,hθ.2.trans hL.2⟩ ht
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hs)).trans_le
        (rise_nonneg (hr.le.trans hX) _)
  rename_i hx
  rw [corner_test (hr.trans_le hX) hL]
  have hu' : 0 ≤ u := sub_nonneg.mpr (le_of_not_ge hx)
  have ht (θ : ℝ) (hθ : θ ∈ Icc 0 a)
      (hp : sin a*u + cos a*v < 0) : sin θ*u+cos θ*v < 0 := by
    have hs := angle_sin (β := a-θ) ⟨sub_nonneg.mpr hθ.2,(sub_le_self _ hθ.1).trans hu.2⟩
    apply wall hu ⟨hθ.1,hθ.2.trans hu.2⟩ hp
    rw [← neg_sub a θ,sin_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hu' (neg_nonpos.mpr hs)
  constructor
  · intro h
    refine ⟨fun θ hθ => ?_,fun θ hθ => (shift_line X L a θ x y).mpr
      (h _ ⟨ha.1.le.trans hθ.1,hθ.2⟩)⟩
    have hp := (shift_line X L a a x y).mpr (h a ⟨ha.1.le,ha.2.le⟩)
    rw [sub_self,show rise X 0 = 0 by simp [rise]] at hp
    exact (ht θ hθ hp).trans_le (rise_nonneg hr.le _)
  rintro ⟨_,h⟩ θ hθ
  apply (shift_line X L a θ x y).mp
  rcases le_total a θ with hj | hj
  · exact h θ ⟨hj,hθ.2⟩
  have hp := h _ ⟨le_rfl,ha.2.le⟩
  rw [sub_self,show rise X 0 = 0 by simp [rise]] at hp
  exact (ht θ ⟨hθ.1,hj⟩ hp).trans_le (rise_nonneg (hr.le.trans hX) _)

theorem in_track (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Ioo 0 L) (z : ℂ) :
    let a := L-t
    let w := rotation (Circle.exp (-a)) z + Complex.mk (jointX X L a) (jointY X L a)
    w.im < track r X L t w.re ↔ z ∈ Quiet.Chord.joined r a X t := by
  have ha : L-t ∈ Ioo 0 L := ⟨sub_pos.mpr ht.2,sub_lt_self L ht.1⟩
  have hu : L-t ≤ 1/2 := ha.2.le.trans hL.2
  have hv : t ≤ 1/2 := ht.2.le.trans hL.2
  simp only [track,Complex.add_re,Complex.add_im]
  rw [graph hr hX hL ha,joined_spin r X ⟨ha.1,hu⟩ ⟨ht.1,hv⟩]
  simp only [add_sub_cancel_right,sub_add_cancel,spin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
