module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Reading.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Definition
public import UniqueCFT.Entropy.Loop.Corner.AllRay
public import UniqueCFT.Entropy.Loop.Fillet.VelocityIntegral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Position
import Mathlib.Tactic.Ring

/-! The graph pressure agrees with the pressure in the corner's rotated
frame on the circular arc and its straight continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Real Set
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet

variable {s r X L t : ℝ}

private theorem arc_position (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2))
    {φ : ℝ} (hφ : φ ∈ Ioc 0 L) :
    let x := arcX s s L φ + s*sin L
    spin L (-point s L (rise s φ)) = Complex.mk x (corner s L x) ∧ x ≤ 0 := by
  let θ := L-φ
  have hθ : θ ∈ Icc 0 L := ⟨sub_nonneg.mpr hφ.2,sub_le_self _ hφ.1.le⟩
  have hx : s*sin θ - s*sin L ≤ 0 := sub_nonpos.mpr
    (mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans hθ.1) (axis_angle_small hL).le hθ.2) hs.le)
  have he : arcX s s L φ + s*sin L = s*sin θ - s*sin L := by
    unfold arcX θ
    ring
  dsimp only
  rw [he,corner,ite_eq_left hx,fall_end hs ⟨hθ.1,hθ.2.trans hL.2⟩ (by ring)]
  refine ⟨?_,hx⟩
  simpa only [move,spin,shift,neg_zero,zero_mul,show Complex.mk 0 0 = (0:ℂ) from rfl,add_zero,depth, rise,
    zero_add] using move_arc hs hL (Ioc_subset_Icc_self hφ) 0

private theorem tail_position (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2))
    {y : ℝ} (hy : y ∈ Ioi (rise s L)) :
    let x := tailX s s L y + s*sin L
    spin L (-point s L y) = Complex.mk x (corner s L x) ∧ x ≤ 0 := by
  have hx : -(s*sin L) - (y-rise s L)/sin L ≤ -(s*sin L) :=
    sub_le_self _ (div_nonneg (sub_nonneg.mpr hy.le) (axis_angle_sin hL).le)
  have he : tailX s s L y + s*sin L = -(s*sin L) - (y-rise s L)/sin L := by
    unfold tailX
    ring
  dsimp only
  rw [he,corner_flat hs hL hx]
  refine ⟨?_,hx.trans (neg_nonpos.mpr (mul_pos hs (axis_angle_sin hL)).le)⟩
  have hm := move_tail s hL hy 0
  rw [show -(s+0)*sin L = -(s*sin L) by ring] at hm
  simpa only [move,spin,shift,neg_zero,zero_mul,show Complex.mk 0 0 = (0:ℂ) from rfl,add_zero,depth,rise] using hm

private theorem reading_of_motion (S : Finset Site → ℝ) (hs : 0 < s)
    (hL : L ∈ Ioc (0:ℝ) (1/2)) {A : Set ℂ} {f : ℝ → ℝ} {c d : ℝ}
    (hA : ∀ z, spin L z + Complex.mk c d ∈ {w : ℂ | w.im < f w.re} ↔ z ∈ A)
    (hf : ∀ x ≤ 0, f (x+c) = corner s L x + d) :
    Reading s s L (fun x => observe S f (x+(s*sin L+c)))
      (fun y => TwoSided.pressure S A (-point s L y)) := by
  have read_at (x y : ℝ) (hx : x ≤ 0)
      (hz : spin L (-point s L y) = Complex.mk x (corner s L x)) :
      observe S f (x+c) = TwoSided.pressure S A (-point s L y) := by
    have hm := TwoSided.pressure_motion S (Circle.exp (-L)) (Complex.mk c d) hA (-point s L y)
    change TwoSided.pressure S {z : ℂ | z.im < f z.re}
      (spin L (-point s L y) + Complex.mk c d) = _ at hm
    rw [hz,show Complex.mk x (corner s L x) + Complex.mk c d =
      Complex.mk (x+c) (corner s L x+d) from rfl,← hf x hx] at hm
    exact hm
  constructor
  · intro φ hφ
    obtain ⟨hz,hx⟩ := arc_position hs hL hφ
    exact (congrArg (observe S f) (add_assoc _ _ _).symm).trans (read_at _ _ hx hz)
  · intro y hy
    obtain ⟨hz,hx⟩ := tail_position hs hL hy
    exact (congrArg (observe S f) (add_assoc _ _ _).symm).trans (read_at _ _ hx hz)

theorem corner_reading (S : Finset Site → ℝ) (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2)) :
    Reading s s L (fun x => observe S (corner s L) (x+s*sin L))
      (Shoulder.Corner.leftReading S s L) := by
  have he : Shoulder.Corner.leftReading S s L =
      (fun y => TwoSided.pressure S (left s L) (-point s L y)) := by
    funext y
    rw [Shoulder.Corner.leftReading]
  rw [he]
  simpa only [add_zero] using (reading_of_motion S hs hL (c := 0) (d := 0)
    (A := left s L) (f := corner s L)
    (fun z => by simpa only [show Complex.mk 0 0 = (0:ℂ) from rfl,add_zero,mem_ofPred_eq,spin]
      using in_corner hs hL z) (fun x _ => by simp only [add_zero]))

theorem track_reading (S : Finset Site → ℝ) (hr : 0 < r) (hX : r ≤ X)
    (hL : L ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Ioo 0 L) :
    let a := L-t
    Reading r r a (fun x => observe S (track r X L t) (x+(r*sin a+jointX X L a)))
      (Same.reading S r X a t) := by
  let a := L-t
  have ha : a ∈ Ioc (0:ℝ) (1/2) := ⟨sub_pos.mpr ht.2,(sub_le_self L ht.1.le).trans hL.2⟩
  apply reading_of_motion S hr ha (c := jointX X L a) (d := jointY X L a)
  · intro z
    exact in_track hr hX hL ht z
  intro x hx
  rw [track,ite_eq_left (add_le_of_nonpos_left hx),wing,corner,ite_eq_left hx]
  have he : fall r (jointX X L a-r*sin a) (x+jointX X L a) = fall r (-(r*sin a)) x := by
    unfold fall
    ring_nf
  rw [he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
