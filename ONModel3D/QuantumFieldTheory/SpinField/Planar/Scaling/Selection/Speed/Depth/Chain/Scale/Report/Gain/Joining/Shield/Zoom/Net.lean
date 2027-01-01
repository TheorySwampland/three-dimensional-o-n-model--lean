module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Integer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At scale t, round path times down to multiples of t. Each resulting
path point covers only a fixed number of integral chart cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Shield.Lattice (Space axis axis_dist lattice_gap packing size size_pos size_later point)
open Frontier.Letter.Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index width width_pos)

variable {m N ℓ b j q h : ℕ} {r s : ℝ} {f : ℕ → Space} {x : Space}
    {L : Experiment.Layout m} {S : Finset L.Index}

def packingFee (r : ℝ) := ⌈(2*(1+(22*r+1)*4))^3⌉₊

theorem in_ball (hr : 0 ≤ r) (hs : 0 < s) (x : Space) (I : Finset Site)
    (hi : ∀ i ∈ I, dist x (Shield.Lattice.axis s i) ≤ (22*r+1)*s) : I.card ≤ packingFee r := by
  apply Nat.cast_le (α := ℝ) |>.mp
  have he : (22*r+1)*s/(s/4) = (22*r+1)*4 := by field_simp
  refine (packing I (Shield.Lattice.axis s) (by positivity) (show 0 < s/4 by positivity) hi ?_).trans ?_
  · intro i _ j _ hd
    by_contra hn
    rw [axis_dist hs] at hd
    linarith only [hd,mul_le_mul_of_nonneg_left (lattice_gap hn) hs.le,hs]
  rw [he]
  exact Nat.le_ceil _

theorem across (hf : ∀ j < h, dist (f j) (f (j+1)) ≤ s) {u d : ℕ}
    (hd : u+d ≤ h) : dist (f u) (f (u+d)) ≤ d*s := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (dist_triangle _ (f (u+d)) _).trans
      ((add_le_add (ih (by omega)) (hf (u+d) (by omega))).trans_eq ?_)
    rw [Nat.cast_succ,add_mul,one_mul]

theorem round (hr : 0 < r) (hs : 0 < s) {t : ℕ} (ht : 0 < t)
    (hf : ∀ j < h, dist (f j) (f (j+1)) ≤ 14*r*s)
    (hj : j ≤ h) (hx : dist (f j) x ≤ 8*r*s) :
    dist (f (j/t*t)) x ≤ 22*r*(s*t) := by
  have total : j/t*t + j%t = j := by rw [Nat.mul_comm,Nat.div_add_mod]
  have hd := across (u := j/t*t) (d := j%t) hf (by rw [total]; exact hj)
  rw [total] at hd
  have hh : ((j%t:ℕ):ℝ) ≤ t := Nat.cast_le.mpr (Nat.mod_lt _ ht).le
  have hv := mul_le_mul_of_nonneg_right hh (show 0 ≤ 14*r*s by positivity)
  have hw := le_mul_of_one_le_right (show 0 ≤ 8*r*s by positivity)
    (Nat.one_le_cast (α := ℝ) |>.mpr ht)
  linarith only [hd,hx,hv,hw,dist_triangle (f (j/t*t)) (f j) x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
