module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Neighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Sum the slope comparison up to the end of the admissible curvature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

variable {f : ℝ → ℝ} {t u x E T R B K a : ℝ}

theorem Adjacent.sum (h : Adjacent f T x E) (he : 0 ≤ E)
    (ht : t ∈ Icc T x) : |slope f t-slope f x| ≤ sumFactor*E*fade t := by
  suffices ∀ n : ℕ, x ≤ t+n → |slope f t-slope f x| ≤ sumFactor*E*fade t from
    this ⌈x-t⌉₊ (by linarith only [Nat.le_ceil (x-t)])
  intro n hn
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero,add_zero] at hn
    rw [le_antisymm ht.2 hn,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (le_trans (by norm_num) sumFactor_bound) he) (fade_pos x).le
  | succ n ih =>
    rcases le_total x (t+1) with hx|hx
    · exact (h.change ht ⟨ht.2,le_min hx le_rfl⟩).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right sumFactor_bound he) (fade_pos _).le)
    have hu : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
    have hi := ih (t := t+1) ⟨ht.1.trans hu,hx⟩ (by
      rw [Nat.cast_succ] at hn
      linarith only [hn])
    refine (abs_sub_le _ (slope f (t+1)) _).trans
      ((add_le_add (h.change ht ⟨hu,le_min le_rfl hx⟩) hi).trans_eq ?_)
    rw [fade_next,show 2*E*fade t+sumFactor*E*(fade t*fade 1) =
        (2+sumFactor*fade 1)*E*fade t by ring,sumFactor_eq]

theorem Adjacent.bound (h : Adjacent f T x (E*a)) (he : 0 ≤ E) (ha : 0 ≤ a)
    (hT : 0 ≤ T) (hx : T ≤ x) (hb : |slope f T| ≤ B*a) :
    |slope f x| ≤ (B+sumFactor*E)*a := by
  have hi := h.sum (mul_nonneg he ha) (left_mem_Icc.mpr hx)
  have hs : 0 ≤ sumFactor := le_trans (by norm_num) sumFactor_bound
  have hu := hi.trans (mul_le_of_le_one_right (by positivity) (fade_le hT))
  rw [abs_sub_comm] at hu
  have hh := abs_sub_le (slope f x) (slope f T) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans ((add_le_add hu hb).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
