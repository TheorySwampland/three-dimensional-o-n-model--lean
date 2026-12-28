module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose two disjoint cubes away from the fixed spins and control the ordinary walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites mem_observedSites)
open Thermal.Dose (arm)
open Window.Prediction (Profile)

variable {Λ S : Finset Site} {r s : ℕ} {x y c : Site} {C ν E : ℝ}
    {G : ℕ → ℝ} {I : Type} [Fintype I]

def cut (r : ℕ) (S : Finset Site) (x y : Site) :=
  min (room r 4 S x) (rad (x-y)/4)

theorem cut_le (r : ℕ) (S : Finset Site) (x y : Site) : cut r S x y ≤ r :=
  (min_le_left ..).trans (room_le ..)

theorem cut_free (hr : 1 ≤ r) (hx : x ∉ S) (y : Site) :
    Disjoint S (move x (box (cut r S x y))) := by
  apply Disjoint.mono_right _ (room_free hr (by decide : 2 ≤ 4) hx)
  intro z hz
  exact in_cube.mpr ((in_cube.mp hz).trans (Nat.cast_le.mpr (min_le_left ..)))

theorem cut_support (hr : 1 ≤ r) (hx : x ∈ move c (box (7*r)))
    (hv : move c (box (20*r)) ⊆ Λ) (S : Finset Site) (y : Site) :
    move x (box (cut r S x y + 1)) ⊆ Λ := by
  intro z hz
  apply hv
  rw [in_cube] at hx hz ⊢
  have hs : (cut r S x y:ℝ) ≤ r := Nat.cast_le.mpr (cut_le ..)
  have ht : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  push_cast at hx hz ⊢
  linarith only [dist_triangle z x c,hx,hz,hs,ht]

theorem cut_apart (h : 2 ≤ rad (x-y)) (r : ℕ) (S : Finset Site) :
    (cut r S x y:ℝ) + 1 + cut r S y x < dist x y := by
  have he : rad (y-x) = rad (x-y) := by
    exact_mod_cast ((displacement y x).trans ((dist_comm y x).trans (displacement x y).symm))
  rw [← displacement]
  exact_mod_cast (show cut r S x y + 1 + cut r S y x < rad (x-y) by
    unfold cut
    rw [he]
    omega)

theorem separation_ratio (hr : 1 ≤ r)
    (hd : max 1 (dist x y) ≤ 4*((s:ℝ)+1)) :
    ((r:ℝ)+1) / ((s:ℝ)+1) ≤ 8 * proximity r x y := by
  have ht : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0:ℝ) ≤ 8))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul (by linarith only [ht] : (r:ℝ)+1 ≤ 2*r) hd
    (by positivity) (by positivity)
  exact he.trans_eq (by ring)

theorem cut_ratio (hr : 1 ≤ r) (hx : x ∉ S) (y : Site) :
    ((r:ℝ)+1) / ((cut r S x y : ℝ)+1) ≤ 8 * edge r S x y := by
  unfold cut
  rcases le_total (room r 4 S x) (rad (x-y)/4) with h|h
  · rw [min_eq_left h]
    have hh := room_ratio hr (by decide : 2 ≤ 4) hx
    norm_num at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
  rw [min_eq_right h]
  refine (separation_ratio hr ?_).trans (mul_le_mul_of_nonneg_left
    (le_max_right (ratio r S x) (proximity r x y)) (by norm_num))
  rw [← displacement]
  exact_mod_cast (show max 1 (rad (x-y)) ≤ 4*(rad (x-y)/4+1) by omega)

theorem profile_bound (h : Profile G C ν) (hs : s ≤ r) {P : ℝ} (hp : 0 < P)
    (ht : ((r:ℝ)+1)/((s:ℝ)+1) ≤ 8*P) : G s ≤ 8*C*G r*P^ν := by
  have he := Real.rpow_le_rpow (by positivity) ht
    (by linarith only [h.lower] : 0 ≤ ν)
  have hf := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
    (by linarith only [h.upper] : ν ≤ 1)
  rw [Real.mul_rpow (by norm_num) hp.le] at he
  rw [Real.rpow_one] at hf
  refine (h.power hs).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hf (by positivity)))
    (zero_le_one.trans h.one)) (h.pos r).le).trans_eq (by ring)

theorem profile_near (h : Profile G C ν) (hr : 1 ≤ r)
    (hd : rad (x-y) < 2) : 1 ≤ 8*C*G r*proximity r x y ^ ν := by
  refine h.initial.trans (profile_bound h (Nat.zero_le r)
    (proximity_pos ..) (separation_ratio hr ?_))
  rw [← displacement]
  exact_mod_cast (show max 1 (rad (x-y)) ≤ 4*(0+1) by omega)

theorem profile_far (h : Profile G C ν) (hr : 1 ≤ r) :
    G (min r (rad (x-y))) ≤ 8*C*G r*proximity r x y ^ ν := by
  refine profile_bound h (min_le_left ..) (proximity_pos ..) ?_
  rcases le_total r (rad (x-y)) with he|he
  · rw [min_eq_left he,div_self (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (proximity_one ..)
  rw [min_eq_right he]
  refine separation_ratio hr ?_
  rw [← displacement]
  exact_mod_cast (show max 1 (rad (x-y)) ≤ 4*(rad (x-y)+1) by omega)

open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian.Bridge.Prediction (through_add_real misses through)
open MeasureTheory

variable {μ : ProbabilityMeasure (SpinConfiguration 2)}

def ordinaryCost (C : ℝ) := pointDecayConstant * 8 * (8*C)^2

theorem ordinaryCost_nonneg (C : ℝ) : 0 ≤ ordinaryCost C :=
  mul_nonneg (mul_nonneg pointDecayConstant_pos.le (by norm_num)) (sq_nonneg _)

/-- The unpinned walk is charged at the smaller of the macroscopic
scale and the actual separation. No boundary loss enters this estimate. -/
theorem ordinary (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (hg : ∀ t, boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2)
    (hr : 1 ≤ r) (A : Channel ↥Λ I) (D : Finset ↥Λ)
    (i j : Fin 2) (a b : ↥Λ) (hd : 2 ≤ rad (a.val-b.val)) :
    A.moment (freeGraph betaChi_pos.le Λ) D i j a b 1 ≤
      ordinaryCost C * G r^2 * proximity r a.val b.val ^ (2*ν) := by
  let g := freeGraph betaChi_pos.le Λ
  let s := min r (rad (a.val-b.val))
  have hs : 1 ≤ s := le_min hr (by omega)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hm := A.first g D i j a b
  have hu := (through_add_real g D a b).trans_le
    (NonGaussian.Bridge.response_le_twoPoint hμ le_rfl a b)
  have hf : A.moment g D i j a b 1 ≤ twoPoint μ (b.val-a.val) := by
    linarith only [hm,hu,show 0 ≤ (misses g D a b).toReal from ENNReal.toReal_nonneg,
      show 0 ≤ (through g D a b).toReal from ENNReal.toReal_nonneg]
  have hz : (s:ℝ) ≤ (↑(1:ℕ):ℝ) * ‖b.val - a.val‖ := by
    rw [Nat.cast_one,one_mul,← dist_eq_norm,dist_comm,← displacement]
    exact Nat.cast_le.mpr (min_le_right ..)
  have hi := NonGaussian.Threshold.twoPoint_le_density hμ (show 0 < s from hs)
    (by decide : 0 < 1) hz
  rw [Nat.cast_one,one_pow,mul_one] at hi
  have hv : NonGaussian.Threshold.boxDensity μ s ≤ 8 * (G s)^2 := by
    rw [NonGaussian.Threshold.boxDensity, div_le_iff₀ (by positivity)]
    refine (hg s).trans ?_
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (s:ℝ)+1)
      (show (s:ℝ)+1 ≤ 2*s by linarith only [hs']) 3
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (h.pos s).le (profile_far (x := a.val) (y := b.val) h hr) 2
  refine hf.trans (hi.trans ((mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left hsq (by norm_num))) pointDecayConstant_pos.le).trans_eq ?_))
  unfold ordinaryCost
  rw [mul_pow (8*C*G r),← Real.rpow_mul_natCast (proximity_pos ..).le]
  push_cast
  rw [mul_comm ν]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
end
