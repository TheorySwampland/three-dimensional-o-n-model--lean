module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Seam.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single modulus of continuity covers the two rescaled caps,
the constant field and both signs of the reflected bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam

open Critical.Interaction (radius)
open Real Set Filter
open Radial (factor z u w den)
open Split (face smoothPart)
open Collar (shape)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {d c κ s t y r r' K : ℝ} {f : ℝ → ℝ}

def coord (c t r : ℝ) := (r,c*z r,min 3 (t*z r))

theorem z_pos (hr : r ∈ Icc (0:ℝ) 2) : 0 ≤ z r := by
  rw [z,w,sub_nonneg,← div_eq_mul_inv,le_div_iff₀ (Radial.den_pos r),den]
  nlinarith only [hr.1,hr.2]

theorem z_lip (r r' : ℝ) : |z r-z r'| ≤ |r-r'| := by
  have hb (a : ℝ) : ‖-u a*w a‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (Radial.w_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Radial.w_le _)).trans (Radial.u_abs _)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (Radial.z_deriv a).hasDerivWithinAt) (fun a _ => hb a) convex_univ
    (mem_univ r') (mem_univ r)
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at he

theorem coord_mem (hc : |c| ≤ κ) (ht : 0 ≤ t) (hr : r ∈ Icc (0:ℝ) 2) :
    coord c t r ∈ box κ := by
  refine box_mem hr ?_ ⟨le_min (by norm_num) (mul_nonneg ht (z_pos hr)),min_le_left _ _⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Radial.z_abs _)).trans hc

theorem coord_lip (hc : |c| ≤ 1) (ht : t ∈ Icc (0:ℝ) s⁻¹) (hs : 0 < s) (hs' : s ≤ 1)
    (r r' : ℝ) : dist (coord c t r) (coord c t r') ≤ s⁻¹ * |r-r'| := by
  have he := le_mul_of_one_le_left (abs_nonneg (r-r')) (one_le_inv₀ hs |>.mpr hs')
  simp only [coord,Prod.dist_eq,Real.dist_eq]
  refine max_le he (max_le ?_ ?_)
  · rw [← mul_sub,abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hc).trans (z_lip _ _)).trans he
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]; positivity
  rw [← mul_sub,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_mul ht.2 (z_lip _ _) (abs_nonneg _) (by positivity)

structure Modulus (K s : ℝ) (g : ℝ → ℝ) : Prop where
  size : ∀ r, 0 ≤ r → |g r| ≤ K
  diff : ∀ r, 0 ≤ r → ∀ r', 0 ≤ r' → |g r-g r'| ≤ 2*K/s*|r-r'|

theorem Uniform.modulus (h : Uniform d κ K) (hc : |c| ≤ κ)
    (ht : t ∈ Icc (0:ℝ) s⁻¹) (hs : 0 < s) (hs' : s ≤ 1)
    (he : ∀ r, 0 ≤ r → smoothPart d f r = z r * chart d (coord c t r)) :
    Modulus K s (face d f) := by
  have hm (a : ℝ) (ha : 0 ≤ a) : min 2 a ∈ Icc (0:ℝ) 2 :=
    ⟨le_min zero_le_two ha,min_le_left _ _⟩
  have hf (a : ℝ) (ha : 0 ≤ a) :
      face d f a = z (min 2 a) * chart d (coord c t (min 2 a)) := by
    rw [face,← he _ (hm a ha).1]
    split
    · rename_i h₁; rw [min_eq_right h₁.le]
    rename_i h₁; rw [min_eq_left (le_of_not_gt h₁),Split.seam]
  constructor
  · intro a ha
    rw [hf _ ha,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Radial.z_abs _)).trans
      (h.norm _ (coord_mem hc ht.1 (hm _ ha)))
  intro a ha b hb
  rw [hf _ ha,hf _ hb]
  let i := min 2 a
  let j := min 2 b
  let F := fun x => chart d (coord c t x)
  have hij : |i-j| ≤ |a-b| := (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (by rw [sub_self,abs_zero]; exact abs_nonneg _) le_rfl)
  have hi := coord_mem hc ht.1 (hm a ha)
  have hj := coord_mem hc ht.1 (hm b hb)
  have h₁ : |z i*(F i-F j)| ≤ K*(s⁻¹*|a-b|) := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Radial.z_abs _)).trans
      ((h.lip _ hi _ hj).trans (mul_le_mul_of_nonneg_left ?_ h.pos.le))
    exact (coord_lip (hc.trans h.angle.le) ht hs hs' i j).trans
      (mul_le_mul_of_nonneg_left hij (inv_nonneg.mpr hs.le))
  have h₂ : |(z i-z j)*F j| ≤ K*(s⁻¹*|a-b|) := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul (h.norm _ hj) (((z_lip i j).trans hij).trans
      (le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ hs).mpr hs'))) (abs_nonneg _) h.pos.le
  change |z i*F i-z j*F j| ≤ _
  rw [show z i*F i-z j*F j = z i*(F i-F j)+(z i-z j)*F j by ring]
  exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by rw [div_eq_mul_inv]; ring)

theorem Uniform.cap (h : Uniform d κ K) (hc : |c| ≤ κ) (hs : 0 < s) (hs' : s ≤ 1) :
    Modulus K s (face d (Near.cap d c)) := by
  refine h.modulus ((abs_neg c).trans_le hc) (t := 0) ⟨le_rfl,by positivity⟩ hs hs' ?_
  intro r hr
  simpa only [coord,zero_mul,min_eq_right (by norm_num : (0:ℝ) ≤ 3)] using
    cap_eq (hc.trans_lt h.angle) hr d

theorem Uniform.reflected (h : Uniform d κ K) (hc : |c| ≤ κ) (hs : 0 < s) (hs' : s ≤ 1) :
    Modulus K s (face d (shape d c s)) := by
  refine h.modulus hc (t := s⁻¹) ⟨by positivity,le_rfl⟩ hs hs' ?_
  intro r hr
  simpa only [coord,div_eq_inv_mul] using shape_eq (hc.trans_lt h.angle) hr d s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam
end
