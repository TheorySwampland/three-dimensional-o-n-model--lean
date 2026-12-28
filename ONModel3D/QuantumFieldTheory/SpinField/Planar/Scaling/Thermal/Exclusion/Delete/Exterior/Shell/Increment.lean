module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Support
public import Mathlib.Tactic.FieldSimp

/-! Near each evaluation point at most one correction can contribute.
The small oscillation of the base cutoff cancels the inverse radius
in the difference of the two masks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} {x y z : E}
variable {A : ℝ}

theorem increment (h : Control E A) (hy : dist y x ≤ (1/8:ℝ)*radius S x)
    (z : E) :
    |correction S x z - correction S x y| ≤ (A^2+A) * dist z y := by
  have hr := radius_pos S x
  have hm : |base x-base y| ≤ A*radius S x :=
    (h.base x y).trans (mul_le_mul_of_nonneg_left (by rw [dist_comm]; linarith) h.nonneg)
  have hz : |base y-base z| ≤ A*dist z y := by rw [dist_comm]; exact h.base y z
  have he : correction S x z - correction S x y =
      (mask S x z - mask S x y) * (base x-base y) + mask S x z * (base y-base z) := by
    unfold correction
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hA := h.nonneg
  refine (add_le_add
    (mul_le_mul (h.mask S x z y) hm (abs_nonneg _) (by positivity))
    (mul_le_mul (mask_le S x z) hz (abs_nonneg _) zero_le_one)).trans_eq ?_
  field_simp

theorem away (S : Finset E) (y : E) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ S, (1/8:ℝ)*radius S x < dist y x → correction S x z = 0 := by
  refine (eventually_all_finset S).mpr fun x _ => ?_
  by_cases hx : (1/8:ℝ)*radius S x < dist y x
  · filter_upwards [((continuous_id.dist (continuous_const (y := x))).tendsto y).eventually_const_lt hx]
      with z hz _
    rw [correction,mask_far (show (1/8:ℝ)*radius S x ≤ dist z x from hz.le),zero_mul]
  exact .of_forall fun _ he => False.elim (hx he)

theorem Control.local_bound (h : Control E A) (S : Finset E) (y : E) :
    ∀ᶠ z in 𝓝 y, |cutoff S z - cutoff S y| ≤ (A + (A^2+A)) * dist z y := by
  filter_upwards [away S y] with z hz
  rw [cutoff,cutoff,add_sub_add_comm,add_mul]
  refine (abs_add_le ..).trans (add_le_add (h.base z y) ?_)
  rw [← Finset.sum_sub_distrib]
  by_cases he : ∃ x ∈ S, dist y x ≤ (1/8:ℝ)*radius S x
  · obtain ⟨x,hx,hy⟩ := he
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact increment h hy z
    intro w hw hw'
    have ha := separated hx hw hw' hy
    rw [hz w hw ha,correction,mask_far ha.le,zero_mul,sub_zero]
  push Not at he
  rw [Finset.sum_eq_zero,abs_zero]
  · have hA := h.nonneg
    positivity
  intro w hw
  rw [hz w hw (he _ hw),correction,mask_far (he _ hw).le,zero_mul,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
