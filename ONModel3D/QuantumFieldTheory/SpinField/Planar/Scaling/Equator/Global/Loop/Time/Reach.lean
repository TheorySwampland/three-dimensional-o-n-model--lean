module

public import UniqueCFT.Entropy.Loop.ForceSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At fixed opening and height the shoulder moves to the right
with the radius. The added region shrinks, hence so does the pressure
difference measured on the opposite side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder (reach tangent)

variable {s t β y : ℝ} {S : Finset Sweep.Site → ℝ} {M : ℝ}

private theorem reach_mono {u : ℝ} (hs : s ≤ t) (hu : 0 < u) (hy : 0 ≤ y) :
    reach s u y ≤ reach t u y := by
  have hk : 2*s-y ≤ 2*t-y := by linarith
  have ht {a b : ℝ} (h : a ≤ b) : tangent a u y ≤ tangent b u y :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg u)))
      (by positivity)
  unfold reach
  by_cases h : y ≤ (2*s-y)*u^2
  · rw [ite_eq_left h,ite_eq_left (h.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg u)))]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk hy)
  rw [ite_eq_right h]
  by_cases h' : y ≤ (2*t-y)*u^2
  · rw [ite_eq_left h']
    let k := y/u^2
    have hs' : 2*s-y ≤ k := (le_div_iff₀ (sq_pos_of_pos hu)).mpr (le_of_not_ge h)
    have ht' : k ≤ 2*t-y := (div_le_iff₀ (sq_pos_of_pos hu)).mpr h'
    refine (ht hs').trans (le_trans ?_
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht' hy)))
    have htang : tangent k u y = y/u := by
      unfold tangent k
      field_simp
      ring
    rw [htang,show y*k = (y/u)^2 by unfold k; rw [div_pow,← mul_div_assoc,← sq],
      Real.sqrt_sq (div_nonneg hy hu.le)]
  rw [ite_eq_right h']
  exact ht hk

theorem radius_mono (hs : s ≤ t) (hb : β ∈ Ioo 0 π) (hy : 0 ≤ y) :
    Shoulder.abscissa s β y ≤ Shoulder.abscissa t β y :=
  reach_mono hs (tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1)
    (by linarith only [hb.2])) hy

theorem added_anti (hb : β ∈ Ioo 0 π) (hs : s ≤ t) :
    Shoulder.added t β ⊆ Shoulder.added s β := by
  intro w hw
  exact ⟨hw.1,lt_of_le_of_lt (radius_mono hs hb hw.1) hw.2⟩

theorem left_anti (hs : Submodular S) (hm : SiteBound S M)
    (hb : β ∈ Ioo 0 π) (hst : s ≤ t) (R γ y : ℝ) :
    Shoulder.fromLeft S R γ t β y ≤ Shoulder.fromLeft S R γ s β y :=
  sub_le_sub_left (TwoSided.pressure_antitone hs hm (Shoulder.joint_measurableSet _ _ _ _)
    (Shoulder.joint_measurableSet _ _ _ _) (union_subset_union Subset.rfl (added_anti hb hst)) _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
