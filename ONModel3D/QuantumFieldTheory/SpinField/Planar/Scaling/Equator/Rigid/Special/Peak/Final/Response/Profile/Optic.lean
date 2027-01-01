module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Gate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spatial variation of each fixed logarithmic derivative, with the same
decay as the zeroth-order gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}


def Rated (F : Frame) (m : ℕ) (D : ℝ) :=
  1 ≤ D ∧ ∀ j ≤ m, ∀ s, |iteratedDeriv j (flux F) s| ≤ D * flux F s

theorem optic (h : Height w c U Ω) (hν : IsFreeBoundaryState betaChi F.ν)
    (hd : Rated F (n+1) D) (hj : j ≤ n) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hs : ∀ y z, ‖y‖ ≤ 4*w.f → ‖z‖ ≤ 4*w.f → dist z y ≤ 1 →
      ∀ t ∈ uIcc (Ω z) (Ω y), flux F t ≤ B*W y) :
    Local w W (100*(D*B)) (fun y => iteratedDeriv j (flux F) (Ω y)) := by
  have hh := zero_le_one.trans hd.1
  refine ⟨by positivity,fun y hy => ?_,fun y z hy hz he => ?_⟩
  · refine (hd.2 j (Nat.le_succ_of_le hj) _).trans
      ((mul_le_mul_of_nonneg_left (hs y y hy hy (by simp) _ right_mem_uIcc) hh).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) (hW y)
  have hp (t) (ht : t ∈ uIcc (Ω z) (Ω y)) :
      ‖iteratedDeriv (j+1) (flux F) t‖ ≤ D*(B*W y) := by
    rw [Real.norm_eq_abs]
    exact (hd.2 _ (Nat.succ_le_succ hj) _).trans
      (mul_le_mul_of_nonneg_left (hs y z hy hz he t ht) hh)
  have hv (t : ℝ) : HasDerivAt (iteratedDeriv j (flux F))
      (iteratedDeriv (j+1) (flux F) t) t := by
    rw [iteratedDeriv_succ]
    exact ((flux_smooth hν).differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) t).hasDerivAt
  have hm := (convex_uIcc (Ω z) (Ω y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hv t).hasDerivWithinAt) hp right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left (h.change y z hy hz he)
    (mul_nonneg hh (mul_nonneg hB (hW y)))).trans_eq (by ring))

theorem Height.plain (h : Height w c U Ω) (ho : Optics.Constants F.ν K) :
    Local w (fun _ => 1) (100*(K*budget K)) (fun y => flux F (Ω y)) := by
  have hr : Rated F 1 K := by
    refine ⟨ho.price.1,?_⟩
    intro j hj s
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
    · rw [iteratedDeriv_zero,abs_of_pos (flux_pos _ _)]
      exact le_mul_of_one_le_left (flux_pos _ _).le ho.price.1
    unfold flux
    rw [iteratedDeriv_one,(Source.Insertion.gain_hasDerivAt_exp ho.free F.t s).deriv,
      abs_mul,abs_neg,abs_of_pos (gain_pos (exp_pos _))]
    exact mul_le_mul_of_nonneg_right (ho.slope _) (gain_pos (exp_pos _)).le
  simpa only [iteratedDeriv_zero] using optic h ho.free hr le_rfl
    (zero_le_one.trans (budget_one ho.price.1)) (show 0 ≤ fun _ : Point 2 => (1:ℝ) from
      fun _ => zero_le_one) (fun y z hy hz hd t ht => by
        rw [mul_one]; exact (h.segment ho hy hz hd ht).1)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
