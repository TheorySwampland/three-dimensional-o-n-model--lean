module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Arrow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every derivative of the scalar gain carries its original pointwise
weight. Constants depend on the derivative order but not the frame time. -/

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


open Finset

theorem flux_pos (F : Frame) (s : ℝ) : 0 < flux F s := gain_pos (exp_pos _)

theorem flux_order (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ (F : Frame), ν = F.ν → ∀ j ≤ n, ∀ s,
      |iteratedDeriv j (flux F) s| ≤ K * flux F s := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun F _ j hj s => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj,iteratedDeriv_zero,one_mul,abs_of_pos (flux_pos _ _)]
  | succ n ih =>
    obtain ⟨K,hK,h⟩ := ih
    obtain ⟨D,hD,hd⟩ := Variation.uniform hν n
    let W := ∑ i ∈ range (n+1), (n.choose i:ℝ)*D*K
    refine ⟨max K W,hK.trans (le_max_left ..),fun F he j hj s => ?_⟩
    rcases eq_or_lt_of_le hj with rfl|hl
    · have hn : IsFreeBoundaryState betaChi F.ν := he ▸ hν
      let φ := fun y => codim F.ν (F.t+y)
      have hm : ContDiff ℝ ∞ φ :=
        (Variation.optical_smooth hn).comp (contDiff_const.add contDiff_id)
      have he' : deriv (flux F) = -(φ * flux F) := by
        funext y
        exact (Source.Insertion.gain_hasDerivAt_exp hn F.t y).deriv.trans (neg_mul ..)
      have hg := flux_smooth hn
      have hs := flux_pos F s
      refine le_trans (b := W*flux F s) ?_
        (mul_le_mul_of_nonneg_right (le_max_right ..) hs.le)
      rw [iteratedDeriv_succ',he',iteratedDeriv_neg,abs_neg,
        iteratedDeriv_mul (hm.contDiffAt.of_le (by simp))
          (hg.contDiffAt.of_le (by simp))]
      unfold W
      rw [sum_mul]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hx : |iteratedDeriv i φ s| ≤ D := by
        unfold φ
        rw [iteratedDeriv_comp_const_add,← he]
        exact hd _ hi' _
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc (_ * D)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
        (h _ he _ (Nat.sub_le ..) _) (abs_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hD))
    exact (h F he j (Nat.le_of_lt_succ hl) s).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (flux_pos _ _).le)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
