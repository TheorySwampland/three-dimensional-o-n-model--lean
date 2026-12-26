module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Contracting

/-! A holomorphic map bounded by one quarter on the disk of radius
two contracts the closed unit disk. The iterates starting at zero
have a geometric error bound independent of the map. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Metric Set
open scoped NNReal

theorem disk_fixed {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : ∀ u, ‖u‖ ≤ 2 → ‖g u‖ ≤ 1/4) :
    ∃ t : ℂ, ‖t‖ ≤ 1 ∧ g t = t ∧ (∀ u, ‖u‖ ≤ 1 → g u = u → u = t) ∧
      ∀ n : ℕ, dist t (g^[n] 0) ≤ (1/4 : ℝ)^n := by
  let D := closedBall (0 : ℂ) 1
  have h0 : (0 : ℂ) ∈ D := mem_closedBall_self zero_le_one
  have hm : MapsTo g D D := by
    intro u hu
    have hu' := mem_closedBall_zero_iff.mp hu
    exact mem_closedBall_zero_iff.mpr ((hb u (hu'.trans (by norm_num))).trans (by norm_num))
  have hd (u) (hu : u ∈ D) : ‖deriv g u‖ ≤ 1/4 := by
    have hs (v : ℂ) (hv : v ∈ sphere u 1) : ‖g v‖ ≤ 1/4 := by
      apply hb
      exact (norm_le_norm_sub_add v u).trans
        ((add_le_add (mem_sphere_iff_norm.mp hv).le (mem_closedBall_zero_iff.mp hu)).trans_eq
          (by norm_num))
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hg.diffContOnCl hs).trans_eq
      (div_one _)
  have hl (u v : ℂ) (hu : u ∈ D) (hv : v ∈ D) : dist (g u) (g v) ≤ 1/4 * dist u v := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hg x) hd hv hu
  have hc : ContractingWith (⟨1/4, by norm_num⟩ : ℝ≥0) (hm.restrict g D D) :=
    ⟨NNReal.mk_lt_one.mpr (by norm_num),
      lipschitzWith_iff_dist_le_mul.mpr fun u v => hl _ _ u.property v.property⟩
  obtain ⟨t, ht, he, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc h0 (edist_ne_top _ _)
  refine ⟨t, mem_closedBall_zero_iff.mp ht, he.eq, ?_, ?_⟩
  · intro u hu hu'
    have h := hl u t (mem_closedBall_zero_iff.mpr hu) ht
    rw [hu', he.eq] at h
    exact dist_eq_zero.mp (le_antisymm (by linarith only [h]) dist_nonneg)
  · intro n
    induction n with
    | zero => simpa only [Function.iterate_zero_apply, dist_zero_right, pow_zero] using
        mem_closedBall_zero_iff.mp ht
    | succ n ih =>
      have h := hl t _ ht (hm.iterate n h0)
      rw [he.eq] at h
      rw [Function.iterate_succ_apply', pow_succ']
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
