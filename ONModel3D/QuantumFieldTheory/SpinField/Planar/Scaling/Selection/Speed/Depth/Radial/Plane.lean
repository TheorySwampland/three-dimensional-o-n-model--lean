module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A symmetric heat step with a strong limit at zero is injective
and has dense range. Its kernel propagates to shorter dyadic steps. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem plane (J : ℝ → E →L[ℝ] E)
    (hS : ∀ t > 0, (J t).toLinearMap.IsSymmetric)
    (hstep : ∀ t > 0, ∀ v, J (2 * t) v = J t (J t v))
    (hzero : ∀ v, Tendsto (fun t => J t v) (𝓝[>] 0) (𝓝 v)) :
    Function.Injective (J 1) ∧ DenseRange (J 1) := by
  let s (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hs (n : ℕ) : 0 < s n := pow_pos (by norm_num) n
  have hst : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall hs⟩
  have hkernel (v : E) (hv : J 1 v = 0) : v = 0 := by
    have hz (n : ℕ) : J (s n) v = 0 := by
      induction n with
      | zero => simpa only [s, pow_zero] using hv
      | succ n ih =>
        have htwo : 2 * s (n + 1) = s n := by
          simp only [s, pow_succ]
          ring
        have h := hstep (s (n + 1)) (hs _) v
        rw [htwo, ih] at h
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        calc
          ⟪J (s (n + 1)) v, J (s (n + 1)) v⟫_ℝ = ⟪v, J (s (n + 1)) (J (s (n + 1)) v)⟫_ℝ :=
            hS (s (n + 1)) (hs _) v (J (s (n + 1)) v)
          _ = 0 := by rw [← h, inner_zero_right]
    have hv' : Tendsto (fun n => J (s n) v) atTop (𝓝 v) := (hzero v).comp hst
    have hz' : Tendsto (fun n => J (s n) v) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (hz n).symm
    exact tendsto_nhds_unique hv' hz'
  have hJ : Function.Injective (J 1) := by
    intro u v huv
    apply sub_eq_zero.mp (hkernel (u - v) ?_)
    rw [map_sub, huv, sub_self]
  refine ⟨hJ, ?_⟩
  change Dense ((LinearMap.range (J 1).toLinearMap) : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    (hS 1 zero_lt_one).orthogonal_range]
  exact LinearMap.ker_eq_bot.mpr hJ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
