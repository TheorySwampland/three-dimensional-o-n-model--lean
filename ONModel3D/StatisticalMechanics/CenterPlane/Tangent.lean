module

public import ONModel3D.StatisticalMechanics.CenterPlane.Probe
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Tangential differentiation of the one-site exponential identity,
center-plane/diamond.md, lines 75–79. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Submodule
open scoped InnerProductSpace

variable {N : ℕ+} {x : Spin N}

private theorem sphere_curve {u : SpinSpace N} (hu : ⟪x.val, u⟫_ℝ = 0) :
    ∃ γ : ℝ → Spin N, (γ 0).val = x.val ∧ HasDerivAt (fun t => (γ t).val) u 0 := by
  let f (t : ℝ) := x.val + t • u
  have hx : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
  have hf : f 0 = x.val := by simp [f]
  have hn (t : ℝ) : f t ≠ 0 := by
    have he : ⟪x.val, f t⟫_ℝ = 1 := by
      rw [show f t = x.val + t • u from rfl, inner_add_right, real_inner_smul_right,
        hu, real_inner_self_eq_norm_sq, hx, one_pow, mul_zero, add_zero]
    intro h
    rw [h, inner_zero_right] at he
    exact zero_ne_one he
  let γ (t : ℝ) : Spin N := ⟨NormedSpace.normalize (f t),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn t))⟩
  refine ⟨γ, ?_, ?_⟩
  · exact (NormedSpace.normalize_eq_self_of_norm_eq_one (hf ▸ hx)).trans hf
  have hd : HasDerivAt f u 0 := by
    simpa only [f, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x.val
  have hz : ‖f 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hn 0)
  have hr : HasDerivAt (fun t => ‖f t‖) 0 0 := by
    simpa only [Real.sqrt_sq (norm_nonneg _), hf, hu, mul_zero, zero_div] using
      hd.norm_sq.sqrt (pow_ne_zero 2 hz)
  refine ((hr.inv hz).smul hd).congr_deriv ?_
  simp [hf, hx]

theorem tangent_zero {L : C(SpinConfiguration N, ℝ) →L[ℝ] ℝ}
    {B : SpinSpace N →L[ℝ] C(SpinConfiguration N, ℝ)} {β : ℝ} (hβ : 0 < β)
    (h : ∀ w : Spin N, L (NormedSpace.exp (β • B (w.val - x.val))) = 0)
    {u : SpinSpace N} (hu : ⟪x.val, u⟫_ℝ = 0) : L (B u) = 0 := by
  obtain ⟨γ, hγ, hd⟩ := sphere_curve hu
  let A (t : ℝ) := β • B ((γ t).val - x.val)
  have hA : HasDerivAt A (β • B u) 0 :=
    (B.hasFDerivAt.comp_hasDerivAt 0 (hd.sub_const x.val)).const_smul β
  have he : HasFDerivAt NormedSpace.exp
      (1 : C(SpinConfiguration N, ℝ) →L[ℝ] C(SpinConfiguration N, ℝ)) (A 0) := by
    rw [show A 0 = 0 by simp [A, hγ]]
    exact hasFDerivAt_exp_zero
  have hL : HasDerivAt (fun t => L (NormedSpace.exp (A t))) (L (β • B u)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (he.comp_hasDerivAt 0 hA)
  rw [show (fun t => L (NormedSpace.exp (A t))) = fun _ => 0 from funext fun t => h (γ t)] at hL
  have hz := hL.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [map_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hβ.ne'

theorem tangent_mem_span {v : SpinSpace N}
    (h : ∀ u, ⟪x.val, u⟫_ℝ = 0 → ⟪u, v⟫_ℝ = 0) : v ∈ ℝ ∙ x.val := by
  rw [← orthogonal_orthogonal (ℝ ∙ x.val)]
  exact fun u hu => h u (mem_orthogonal_singleton_iff_inner_right.mp hu)

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
