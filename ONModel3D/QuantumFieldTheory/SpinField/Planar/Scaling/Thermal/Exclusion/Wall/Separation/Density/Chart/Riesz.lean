module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Positivity

/-! The estimate on finite arrays annihilates every relation among the
tested vectors. Extend the resulting functional on their range with the
same norm before using the real Hilbert space representation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open scoped InnerProductSpace

theorem riesz {τ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : ℝ} (x : τ → E) (m : τ → ℝ) (hc : 0 ≤ C)
    (h : ∀ (n : ℕ) (a : Fin n → ℝ) (b : Fin n → τ),
      (∑ i, a i * m (b i))^2 ≤ C * ‖∑ i, a i • x (b i)‖^2) :
    ∃ z : E, ‖z‖^2 ≤ C ∧ ∀ t, ⟪z,x t⟫_ℝ = m t := by
  let P := Finsupp.linearCombination ℝ x
  let M := Finsupp.linearCombination ℝ m
  have bound (p : τ →₀ ℝ) : ‖M p‖ ≤ Real.sqrt C * ‖P p‖ := by
    let e := (Fintype.equivFin p.support).symm
    have he {Y : Type} [AddCommMonoid Y] [Module ℝ Y] (v : τ → Y) :
        Finsupp.linearCombination ℝ v p = ∑ i, p (e i).val • v (e i).val := by
      rw [Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_attach p.support,
        ← Finset.univ_eq_attach]
      exact (Equiv.sum_comp e (fun i => p i.val • v i.val)).symm
    change ‖Finsupp.linearCombination ℝ m p‖ ≤ Real.sqrt C * ‖Finsupp.linearCombination ℝ x p‖
    rw [he,he,Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hc]
    exact h _ (fun i => p (e i).val) (fun i => (e i).val)
  have hk : P.rangeRestrict.ker ≤ M.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro p hp
    have h₀ := bound p
    rw [LinearMap.mem_ker.mp hp,norm_zero,mul_zero] at h₀
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h₀)
  let F : P.range →ₗ[ℝ] ℝ := LinearMap.liftOfSurjective P.surjective_rangeRestrict ⟨M,hk⟩
  have hf (p : τ →₀ ℝ) : F (P.rangeRestrict p) = M p :=
    LinearMap.equivOfSurjective_apply P.surjective_rangeRestrict hk
  have hb (y : P.range) : ‖F y‖ ≤ Real.sqrt C * ‖y‖ := by
    obtain ⟨p,rfl⟩ := P.surjective_rangeRestrict y
    rw [hf]
    exact bound p
  obtain ⟨φ,hφ,hn⟩ := exists_extension_norm_eq P.range (F.mkContinuous (Real.sqrt C) hb)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ,?_,fun t => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hn]
    exact (Real.le_sqrt (norm_nonneg _) hc).mp (F.mkContinuous_norm_le (Real.sqrt_nonneg C) hb)
  rw [InnerProductSpace.toDual_symm_apply]
  have he (p : τ →₀ ℝ) : φ (P p) = M p :=
    (hφ (P.rangeRestrict p)).trans (hf p)
  simpa only [P,M,Finsupp.linearCombination_single,one_smul] using he (Finsupp.single t 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
