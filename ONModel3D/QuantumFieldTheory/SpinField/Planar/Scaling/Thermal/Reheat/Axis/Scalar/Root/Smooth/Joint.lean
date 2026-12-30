module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A jointly continuous function of two variables with a uniform quadratic
Taylor bound in each variable is continuously differentiable on the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Metric Set Filter
open scoped Topology Uniformity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear part with a uniform quadratic remainder in the first variable. -/
def Quadratic (g : E → E → ℝ) (A : E → E → E →L[ℝ] ℝ) (r M : ℝ) : Prop :=
  ∀ u v h : E, ‖u‖ < r → ‖v‖ < r → ‖h‖ < r → |g (u+h) v - g u v - A u v h| ≤ M * ‖h‖^2

theorem Quadratic.continuousOn [FiniteDimensional ℝ E] {g : E → E → ℝ} {A : E → E → E →L[ℝ] ℝ}
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hA : Quadratic g A r M)
    (hg : ContinuousOn (fun p : E × E => g p.1 p.2) (ball 0 (2*r) ×ˢ ball 0 (2*r))) :
    ContinuousOn (fun p : E × E => A p.1 p.2) (ball 0 r ×ˢ ball 0 r) := by
  refine continuousOn_clm_apply.mpr fun h => ?_
  refine continuousOn_of_uniform_approx_of_continuousOn fun U hU => ?_
  obtain ⟨ε,hε,hU⟩ := Metric.mem_uniformity_dist.mp hU
  let s := min (r/(2*(‖h‖+1))) (ε/(2*(M*‖h‖^2+1)))
  have hs : 0 < s := by positivity
  have hs₁ : s*‖h‖ < r := by
    have h₁ : s*(‖h‖+1) ≤ r/2 := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
      field_simp
    nlinarith [norm_nonneg h]
  have hs₂ : s*(M*‖h‖^2) < ε := by
    have h₁ : s*(M*‖h‖^2+1) ≤ ε/2 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    nlinarith
  refine ⟨fun p => (g (p.1+s•h) p.2 - g p.1 p.2)/s,?_,?_⟩
  · have hm : MapsTo (fun p : E × E => (p.1+s•h,p.2)) (ball 0 r ×ˢ ball 0 r)
        (ball 0 (2*r) ×ˢ ball 0 (2*r)) := fun p hp => by
      obtain ⟨h₁,h₂⟩ := hp
      rw [mem_ball_zero_iff] at h₁ h₂
      refine ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt ?_),
        mem_ball_zero_iff.mpr (by linarith)⟩
      rw [norm_smul,Real.norm_of_nonneg hs.le]
      linarith
    have hsub : ball (0:E) r ×ˢ ball (0:E) r ⊆ ball 0 (2*r) ×ˢ ball 0 (2*r) :=
      prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
    exact ((hg.comp (by fun_prop) hm).sub (hg.mono hsub)).div_const s
  · rintro ⟨u,v⟩ ⟨hu,hv⟩
    rw [mem_ball_zero_iff] at hu hv
    apply hU
    have hh := hA u v (s•h) hu hv (by rw [norm_smul,Real.norm_of_nonneg hs.le]; exact hs₁)
    rw [map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg hs.le,mul_pow] at hh
    rw [Real.dist_eq,abs_sub_comm]
    have he : (g (u+s•h) v - g u v)/s - A u v h = (g (u+s•h) v - g u v - s * A u v h)/s := by
      field_simp
    dsimp only
    rw [he,abs_div,abs_of_pos hs,div_lt_iff₀ hs]
    refine hh.trans_lt ?_
    nlinarith

/-- Continuous differentiability on the diagonal. -/
theorem contDiffAt_diagonal [FiniteDimensional ℝ E] {g : E → E → ℝ}
    {A B : E → E → E →L[ℝ] ℝ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hA : Quadratic g A r M)
    (hB : Quadratic (fun v u => g u v) B r M)
    (hg : ContinuousOn (fun p : E × E => g p.1 p.2) (ball 0 (2*r) ×ˢ ball 0 (2*r))) :
    ContDiffAt ℝ 1 (fun u => g u u) 0 := by
  have hcA := hA.continuousOn hr hM hg
  have hcB := hB.continuousOn hr hM (hg.comp continuous_swap.continuousOn fun p hp => ⟨hp.2,hp.1⟩)
  have hd : ContinuousOn (fun u : E => (u,u)) (ball 0 r) := by fun_prop
  refine contDiffAt_one_iff.mpr ⟨fun u => A u u + B u u,ball 0 r,ball_mem_nhds 0 hr,
    (hcA.comp hd fun u hu => ⟨hu,hu⟩).add (hcB.comp hd fun u hu => ⟨hu,hu⟩),fun u hu => ?_⟩
  have hu' := mem_ball_zero_iff.mp hu
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hB₀ : Tendsto (fun h : E => ‖B u (u+h) - B u u‖) (𝓝 0) (𝓝 0) := by
    have h₁ := (hcB (u,u) ⟨hu,hu⟩).continuousAt (prod_mem_nhds (isOpen_ball.mem_nhds hu)
      (isOpen_ball.mem_nhds hu))
    have h₂ : Tendsto (fun h : E => (u,u+h)) (𝓝 0) (𝓝 (u,u)) := by
      have : Continuous fun h : E => (u,u+h) := by fun_prop
      simpa using this.tendsto 0
    simpa using ((h₁.tendsto.comp h₂).sub_const (B u u)).norm
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hsmall : ∀ᶠ h : E in 𝓝 0, 2*M*‖h‖ ≤ ε/2 := by
    have : Tendsto (fun h : E => 2*M*‖h‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun h : E => 2*M*‖h‖ := by fun_prop
      simpa using hc.tendsto 0
    exact this.eventually_le_const (half_pos hε)
  have hball : ∀ᶠ h : E in 𝓝 0, ‖h‖ < r - ‖u‖ := by
    filter_upwards [ball_mem_nhds (0:E) (sub_pos.mpr hu')] with h hh
    exact mem_ball_zero_iff.mp hh
  filter_upwards [hB₀.eventually_le_const (half_pos hε),hsmall,hball] with h h₁ h₂ h₃
  have hh : ‖h‖ < r := by linarith [norm_nonneg u]
  have huh : ‖u+h‖ < r := (norm_add_le _ _).trans_lt (by linarith)
  have e₁ := hB u (u+h) h hu' huh hh
  have e₂ := hA u u h hu' hu' hh
  have e₃ : |(B u (u+h) - B u u) h| ≤ ε/2*‖h‖ :=
    ((B u (u+h) - B u u).le_opNorm h).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg h))
  rw [Real.norm_eq_abs]
  have he : g (u+h) (u+h) - g u u - (A u u + B u u) h =
      (g (u+h) (u+h) - g (u+h) u - B u (u+h) h) + (g (u+h) u - g u u - A u u h) +
        (B u (u+h) - B u u) h := by
    simp only [add_apply,_root_.sub_apply]
    ring
  rw [he]
  refine (abs_add_three _ _ _).trans ?_
  dsimp only at e₁
  nlinarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg h)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
