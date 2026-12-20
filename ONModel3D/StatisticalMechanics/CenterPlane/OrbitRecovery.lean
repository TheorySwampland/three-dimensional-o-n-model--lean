module

public import ONModel3D.StatisticalMechanics.CenterPlane.Orbit
public import ONModel3D.StatisticalMechanics.CenterPlane.KernelRecovery
import ONModel3D.StatisticalMechanics.Recovery

/-! Removing the spin-dependent input in center-plane/short.md, line 68,
and center-plane/diamond.md, lines 22–26. The weighted difference of the
two integrals is continuous for uniform approximation of the kernel. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : Measure (SpinConfiguration N)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {x y : Site} {U : Set Site} {k : Fin 3}

theorem agreesOn_insert_of_rotated (hβ : 0 < β) (hx : x ∈ U)
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn F U → ∀ u : Rot N,
      (∫ σ, F σ * bondKernel N β (rotateSpin u (σ x)) (σ y) ∂μ) =
        ∫ σ, F σ * bondKernel N β (rotateSpin u (σ x)) (σ y) ∂ν) :
    AgreesOn μ ν (insert y U) := by
  apply agreesOn_insert_of_kernel hβ
  intro F hF v
  let L := DotKernel.weighted (testIntegral μ - testIntegral ν) F
  let T : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => bondKernel N β v (σ y), (bondKernel N β v).continuous.comp (continuous_apply y)⟩
  apply sub_eq_zero.mp
  change L T = 0
  have hz : IsClosed {G | L G = 0} := isClosed_eq L.continuous continuous_const
  apply hz.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, w, hw⟩ := exists_orbit_approximation β v (half_pos hε)
  let W (u : Rot N) : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => w u (σ x), (w u).continuous.comp (continuous_apply x)⟩
  let K (u : Rot N) : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => bondKernel N β (rotateSpin u (σ x)) (σ y),
      (((bondKernel N β).continuous.comp ((rotateSpin u).continuous.comp
        (continuous_apply x))).eval (continuous_apply y))⟩
  refine ⟨∑ u ∈ s, W u * K u, ?_, ?_⟩
  · change L _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hd : DependsOn (⇑(F * W u)) U := by
      intro σ τ he
      change F σ * w u (σ x) = F τ * w u (τ x)
      rw [hF he, he x hx]
    unfold L
    rw [DotKernel.weighted_apply, ← mul_assoc]
    exact sub_eq_zero.mpr (h (F * W u) hd u)
  · rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun σ => ?_)
      (half_lt_self hε)
    rw [ContinuousMap.sub_apply, ContinuousMap.sum_apply, Real.norm_eq_abs]
    exact hw (σ x) (σ y)

theorem agreesOn_insert_of_normal (hβ : 0 < β) (hx : x ∈ U)
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn F U → ∀ u : Rot N,
      (∫ σ, F σ * normalWeight β k x u σ ∂μ) =
        ∫ σ, F σ * normalWeight β k x u σ ∂ν) :
    AgreesOn μ ν (insert (x + Pi.single k 1) U) := by
  let y := x + Pi.single k 1
  let w : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => Real.exp (-(β * ⟪(σ x).val, (σ y).val⟫_ℝ)),
      (continuous_const.mul ((continuous_subtypeVal.comp (continuous_apply x)).inner
        (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply y)))).neg.rexp⟩
  have hp (σ) : 0 < w σ := Real.exp_pos _
  have hd : DependsOn (⇑w) (insert y U) := by
    intro σ τ he
    simp only [w, ContinuousMap.coe_mk, he x (Set.mem_insert_of_mem _ hx),
      he y (Set.mem_insert _ _)]
  apply agreesOn_of_reweight w hp hd
  apply agreesOn_insert_of_rotated hβ hx
  intro F hF u
  have he (σ : SpinConfiguration N) :
      bondKernel N β (rotateSpin u (σ x)) (σ y) * w σ = normalWeight β k x u σ := by
    simp only [bondKernel_apply, w, ContinuousMap.coe_mk, ← Real.exp_add,
      normalWeight_apply, inner_sub_left, mul_sub, y]
    rw [sub_eq_add_neg]
  rw [integral_reweight (fun σ => (hp σ).le), integral_reweight (fun σ => (hp σ).le)]
  simp only [mul_assoc, he]
  exact h F hF u

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
