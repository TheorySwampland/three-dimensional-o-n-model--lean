module

public import ONModel3D.StatisticalMechanics.Region
public import ONModel3D.StatisticalMechanics.BondTransform
import ONModel3D.StatisticalMechanics.Recovery

/-! Recovering an adjacent spin from the exponential kernel, then
removing a positive weight read on the recovered sites. See
center-plane/diamond.md, lines 22–26 and 36, and short.md, line 68. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ ν : Measure (SpinConfiguration N)}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set Site} {y : Site}

theorem agreesOn_insert_of_kernel (hβ : 0 < β)
    (h : ∀ F : C(SpinConfiguration N, ℝ), DependsOn (⇑F) U → ∀ v : Spin N,
      (∫ σ, F σ * bondKernel N β v (σ y) ∂μ) = ∫ σ, F σ * bondKernel N β v (σ y) ∂ν) :
    AgreesOn μ ν (insert y U) := by
  apply agreesOn_insert_of_products
  intro F hF f
  let p : C(SpinConfiguration N, Spin N) := ⟨fun σ => σ y, continuous_apply y⟩
  let L := (DotKernel.weighted (testIntegral μ - testIntegral ν) F).comp
    (ContinuousMap.compCLM ℝ ℝ p)
  have hL : L = 0 := by
    apply DotKernel.eq_zero_of_exp hβ (spinCoordinate_separates N)
    exact fun v => sub_eq_zero.mpr (h F hF v)
  apply sub_eq_zero.mp
  change L f = 0
  rw [hL, zero_apply]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem agreesOn_of_reweight (w : C(SpinConfiguration N, ℝ)) (hw : ∀ σ, 0 < w σ)
    (hd : DependsOn (⇑w) U) (ha : AgreesOn (reweight μ w) (reweight ν w) U) :
    AgreesOn μ ν U := by
  intro F hF
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => F σ / w σ, F.continuous.div w.continuous fun σ => (hw σ).ne'⟩
  have hg : DependsOn (⇑G) U := by
    intro σ τ he
    exact congrArg₂ (· / ·) (hF he) (hd he)
  have he := ha G hg
  have hc (σ) : G σ * w σ = F σ := div_mul_cancel₀ _ (hw σ).ne'
  simpa only [integral_reweight (fun σ => (hw σ).le), hc] using he

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
