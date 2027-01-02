module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Chart

/-! For continuous separated compact moment densities, reflection positivity and Euclidean covariance imply joint analyticity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Fixed.Construction (isOpen_injective_config)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationConfigEquiv)
open Filter
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hm : Collision.HasProducts Q) (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})
    (hp : PlanePositive Q) (hk : Conformal K Δ)

include hm hr hs hp hk

theorem analytic_of_positive (n : ℕ) (c : Fin n → Fin 2) :
    AnalyticOnNhd ℝ (K n c) {x | Function.Injective x} := by
  intro x hx
  obtain ⟨U,hU,hg⟩ := Smooth.generic hx
  let A : Config 2 n ≃L[ℝ] Config 2 n := rotationConfigEquiv U hU
  have ha : AnalyticAt ℝ (K n c) (A x) := Smooth.ordered hr hs hk hm hp c hg
  apply (ha.comp (A.analyticAt x)).congr
  filter_upwards [(isOpen_injective_config n).mem_nhds hx] with y hy
  simpa only [Function.comp_apply,A,add_zero,
    ConstructiveQFT.Model.Ising3D.ScalingLimit.rotationConfigEquiv_apply] using
    Smooth.rigid hk U hU 0 c hy

theorem smooth_of_positive : Smooth K :=
  fun n c x hx => (analytic_of_positive hm hr hs hp hk n c x hx).contDiffAt.contDiffWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
end
