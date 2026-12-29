module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Compact windows move a configuration derivative onto a separated
density. Shrinking the windows then reads the pointwise derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical QFTInfra.Foundation Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open Collision.Split (bump bump_at)
open FirstZero.Ball (integrate integrate_limit_open)
open scoped Topology

theorem integral_by_parts {n : ℕ} {U : Set (Config 2 n)} (hU : IsOpen U)
    {G f : Config 2 n → ℝ} (hG : ContDiffOn ℝ 1 G U) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hs : tsupport f ⊆ U) (u : Config 2 n) :
    -(∫ z, G z * fderiv ℝ f z u) = ∫ z, fderiv ℝ G z u * f z := by
  have hi {q : Config 2 n → ℝ} (hq : ContinuousOn q U) (hsub : tsupport q ⊆ tsupport f) :
      Integrable q :=
    (integrableOn_iff_integrable_of_support_subset ((subset_tsupport q).trans hsub)).mp
      ((hq.mono hs).integrableOn_compact hfc)
  have hdf : Continuous (fun z => fderiv ℝ f z u) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdG : ContinuousOn (fun z => fderiv ℝ G z u) U :=
    (hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := u)
    (hi (hdG.mul hf.continuous.continuousOn) tsupport_mul_subset_right)
    (hi (hG.continuousOn.mul hdf.continuousOn)
      (tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ u)))
    (hi (hG.continuousOn.mul hf.continuous.continuousOn) tsupport_mul_subset_right)
    (fun z hz => (hG.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt one_ne_zero)
    (fun z _ => hf.differentiable one_ne_zero z)
  rw [hp, neg_neg]

theorem bump_derivative_limit {n : ℕ} {Y : Config 2 n} (hY : Function.Injective Y)
    {G : Config 2 n → ℝ} (hG : ContDiffOn ℝ 1 G {y | Function.Injective y})
    (u : Config 2 n) :
    Tendsto (fun j : ℕ => -(∫ z, G z *
      fderiv ℝ (fun w : Config 2 n => ∏ k, bump (Y k) j (w k)) z u)) atTop
      (𝓝 (fderiv ℝ G Y u)) := by
  let U := {y : Config 2 n | Function.Injective y}
  let F (j : ℕ) (i : Fin n) := bump (Y i) j
  let f (j : ℕ) (z : Config 2 n) := ∏ i, F j i (z i)
  have hU : IsOpen U := isOpen_setOf_injective_config 2 n
  have hc : ContinuousOn (fun z => fderiv ℝ G z u) U :=
    (hG.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hL := integrate_limit_open (F := F) hU hc hY Rotation.radius_tendsto
    (fun j i => bump_at (Y i) j)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hY)
  refine hL.congr' ?_
  filter_upwards [Rotation.radius_tendsto.eventually_le_const hr] with j hj
  have hprod : tsupport (f j) ⊆ tsupport ⇑(Rotation.productTest (F j)) := by
    refine closure_mono fun z hz => Function.mem_support.mpr ?_
    rw [Rotation.productTest_apply]
    exact Complex.ofReal_ne_zero.mpr (Function.mem_support.mp hz)
  have hsub : tsupport (f j) ⊆ Metric.closedBall Y r := hprod.trans
    (Rotation.productTest_support hr.le (fun i => (bump_at (Y i) j).mono hj))
  have hfc : HasCompactSupport (f j) :=
    (isCompact_closedBall Y r).of_isClosed_subset (isClosed_tsupport _) hsub
  have hf : ContDiff ℝ 1 (f j) :=
    contDiff_prod fun i _ => ((F j i).smooth 1).comp (contDiff_apply ℝ _ i)
  exact (integral_by_parts hU hG hf hfc (hsub.trans hball) u).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
