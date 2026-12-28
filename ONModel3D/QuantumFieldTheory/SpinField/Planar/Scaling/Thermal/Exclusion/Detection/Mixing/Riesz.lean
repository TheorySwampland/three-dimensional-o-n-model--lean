module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Chart
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Recover the first radial vector from a bound on exterior tests
on a dense subset of the physical space. Neither an inverse for the
terminal contraction nor any bound on its inverse is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : H →L[ℝ] H} {η : H} {K : ℝ}

theorem pull_dense (hs : Function.Injective S) : DenseRange (adjoint S) := by
  change Dense ((adjoint S).range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    ContinuousLinearMap.orthogonal_range,ContinuousLinearMap.adjoint_adjoint]
  exact LinearMap.ker_eq_bot.mpr hs

theorem recover (hs : Function.Injective S) (hk : 0 ≤ K) {Z : Set H} (hz : Dense Z)
    (h : ∀ z ∈ Z, |⟪η,z⟫_ℝ| ≤ K * ‖adjoint S z‖) :
    ∃ x : H, ‖x‖ ≤ K ∧ S x = η := by
  let f := (InnerProductSpace.toDual ℝ H η).toLinearMap
  let g := (adjoint S).toLinearMap
  have hg : DenseRange g := pull_dense hs
  have hf (z) : ‖f z‖ ≤ K * ‖g z‖ := by
    change ‖⟪η,z⟫_ℝ‖ ≤ K * ‖adjoint S z‖
    rw [Real.norm_eq_abs]
    have hc : IsClosed {z : H | |⟪η,z⟫_ℝ| ≤ K * ‖adjoint S z‖} :=
      isClosed_le (continuous_const.inner continuous_id).abs
        (continuous_const.mul (adjoint S).continuous.norm)
    exact closure_minimal (fun z h' => h z h') hc (hz z)
  let φ := f.extendOfNorm g
  let e := InnerProductSpace.toDual ℝ H
  refine ⟨e.symm φ,?_,ext_inner_right ℝ fun z => ?_⟩
  · rw [e.symm.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hg hk hf
  rw [← S.adjoint_inner_right,InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq hg ⟨K,hf⟩ z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
