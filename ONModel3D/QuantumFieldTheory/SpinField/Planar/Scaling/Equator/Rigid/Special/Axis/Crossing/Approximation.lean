module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Marginal
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Compact continuous tests in the joint spectral variables suffice
for identifying the vacuum modular motion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open Filter MeasureTheory UniqueCFT.Modular
open Critical.Rotation (EnergyPoint)
open scoped Topology

variable {σ : Measure EnergyPoint} [IsLocallyFiniteMeasure σ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {v w : ℝ → Lp ℂ 2 σ} {C : ℝ} {S : StandardSubspace E} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}

theorem compact_tests (hv : ∀ t, ‖v t‖ ≤ C) (hw : ∀ t, ‖w t‖ ≤ C)
    (hl : ∀ t, J (v t) ∈ S.toClosedSubmodule)
    (hu : ∀ t, J (w t) ∈ S.toClosedSubmodule.symplComp)
    (h : ∀ (Y : EnergyPoint → ℂ), Continuous Y → HasCompactSupport Y →
      ∀ x : Lp ℂ 2 σ, ⇑x =ᵐ[σ] Y → ∃ F, Sample v w x F) (s : ℝ) :
    motion S s (J (v 0)) = J (v s) := by
  refine identify hv hw hl hu (fun x => ?_) s
  have hx : x ∈ closure {y | ∃ F, Sample v w y F} := by
    refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).mpr fun ε hε => ?_
    obtain ⟨g,hg,he,hc,hm⟩ := (Lp.memLp x).exists_hasCompactSupport_eLpNorm_sub_le
      (by simp) hε.ne'
    refine ⟨hm.toLp _, h g hc hg _ hm.coeFn_toLp, ?_⟩
    rwa [Metric.mem_closedEBall',← Lp.toLp_coeFn x (Lp.memLp x),Lp.edist_toLp_toLp]
  obtain ⟨X,hX,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose A hA using hX
  exact ⟨X,A,ht,hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
