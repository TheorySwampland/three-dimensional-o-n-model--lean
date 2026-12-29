module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Filter
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.Linarith

/-! A finite band slightly above one energy already supplies the gap
needed for slow orbits. The admissible growth depends on this band. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Set Real Module.End Threshold Threshold.Transport
open Threshold.Transport.Cut (Heat)
open scoped RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}

theorem Still.of_band (hT : Heat T) (hpos : ∀ v, 0 ≤ ⟪T v,v⟫) (L : ℝ)
    [FiniteDimensional ℝ (band T (L+1))] :
    ∃ γ₀ > (0:ℝ), ∀ γ, 0 ≤ γ → γ ≤ γ₀ → Still ((exp (-L))⁻¹ • T) γ := by
  let A : Module.End ℝ (band T (L+1)) :=
    T.toLinearMap.restrict (Cut.band_invariant T (L+1))
  let D : Set ℝ := {d | A.HasEigenvalue (exp (-d))}
  have hD : D.Finite :=
    A.finite_hasEigenvalue.preimage (Real.exp_injective.comp neg_injective).injOn
  let S : Set ℝ := D \ {L}
  have hS : IsClosed S := (hD.subset sdiff_subset).isClosed
  have hL : L ∈ Sᶜ := by simp [S]
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hS.isOpen_compl.mem_nhds hL)
  refine ⟨min 1 (ε/2),lt_min one_pos (half_pos hε),fun γ hγ hγ' => ?_⟩
  refine Still.of_gap hT hpos (Real.exp_pos _) hγ fun e h₁ h₂ v hv hn => ?_
  have he : 0 < e := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le h₁
  let d := -log e
  have hd : exp (-d) = e := by unfold d; rw [neg_neg,Real.exp_log he]
  rw [← Real.exp_add] at h₁ h₂
  have h₃ : |d-L| ≤ γ := by
    rw [← hd,Real.exp_le_exp] at h₁ h₂
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hd' : d ≤ L+1 := by linarith only [(abs_le.mp h₃).2,hγ'.trans (min_le_left _ _)]
  have hmem : v ∈ level T d := by
    change v ∈ eigenspace T.toLinearMap (exp (-d))
    rw [hd]
    exact mem_eigenspace_iff.mpr hv
  let u : band T (L+1) := ⟨v,level_le_band hd' hmem⟩
  have hu : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hAu : u ∈ eigenspace A (exp (-d)) := by
    apply mem_eigenspace_iff.mpr
    apply Subtype.ext
    exact mem_eigenspace_iff.mp hmem
  have hdD : d ∈ D := hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.mpr ⟨hAu,hu⟩)
  have hnear : d ∈ Metric.ball L ε := by
    rw [Metric.mem_ball,Real.dist_eq]
    exact (h₃.trans (hγ'.trans (min_le_right _ _))).trans_lt (half_lt_self hε)
  by_contra hne
  have hne' : d ≠ L := fun h => hne (by rw [← hd,h])
  exact hball hnear ⟨hdD,by simpa only [mem_singleton_iff] using hne'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
