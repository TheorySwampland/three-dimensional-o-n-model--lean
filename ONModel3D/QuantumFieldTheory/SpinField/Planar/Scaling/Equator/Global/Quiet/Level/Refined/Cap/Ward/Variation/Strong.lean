module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Order.LiminfLimsup

/-! Strong operator convergence along a punctured interval permits a
moving test vector and gives operator-norm convergence after
multiplication by a vanishing scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Filter Set
open scoped Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A B : ℝ → E →L[ℝ] E} {a b : E →L[ℝ] E} {x : ℝ → E} {y : E}
local notation "L₀" => 𝓝[≠] (0:ℝ)

def Strong (A : ℝ → E →L[ℝ] E) (a : E →L[ℝ] E) :=
  ∀ z, Tendsto (fun t => A t z) L₀ (𝓝 (a z))

theorem Strong.bounded (h : Strong A a) {u : ℕ → ℝ} (hu : Tendsto u atTop L₀) :
    ∃ C : ℝ, ∀ n, ‖A (u n)‖ ≤ C := by
  refine banach_steinhaus (g := fun n => A (u n)) ?_
  intro z
  obtain ⟨C,hC⟩ := ((h z).comp hu).norm.bddAbove_range
  exact ⟨C,fun n => hC (mem_range_self n)⟩

theorem Strong.moving (h : Strong A a) (hx : Tendsto x L₀ (𝓝 y)) :
    Tendsto (fun t => A t (x t)) L₀ (𝓝 (a y)) := by
  suffices he : Tendsto (fun t => A t (x t-y)) L₀ (𝓝 0) by
    simpa only [map_sub,sub_add_cancel,zero_add] using he.add (h y)
  refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
  obtain ⟨C,hC⟩ := h.bounded hu
  have hl : Tendsto (fun n => C * ‖x (u n)-y‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero,mul_zero] using ((hx.comp hu).sub_const y).norm.const_mul C
  exact squeeze_zero_norm' (.of_forall fun n => ((A (u n)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) hl

theorem Strong.small (h : Strong A a) :
    Tendsto (fun t => t • A t) L₀ (𝓝 0) := by
  refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
  obtain ⟨C,hC⟩ := h.bounded hu
  have ht : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  have hl : Tendsto (fun n => ‖u n‖*C) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using ht.norm.mul_const C
  refine squeeze_zero_norm' (.of_forall fun n => ?_) hl
  exact (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
