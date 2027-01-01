module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Derivative
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The differentiated readings are uniformly bounded on an open
interval. The derivative identity therefore extends from test sources
to their closed real span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} {x y : E} {a t C : ℝ} {d : ℂ}
    {L D : ℝ → E →L[ℝ] ℂ}

private theorem pointwise {X : Set E} (ho : IsOpen U) (hx : x ∈ closure (X : Set E))
    (hX : ∀ y ∈ X, ∀ t ∈ U, HasDerivAt (fun s => L s y) (D t y) t)
    (hD : ∀ t ∈ U, ‖D t‖ ≤ C) (ht : t ∈ U) :
    HasDerivAt (fun s => L s x) (D t x) t := by
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp hx
  have he : Tendsto (fun n => C*‖v n-x‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((hl.sub (tendsto_const_nhds (x := x))).norm.const_mul C)
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun n s => L s (v n))
    (f' := fun n s => D s (v n)) (g' := fun s => D s x) ho ?_
    (.of_forall fun n => hX _ (hv n)) (fun s _ => (L s).continuous.continuousAt.tendsto.comp hl) ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn s hs
  rw [dist_comm,dist_eq_norm,← map_sub]
  exact ((D s).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right (hD s hs)
    (norm_nonneg _)).trans_lt hn)

theorem extend {X : Set E} (ho : IsOpen U) (hx : x ∈ (Submodule.span ℝ X).topologicalClosure)
    (hX : ∀ y ∈ X, ∀ t ∈ U, HasDerivAt (fun s => L s y) (D t y) t)
    (hD : ∀ t ∈ U, ‖D t‖ ≤ C) (ht : t ∈ U) :
    HasDerivAt (fun s => L s x) (D t x) t := by
  refine pointwise (X := (Submodule.span ℝ X : Set E)) ho hx ?_ hD ht
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact hX z hz
  | zero =>
      intro t _
      simp only [map_zero]
      exact hasDerivAt_const _ _
  | add x y _ _ h₁ h₂ =>
      intro t ht
      simp only [map_add]
      exact (h₁ t ht).fun_add (h₂ t ht)
  | smul c x _ h =>
      intro t ht
      simp only [map_smul]
      exact (h t ht).fun_const_smul c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
