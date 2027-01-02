module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Tube
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A bounded vector-valued orbit that is holomorphic after an injective
self-adjoint contraction is weakly holomorphic before contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Complex Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε a : ℝ} {F G : ℂ → ℂ}

theorem approximate {A : H →L[ℂ] H} (hs : ∀ x y, ⟪x,A y⟫_ℂ = ⟪A x,y⟫_ℂ)
    (hi : Function.Injective A) (x : H) :
    ∃ v : ℕ → H, Tendsto (fun n => A (v n)) atTop (𝓝 x) := by
  have hA : A.adjoint = A := by
    refine ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left,hs]
  have ht : A.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,ContinuousLinearMap.orthogonal_range,
      hA,LinearMap.ker_eq_bot.mpr hi,Submodule.bot_orthogonal_eq_top]
  have hx : x ∈ A.range.topologicalClosure := by rw [ht]; exact Submodule.mem_top
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (A.range : Set H) from hx)
  choose v hv using hu
  exact ⟨v,hl.congr (fun n => (hv n).symm)⟩

theorem weak {A : H →L[ℂ] H} {Y : ℂ → H} {D : Set ℂ} {C : ℝ}
    (hs : ∀ x y, ⟪x,A y⟫_ℂ = ⟪A x,y⟫_ℂ) (hi : Function.Injective A)
    (ho : IsOpen D) (hb : ∀ z ∈ D, ‖Y z‖ ≤ C) (hd : DifferentiableOn ℂ (A ∘ Y) D)
    (x : H) : DifferentiableOn ℂ (fun z => ⟪x,Y z⟫_ℂ) D := by
  obtain ⟨v,hv⟩ := approximate hs hi x
  let f (n : ℕ) (z : ℂ) := ⟪v n,A (Y z)⟫_ℂ
  have hl : TendstoUniformlyOn f (fun z => ⟪x,Y z⟫_ℂ) atTop D := by
    have he : Tendsto (fun n => ‖A (v n)-x‖*C) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_mul] using (hv.sub_const x).norm.mul_const C
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [he.eventually (gt_mem_nhds hδ)] with n hn z hz
    dsimp only [f]
    rw [dist_comm,dist_eq_norm,hs,← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (hb _ hz) (norm_nonneg _)).trans_lt hn)
  exact hl.tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (innerSL ℂ (v n)).differentiable.comp_differentiableOn hd) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
