module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Prefix

/-! # Uniform convergence from summable mixed differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Finset Filter

variable {ι E U : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {f : (ι → ℕ) → U → E}

/-- All coordinates tend to infinity independently and the auxiliary
parameter is uniform. The limit is the sum of the mixed differences. -/
theorem tendstoUniformly_tsum_D (a : List ι) (ha : a.Nodup) (hall : ∀ i, i ∈ a)
    (h : Dominated (applyList (a.map (fun i => (i,(1:ℝ)))) f)) :
    TendstoUniformly f (fun u => ∑' n, applyList (a.map (fun i => (i,(1:ℝ)))) f n u) atTop := by
  obtain ⟨b,hb,hu⟩ := h
  have ht := tendstoUniformly_tsum hb hu
  intro v hv
  filter_upwards [tendsto_finset_Iic_atTop_atTop.eventually (ht v hv)] with n hn u
  have he := congrFun (sum_Iic a ha hall f n) u
  have hp := (Finset.sum_apply (M := fun _ : U => E) u (Iic n)
    (applyList (a.map (fun i => (i,(1:ℝ)))) f)).symm.trans he
  rw [← hp]
  exact hn u

theorem uniform_limit (a : List ι) (ha : a.Nodup) (hall : ∀ i, i ∈ a)
    (h : Dominated (applyList (a.map (fun i => (i,(1:ℝ)))) f)) :
    ∃ g, TendstoUniformly f g atTop := ⟨_,tendstoUniformly_tsum_D a ha hall h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
