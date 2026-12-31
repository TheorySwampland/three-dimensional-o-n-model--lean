module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Mark

/-! Uniform scalar bounds over arbitrary parameter sets, including continuous factors on a closed interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

variable {ι P : Type*} [Fintype ι] {f g : P → ℝ}

def Limited (f : P → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |f p| ≤ C

namespace Limited

theorem const (x : ℝ) : Limited (fun _ : P => x) :=
  ⟨|x|,abs_nonneg _,fun _ => le_rfl⟩

theorem mul (hf : Limited f) (hg : Limited g) : Limited fun p => f p * g p := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  exact ⟨C*D,mul_nonneg hC hD,fun p =>
    (abs_mul _ _).trans_le (mul_le_mul (h p) (k p) (abs_nonneg _) hC)⟩

theorem sum {x : ι → P → ℝ} (h : ∀ i, Limited (x i)) :
    Limited fun p => ∑ i, x i p := by
  unfold Limited at h
  choose c hc hb using h
  refine ⟨∑ i, c i,Finset.sum_nonneg fun i _ => hc i,fun p => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i p)

theorem interval {x : P → ℝ} {a b : ℝ} (h : ∀ p, x p ∈ Set.Icc a b)
    {v : ℝ → ℝ} (hv : Continuous v) : Limited fun p => v (x p) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc a b) hv.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun p => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC _ (h p)).trans (le_max_left _ _)

end Limited

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
