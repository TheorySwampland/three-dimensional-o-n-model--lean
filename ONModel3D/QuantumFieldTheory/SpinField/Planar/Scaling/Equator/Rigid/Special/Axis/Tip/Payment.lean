module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Allowance

/-! Share the lower boundary cost between the rate perturbation and the local remainder. Separate slopes suffice even at the endpoints of the core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

theorem payment {ε : ℝ} (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ {D F Z : ℝ → ℝ} {a b : ℝ}, 0 < a → 0 < b →
      (∀ s, Z s ≤ Z 0) →
      (∀ s, |D s| ≤ η ∧ |deriv D s| ≤ η ∧ |deriv (deriv D) s| ≤ η ∧
        DifferentiableAt ℝ D s ∧ DifferentiableAt ℝ (deriv D) s) →
      (∀ t, |F t| ≤ η) →
      (∀ t, |t| ≤ 1 → |deriv F t| ≤ η ∧ |deriv (deriv F) t| ≤ η ∧
        DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ (deriv F) t) →
      ∃ c : ℝ, |c| ≤ ε ∧ ∀ t : ℝ,
        let H := fun u => Z (logRate a b u) + D (logRate a b u) + F u
        H t ≤ H 0 + c*Strip.base t + ε * Strip.base t^2 := by
  obtain ⟨δ,hd,h⟩ := allowance (half_pos he)
  let η := δ/4
  have hm : η ≤ δ := by unfold η; linarith only [hd]
  have hm' : η+η ≤ δ := by unfold η; linarith only [hd]
  refine ⟨η,by unfold η; positivity,?_⟩
  intro D F Z a b ha hb hZ hD hF hF'
  obtain ⟨d,hd',hd₂⟩ := h (D ∘ logRate a b) (fun t => (hD _).1.trans hm) (by
    intro t _
    obtain ⟨h₁,h₂,h₃⟩ := compose_error ha hb hD t
    exact ⟨h₁.trans hm,h₂.trans hm',h₃⟩)
  obtain ⟨f,hf,hf'⟩ := h F (fun t => (hF t).trans hm) (by
    intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := hF' t ht
    exact ⟨h₁.trans hm,h₂.trans hm,h₃⟩)
  refine ⟨d+f,(abs_add_le _ _).trans ((add_le_add hd' hf).trans_eq (add_halves ε)),?_⟩
  intro t H
  have hz := hZ (logRate a b t)
  have hv := hd₂ t
  simp only [Function.comp_apply,logRate_zero ha hb] at hv
  unfold H
  rw [logRate_zero ha hb]
  linarith only [hz,hv,hf' t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
