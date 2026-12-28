module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Launch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Tail

/-! Choose the even order before considering the scale ratio. The
resulting bound is uniform over all parent walls on every active
level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open Filter Plan.Scale

theorem eventually_ready {ν : State} {α h K H : ℝ}
    (ha : 0 < α) (hh : 0 < h) (ht : Current.BoundedTwist) (hk : 1 ≤ K) (hH : 0 ≤ H)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → FirstRate ν o l d K)
    (h₂ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → SecondRate ν o l d H)
    (he : ∀ p : ℕ, Even p → p ≠ 0 → ∃ A B : ℝ, Estimates ν p A B) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, Ready ν α C K h N := by
  obtain ⟨p,hp,hp',hr⟩ := even_order ha hh 49
  obtain ⟨M,hm,hdm⟩ := local_domination ht
  obtain ⟨A,B,hAB⟩ := he p hp hp'
  filter_upwards [eventually_trial ha hh C (4 * C * K), hr (M * constant A B C H K)] with N u hu
  exact ready_of_rates u hk hH hm hdm h₁ h₂ hp hp' hAB hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
