module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Simultaneous estimates on the two harmonics of every translated
wired box. The constants are chosen on the critical lattice before
either the inner or the outer radius is specified. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open NonGaussian StatisticalMechanics
open Plan.Scale

variable {ν : State} {α C : ℝ}

theorem rates_of_growth (a : Growth ν α C) :
    ∃ K H : ℝ, 1 ≤ K ∧ 0 < H ∧
      (∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.FirstRate ν o s d K) ∧
      ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.SecondRate ν o s d H := by
  obtain ⟨K,hK,h₁⟩ := first_of_twist a Current.bounded_twist
  obtain ⟨H,hH,h₂⟩ := Pair.uniform a
  exact ⟨K,H,hK,hH,h₁,h₂⟩

theorem rates (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K H : ℝ, 1 ≤ K ∧ 0 < H ∧
      (∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.FirstRate ν o s d K) ∧
      ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.SecondRate ν o s d H := by
  obtain ⟨α,C,a⟩ :=
    growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  exact rates_of_growth a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
