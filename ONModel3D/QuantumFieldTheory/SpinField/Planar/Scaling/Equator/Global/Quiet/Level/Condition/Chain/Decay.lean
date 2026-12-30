module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Chain.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Chain.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Conditional information decays faster than any fixed inverse
power if the transverse correlations do so. Only a polynomial budget
for the local strength of the source is needed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Sheet (Thin)
open Block (energy Wing Suppressed)
open Turn (ensemble tilted)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

/-- Choose the block radius R after the separation parameter L and
before choosing the volume or the actual records. -/
theorem decay (hμ : IsFreeBoundaryState betaChi μ) (hB : 0 ≤ B) (p k : ℕ) :
    ∃ d : ℕ, ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {Λ : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ} {m : ℝ} {N : ℕ} {a b : Site} {P S Q : Finset Site},
      (L^(p+k+2))^2*R ≤ N → (N:ℝ) ≤ 2*(L^(p+k+2))^2*R →
      Isolated o f → 0 ≤ f → 0 ≤ m → energy μ m N ≤ L^p →
      P ⊆ move a (box N) → Q ⊆ move b (box N) → S ∪ P ∪ Q ⊆ Λ →
      (∀ J ⊆ S ∪ P ∪ Q, Thin J B) →
      (∀ c ∈ P, Wing o f m R c) → (∀ y ∈ Q, Wing o f m R y) →
      (∀ c ∈ P, ∀ y ∈ Q, 12*(R:ℝ)+1 < dist c y) →
      (∀ c ∈ P, ∀ y ∈ Q, Suppressed f R c y (1 / L^d)) →
      Equator.Prior.cmi (ensemble (tilted f)) S P Q ≤ 1 / L^k := by
  obtain ⟨D,C,ν,a⟩ := Window.Bridge.calibration_of_twist hμ Current.bounded_twist
  obtain ⟨e,A,_,h⟩ := packed hμ hB
  have ht : Tendsto (fun L : ℝ => (L^(p+k+2))^9) atTop atTop :=
    (tendsto_pow_atTop (by decide : (9:ℕ) ≠ 0)).comp (tendsto_pow_atTop (by omega : p+k+2 ≠ 0))
  refine ⟨(p+k+2)*9*e,?_⟩
  filter_upwards [ht.eventually h,power a B A p k] with L hL hg
  filter_upwards [hL,eventually_ge_atTop 1] with R hr hR
  intro Λ o f m N a b P S Q h₁ h₂ hi hf hm hE hp hq hs hh hc hy hcy hT
  obtain ⟨hr',he,hl⟩ := hg le_rfl hR h₁ h₂ hE
  rw [pow_mul L _ e,pow_mul L _ 9] at hT
  exact (hr hi hf hm he hr' hp hq hs hh hc hy hcy hT).trans hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Chain
end
