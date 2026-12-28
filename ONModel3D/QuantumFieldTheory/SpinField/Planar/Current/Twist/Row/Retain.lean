module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

/-! The limiting clock law follows on the selected records of the
critical state. Its periodic realization uses only a finite accuracy
requirement at each dyadic scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (free_at_chi)

local notation "ν" => XY.freeState betaChi

variable {α τ : ℝ} {W : ℕ → Prop}

theorem Record.Prepared.clock (h : Record.Prepared ν α W)
    (hα : 0 < α) (hα' : α < 1/8) (M : ℕ) (hM : 16 ≤ M) :
    ∃ (ρ : ℝ) (r : Arrival.Demand), 0 ≤ ρ ∧ ρ < 3 ∧
      Supplied r ∧ (∀ v S, Arrival.Wide S r v → S.Bounds ν v) ∧
      Arrival.LimitOn ν α M ρ r W := by
  have hw := h.scope free_at_chi hα hα'
  obtain ⟨ρ,C,hρ,hρ',hC,ha,δ,hδ,hle,hs⟩ :=
    Local.exists_supplied free_at_chi hw hα hα' hM
  let r := Local.request ν δ
  have hr : Supplied r := fun v =>
    ⟨δ v,hδ v,fun _ hb hl hi hq => ⟨hb,hl,hi,hq⟩⟩
  have hb : ∀ᶠ v in atTop, W v → ∀ S : Arrival, S.Ready M v → S.Wide r v → S.Bounds ν v :=
    .of_forall fun _ _ _ _ hS => hS.1
  refine ⟨ρ,r,hρ,hρ',hr,fun _ _ hS => hS.1,?_⟩
  exact Arrival.limit_on free_at_chi hα hα' hρ hρ' hM hC ha hb
    (.of_forall fun v _ _ _ hS => hS.2.2.1.mono (hδ v) (hle v)) hs

theorem Record.Prepared.estimate (h : Record.Prepared ν α W)
    (hα : 0 < α) (hα' : α < 1/8) (hτ : 0 < τ) (hτ' : τ < 1) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ k₀ : ℕ in atTop, ∃ (δ : ℝ) (J : ℕ),
      0 < δ ∧ δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
        ∀ᶠ k : ℕ in atTop, Estimate W α τ K δ k₀ k J := by
  exact h.estimate_of_limit hα hα' hτ hτ' (h.clock hα hα')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
