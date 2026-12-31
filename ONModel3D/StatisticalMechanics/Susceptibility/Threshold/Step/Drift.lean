module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Input

/-! A common local norm bound for the remote functional and its translates.
Controlling the change of the distant detector avoids taking any spatial
difference of the central insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open Filter Synchronous PhaseDiagram Direction Determinant

structure Drift (β : ℝ) (F : ℕ → Frame) (R : ℕ → ℕ) : Prop where
  outside : ∀ B : ℕ, ∀ᶠ i in atTop, DependsOn (F i).Y (box (B*R i) : Set Site)ᶜ
  bound : ∀ᶠ B : ℕ in atTop, ∃ (p : ℕ) (C : ℝ), 64 ≤ p ∧ 0 ≤ C ∧
    ∀ᶠ i in atTop, ∃ Λ : Finset Site, box (B*R i) ⊆ Λ ∧
      (∀ V : Reading, DependsOn V (box (B*R i) : Set Site) →
        |(F i).ell β V| ≤ C * moment (XY.freeLaw β Λ) p V) ∧
      ∀ (d : Fin 3) (V : Reading), DependsOn V (box (B*R i) : Set Site) →
        |(F i).ell β (Line.moveBy (Pi.single d 1) V) - (F i).ell β V| ≤
          (C / (R i : ℝ)) * moment (XY.freeLaw β Λ) p V

theorem Drift.remote {β : ℝ} {F : ℕ → Frame} {R : ℕ → ℕ} (h : Drift β F R) :
    Remote β F R := by
  refine ⟨h.outside,?_⟩
  filter_upwards [h.bound] with B hB
  obtain ⟨p,C,hp,hC,he⟩ := hB
  refine ⟨p,C,hp,hC,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨Λ,hΛ,h₁,_⟩ := hi
  exact ⟨Λ,hΛ,h₁⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
