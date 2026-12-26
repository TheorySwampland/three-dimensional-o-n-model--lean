module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Gate.Before
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Step.Previous
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Arithmetic

/-! The inputs to the low estimates at the common stop. The errors carry
the additional saving in the observation strength, while the frozen
changes are tested at the shared level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ} {c : ℝ}

/-- Conditions on the prices of changes, initial values, and errors. -/
structure Limits (p δ B a b c : ℝ) : Prop where
  order : 1 ≤ p
  mark : 0 < δ
  upper : δ ≤ 1/32
  provisional : 1 ≤ B
  pos : 0 < a
  small : a ≤ 1/100
  bound : 0 ≤ b
  initial : b ≤ a/100
  product : a * (a/100) ≤ b
  error : c ≤ b

/-- The hypotheses shared by the deterministic and the moment estimates. -/
structure Estimate (D : Plan T site m τ) (S : Low.Stop T) (p δ B a b c : ℝ) : Prop
    extends Limits p δ B a b c where
  inside : ∀ ξ k, k < S.time ξ → D.inside δ a k ξ
  static : ∀ ξ, Static ((D.family S).F ξ) b
  step : ∀ ξ (k : Level R), √(4 / m) * norm 2 (Low.initThree ((D.family S).F ξ)) ≤
    a/100 * level k
  first : ∀ I : Mark R, One S.chance.tree p δ B c I
    ((D.family S).err₁ (Lift.test (I.label s w)))
  second : ∀ I : Mark R, One S.chance.tree p δ B c I
    ((D.family S).err₂ (Lift.test (I.label s w)))
  four : ∀ (I : Mark R) {e}, Low.Active site D.step D.start e →
    One S.chance.tree p δ B b I (fun ξ =>
      norm 2 (Low.keep (fun p _ => Lift.test (I.label s w) p.2)
        (Low.rowsThree ((D.family S).F ξ) e)))

namespace Estimate

variable (H : D.Estimate S p δ B a b c)
include H

theorem before (ξ : Record K) :
    D.Pass S ξ (S.time ξ - 1) (Nat.sub_le _ _) δ a :=
  previous (H.static ξ) H.pos.le H.bound H.initial (H.inside ξ)

theorem lower : 0 ≤ B := zero_le_one.trans H.provisional

theorem first_le (I : Mark R) :
    One S.chance.tree p δ B b I ((D.family S).err₁ (Lift.test (I.label s w))) :=
  (H.first I).mono H.lower H.error

theorem second_le (I : Mark R) :
    One S.chance.tree p δ B b I ((D.family S).err₂ (Lift.test (I.label s w))) :=
  (H.second I).mono H.lower H.error

theorem short (ξ : Record K) {e} (he : Low.Active site D.step D.start e) :
    Low.Short ((D.family S).F ξ) e a := by
  have hm := Low.changes_le ((H.before ξ).moving none)
  have hs := (H.static ξ).marked H.bound H.upper none
  have h₁ := (H.first_le none).weak ξ
  have h₂ := (H.second_le none).weak ξ
  simp only [Mark.size,Option.elim_none,Real.one_rpow,mul_one] at hm hs h₁ h₂
  exact he.short ((D.family S).law.observed ξ) ((D.family S).law.symmetric ξ)
    (D.family S).small (Nat.sub_le (S.time ξ) 1) (by rw [D.time]; omega) H.pos.le
    hm.1 hm.2.1 (hs.1.trans H.initial) (hs.2.trans H.initial)
    (h₁.trans H.initial) (h₂.trans H.initial)

end Estimate

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
