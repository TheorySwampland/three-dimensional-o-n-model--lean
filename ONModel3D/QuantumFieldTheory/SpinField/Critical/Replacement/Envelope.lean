module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.FreeOrder

/-! The lower and upper sign envelopes are reflections of each other.
The true and free sign laws both lie between them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

def reverse (b : Assignment Λ) : Assignment Λ := fun i => !(b i)

theorem reverse_twice : Function.Involutive (reverse (Λ := Λ)) :=
  fun b => funext fun i => Bool.not_not (b i)

theorem reverse_anti : Antitone (reverse (Λ := Λ)) := by
  intro b c h i
  have he := h i
  change (!(c i)) ≤ (!(b i))
  cases hb : b i <;> cases hc : c i <;> simp [hb,hc] at he ⊢
  exact he

theorem sum_reverse (F : Assignment Λ → ℝ) : ∑ b, F (reverse b) = ∑ b, F b :=
  Equiv.sum_comp reverse_twice.toPerm F

theorem Below.reverse {p q : Assignment Λ → ℝ} (h : Below p q) :
    Below (q ∘ Replacement.reverse) (p ∘ Replacement.reverse) := by
  intro F hf
  have hi := h (fun b => -F (Replacement.reverse b)) (fun _ _ h => neg_le_neg (hf (reverse_anti h)))
  rw [← sum_reverse (fun b => -F (Replacement.reverse b) * p b),
    ← sum_reverse (fun b => -F (Replacement.reverse b) * q b)] at hi
  simpa only [reverse_twice _,Function.comp_apply,neg_mul,Finset.sum_neg_distrib,
    neg_le_neg_iff] using hi

theorem chance_mirror (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    chance u β (rotateConfig (Sign.mirror u) σ) (reverse b) = chance u β σ b := by
  rw [chance,chance,mass,mass,← sum_reverse (factor u β (rotateConfig (Sign.mirror u) σ))]
  have he (c : Assignment Λ) : factor u β (rotateConfig (Sign.mirror u) σ) (reverse c) =
      factor u β σ c := factor_mirror u β σ c
  simp only [he]

theorem freeChance_reverse (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    freeChance u β σ (reverse b) = freeChance u β σ b := by
  have he := rotate_weight (Sign.mirror u) β Λ 0 (signs u (fun i => σ i.val) b)
  have hz : (Sign.mirror u) ∘ (0 : Site → SpinSpace N) = 0 := by ext; simp
  rw [hz] at he
  rw [freeChance,freeChance,freeFactor,freeFactor,show reverse b = fun i => !(b i) from rfl,
    signs_not,he]

theorem below_chance (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N) :
    Below (Λ := Λ) (chance u β (positive u σ) ∘ reverse) (chance u β σ) := by
  have h := (chance_below (Λ := Λ) u hβ (rotateConfig (Sign.mirror u) σ)).reverse
  rw [positive_mirror,show (chance u β (rotateConfig (Sign.mirror u) σ) ∘ reverse :
    Assignment Λ → ℝ) = chance u β σ from funext (chance_mirror u β σ)] at h
  exact h

theorem below_freeChance (u : Spin N) (hβ : 0 ≤ β) (σ : SpinConfiguration N) :
    Below (Λ := Λ) (chance u β (positive u σ) ∘ reverse) (freeChance u β σ) := by
  have h := (freeChance_below (Λ := Λ) u hβ σ).reverse
  rw [show (freeChance u β σ ∘ reverse : Assignment Λ → ℝ) = freeChance u β σ from
    funext (freeChance_reverse u β σ)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
