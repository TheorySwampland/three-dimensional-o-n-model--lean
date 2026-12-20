module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Direction

/-! Tests with unit chord Lipschitz constants on retained sites, and zero
oscillation off those sites, os/vector/patch.md, lines 41–45. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Amplitude (read direction profile)
open AxialComparison (otherBlock)
open Sign (Assignment)
open scoped unitInterval

variable {D T Λ B A : Finset Site} {β : ℝ} {ρ : Site → ℝ}

/-- Each coordinate in T has chord Lipschitz constant at most one. -/
def UnitTest (T : Finset Site) (F : C(↥D → Circle,ℝ)) : Prop :=
  ∀ i : ↥D, ∀ z w : ↥D → Circle, (∀ j, j ≠ i → z j = w j) →
    |F z - F w| ≤ if i.val ∈ T then dist (z i) (w i) else 0

variable {F : C(↥D → Circle,ℝ)}

theorem chord_two (z w : Circle) : dist z w ≤ 2 := by
  change dist (z:ℂ) (w:ℂ) ≤ 2
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by simp; norm_num)

theorem UnitTest.two (hF : UnitTest T F) (i : ↥D) (z w : ↥D → Circle)
    (h : ∀ j, j ≠ i → z j = w j) :
    |F z - F w| ≤ if i.val ∈ T then (2 : ℝ) else 0 := by
  refine (hF i z w h).trans ?_
  split
  · exact chord_two _ _
  · exact le_rfl

theorem UnitTest.change (hF : UnitTest T F) (z w : ↥D → Circle) (S : Finset Site)
    (h : ∀ i : ↥D, i.val ∉ S → z i = w i) : |F z - F w| ≤ 2 * S.card := by
  let f (R : Finset Site) (i : ↥D) := if i.val ∈ R then w i else z i
  have hl (R : Finset Site) : |F z - F (f R)| ≤ 2 * R.card := by
    induction R using Finset.induction_on with
    | empty => simp [f]
    | @insert x R hx ih =>
      have hstep : |F (f R) - F (f (insert x R))| ≤ 2 := by
        by_cases hd : x ∈ D
        · refine (hF.two ⟨x,hd⟩ _ _ fun j hj => ?_).trans (by split <;> norm_num)
          simp [f, show j.val ≠ x from fun e => hj (Subtype.ext e)]
        · have he : f R = f (insert x R) := by
            funext j
            simp [f,show j.val ≠ x from fun e => hd (e ▸ j.property)]
          rw [he, sub_self, abs_zero]
          norm_num
      rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact (abs_sub_le _ (F (f R)) _).trans (add_le_add ih hstep)
  have he : f S = w := by
    funext i
    by_cases hi : i.val ∈ S
    · simp [f,hi]
    · simp [f,hi,h i hi]
  exact he ▸ hl S

def pull (h : D ⊆ Λ) (F : C(↥D → Circle,ℝ)) : C(↥Λ → Circle,ℝ) :=
  F.comp ⟨read h, Amplitude.continuous_read h⟩

theorem UnitTest.pull (hF : UnitTest T F) (h : D ⊆ Λ) :
    UnitTest T (pull h F) := by
  intro i z w he
  by_cases hi : i.val ∈ D
  · refine hF ⟨i.val,hi⟩ _ _ fun j hj => he ⟨j.val,h j.property⟩ fun e =>
      hj (Subtype.ext (congrArg (fun y : ↥Λ => y.val) e))
  · have hr : read h z = read h w := by
      funext j
      exact he ⟨j.val,h j.property⟩ (fun e => hi ((congrArg Subtype.val e) ▸ j.property))
    simp only [Patch.pull,ContinuousMap.comp_apply,ContinuousMap.coe_mk,hr,sub_self,abs_zero]
    split
    · exact dist_nonneg
    · exact le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
