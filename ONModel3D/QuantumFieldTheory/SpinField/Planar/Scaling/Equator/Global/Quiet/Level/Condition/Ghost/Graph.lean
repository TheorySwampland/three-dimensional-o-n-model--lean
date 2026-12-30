module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free

/-! A free box with a nonnegative field is the free box with one more
interaction: every site is tied to a common spin by the value of the
field. The common spin is one of the sites of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open scoped InnerProductSpace

variable {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} (o : ↥Λ) {h : ↥Λ → ℝ} (hh : 0 ≤ h)

def ghost : NonGaussian.Bridge.Graph ↥Λ (↥(XY.Current.internalBonds Λ) ⊕ ↥Λ) where
  left := Sum.elim (freeGraph hβ Λ).left id
  right := Sum.elim (freeGraph hβ Λ).right fun _ => o
  coupling := Sum.elim (freeGraph hβ Λ).coupling h
  nonneg e := by
    cases e
    · exact (freeGraph hβ Λ).nonneg _
    · exact hh _

theorem ghost_density (σ : ↥Λ → Spin 2) : density (ghost hβ o hh) 1 σ =
    density (freeGraph hβ Λ) 1 σ * Real.exp (∑ i, h i * ⟪(σ i).val,(σ o).val⟫_ℝ) := by
  rw [density,density,← Real.exp_add,Fintype.sum_sum_type]
  simp only [Graph.weaken_one]
  rfl

/-- Without field the common spin plays no role. -/
theorem ghost_zero (S : Finset ↥Λ) (ζ : ↥Λ → Spin 2) (F : (↥Λ → Spin 2) → ℝ) :
    fixedMean (ghost hβ o (le_refl (0 : ↥Λ → ℝ))) S ζ F = fixedMean (freeGraph hβ Λ) S ζ F := by
  have hd (σ : ↥Λ → Spin 2) : density (ghost hβ o (le_refl (0 : ↥Λ → ℝ))) 1 σ =
      density (freeGraph hβ Λ) 1 σ := by
    rw [ghost_density]
    simp
  simp only [fixedMean,fixedMoment,fixedVacuum,hd]

variable {S : Finset ↥Λ} (ho : o ∈ S)

include ho in
theorem ghost_inner (e : ↥(XY.Current.internalBonds Λ) ⊕ ↥Λ) :
    inner (ghost hβ o hh) S e = Sum.elim (inner (freeGraph hβ Λ) S) (fun _ => 0) e := by
  cases e with
  | inl e => rfl
  | inr i => exact ite_eq_left (.inr ho)

include ho in
theorem ghost_pull : pull (ghost hβ o hh) S =
    pull (freeGraph hβ Λ) S + fun i => if i ∈ S then 0 else h i := by
  funext i
  rw [pull,Fintype.sum_sum_type,Pi.add_apply]
  refine congrArg₂ (· + ·) rfl ?_
  have he (j : ↥Λ) : ((if (ghost hβ o hh).left (.inr j) = i ∧ i ∉ S ∧ (ghost hβ o hh).right (.inr j) ∈ S
      then (ghost hβ o hh).coupling (.inr j) else 0) +
      if (ghost hβ o hh).right (.inr j) = i ∧ i ∉ S ∧ (ghost hβ o hh).left (.inr j) ∈ S
        then (ghost hβ o hh).coupling (.inr j) else 0) =
      if j = i then (if i ∈ S then 0 else h i) else 0 := by
    change (if j = i ∧ i ∉ S ∧ o ∈ S then h j else 0) + (if o = i ∧ i ∉ S ∧ j ∈ S then h j else 0) = _
    have h₂ : ¬ (o = i ∧ i ∉ S ∧ j ∈ S) := fun hi => hi.2.1 (hi.1 ▸ ho)
    rw [ite_eq_right h₂,add_zero]
    by_cases hj : j = i
    · subst j
      by_cases hi : i ∈ S <;> simp [hi,ho]
    · simp [hj]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
