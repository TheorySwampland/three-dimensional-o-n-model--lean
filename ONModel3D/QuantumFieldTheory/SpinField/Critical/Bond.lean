module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! Affine reindexing of periodic spins. A spatial automorphism may
reverse independently any of the three unoriented bond directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

/-- Sum the bonds in a single oriented direction. -/
def bondSum (η : PeriodicConfig N T) (u : T) : ℝ :=
  ∑ x, ⟪(η x).val, (η (x + u)).val⟫_ℝ

theorem bondSum_neg (η : PeriodicConfig N T) (u : T) : bondSum η (-u) = bondSum η u := by
  unfold bondSum
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun x => ⟪(η x).val, (η (x + -u)).val⟫_ℝ)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Equiv.coe_addRight, add_neg_cancel_right, real_inner_comm]

theorem bondSum_affine (η : PeriodicConfig N T) (e : T ≃+ T) (a u : T) :
    bondSum (fun x => η (a + e x)) u = bondSum η (e u) := by
  let q : T ≃ T := e.toEquiv.trans (Equiv.addLeft a)
  have h := q.sum_comp (fun x => ⟪(η x).val, (η (x + e u)).val⟫_ℝ)
  simp only [bondSum, map_add, ← add_assoc]
  exact h

/-- The additive part sends each positive coordinate step to either
orientation of a permuted coordinate step. Translation is arbitrary. -/
def PreservesBonds (p : Site →+ T) (e : T ≃+ T) (π : Equiv.Perm (Fin 3)) : Prop :=
  ∀ i : Fin 3, e (p (Pi.single i 1)) = p (Pi.single (π i) 1) ∨
    e (p (Pi.single i 1)) = -p (Pi.single (π i) 1)

theorem torusEnergy_affine (p : Site →+ T) (e : T ≃+ T) (π : Equiv.Perm (Fin 3))
    (he : PreservesBonds p e π) (a : T) (η : PeriodicConfig N T) :
    torusEnergy p (fun x => η (a + e x)) = torusEnergy p η := by
  have h (ξ : PeriodicConfig N T) :
      torusEnergy p ξ = ∑ i : Fin 3, bondSum ξ (p (Pi.single i 1)) :=
    Finset.sum_comm
  rw [h, h, ← Equiv.sum_comp π (fun i => bondSum η (p (Pi.single i 1)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [bondSum_affine]
  rcases he i with h | h
  · rw [h]
  · rw [h, bondSum_neg]

theorem torusWeight_affine (p : Site →+ T) (e : T ≃+ T) (π : Equiv.Perm (Fin 3))
    (he : PreservesBonds p e π) (a : T) (β : ℝ) (η : PeriodicConfig N T) :
    torusWeight β p (fun x => η (a + e x)) = torusWeight β p η := by
  rw [torusWeight, torusEnergy_affine p e π he a]
  rfl

theorem integral_torusLaw_affine (p : Site →+ T) (e : T ≃+ T) (π : Equiv.Perm (Fin 3))
    (he : PreservesBonds p e π) (a : T) (β : ℝ) (G : PeriodicConfig N T → ℝ) :
    (∫ η, G (fun x => η (a + e x)) ∂(torusLaw N β p).toMeasure) =
      ∫ η, G η ∂(torusLaw N β p).toMeasure := by
  let q : T ≃ T := e.toEquiv.trans (Equiv.addLeft a)
  have hw (η : PeriodicConfig N T) : torusWeight β p (η ∘ q) = torusWeight β p η :=
    torusWeight_affine p e π he a β η
  have h := integral_spinProduct_reindex q (fun η => G η * torusWeight β p η)
  simp only [hw] at h
  rw [integral_torusLaw, integral_torusLaw]
  exact congrArg (· / torusPartition N β p) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
