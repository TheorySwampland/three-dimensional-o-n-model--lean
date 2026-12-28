module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Adjoint

/-! Iterating finite-word adjoints on a fixed law. The initial
observable need only agree almost everywhere with the chosen root
function. Intermediate observables can be arbitrary representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory Filter
open UniqueCFT.Report (Law)
open Letter (Word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [Nonempty A] {r k : ℕ}
    {K : Site → Word A r → Law A} {q : Measure (Site → A)}

theorem Output.iterate (h : Output K q q) (t : ℕ) : Output (power K t) q q := by
  induction t with
  | zero => exact h
  | succ t ih => exact output_iff.mpr ((output_iff.mp ih).comp (output_iff.mp h))

theorem Adjoint.iterate {G : ℕ → (Site → A) → ℝ}
    (h : ∀ i, Adjoint K q q (G i) (G (i+1))) (t : ℕ) :
    Adjoint (power K t) q q (G 0) (G (t+1)) := by
  induction t with
  | zero => exact h 0
  | succ t ih => exact ih.comp (h _)

theorem stationary [MeasurableSingletonClass A] {G : ℕ → (Site → A) → ℝ}
    {f : Word A k → ℝ} (h : ∀ i, Adjoint K q q (G i) (G (i+1)))
    (hf : G 0 =ᵐ[q] f ∘ window (box k)) (t : ℕ) :
    Predicts (power K t) q q f (G (t+1)) := by
  apply Adjoint.predicts
  filter_upwards [Adjoint.iterate h t] with N hN v
  rw [hN]
  exact Finset.sum_congr rfl fun w _ =>
    congrArg (· * (transition (power K t) w).mass v)
      (integral_congr_ae (ae_restrict_of_ae hf))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
