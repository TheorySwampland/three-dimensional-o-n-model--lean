module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Linearity

/-! The ordered product of two component jets satisfies the global recursive insertion formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H L : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}

def merge (A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L) (P : ℕ → ℕ → G) (Q : ℕ → ℕ → H)
    (k m : ℕ) :=
  weave k (fun p q => series (A p q) (P p) (Q q) m)

theorem merge_zero (P : ℕ → ℕ → G) (Q : ℕ → ℕ → H) :
    merge A P Q 0 = series (A 0 0) (P 0) (Q 0) := by
  funext m
  simp [merge,weave,splitAt]

variable {P : ℕ → ℕ → G} {Q : ℕ → ℕ → H}

theorem Compatible.merge_follows (h : Compatible n D E R A)
    (hP : follows n D P) (hQ : follows n E Q) : follows n R (merge A P Q) := by
  intro k hk m
  unfold merge
  rw [step]
  refine Eq.trans ?_ (advance_weave R k
    (fun p q => series (A p q) (P p) (Q q)) m)
  refine weave_congr fun p q he => ?_
  have h₁ : P (p+1) = advance D p (P p) := funext (hP p (by omega))
  have h₂ : Q (q+1) = advance E q (Q q) := funext (hQ q (by omega))
  rw [h₁,h₂,← he]
  exact h.rule (by omega) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
