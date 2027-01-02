module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reverse

/-! Keep the part of an insertion which is absent from the derivative of the measured table. The defect has the same current width as the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset
open Acceleration.Start (Operation)
open Precision.Shuffle (splitAt advance follows sign)
open scoped Classical

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Operation G} {n k : ℕ} {T U : ℕ → ℕ → G →ₗ[ℝ] ℝ}

structure Forced (D : Operation G) (n : ℕ) (T U : ℕ → ℕ → G →ₗ[ℝ] ℝ) : Prop where
  relax : ∀ k < n, ∀ m x, T (k+1) m (D.relax k x) = T k m x
  insert : ∀ k < n, ∀ m x,
    splitAt m (fun i j => T (k+1) j (D.insert k i x)) =
      ((m+1:ℕ):ℝ) * T k (m+1) x + U k m x

def value (T : ℕ → ℕ → G →ₗ[ℝ] ℝ) (P : ℕ → ℕ → G) (k m : ℕ) :=
  splitAt m fun i j => T k j (P k i)

theorem Forced.derivative (h : Forced D n T U) {P : ℕ → ℕ → G}
    (hp : follows n D P) (hk : k < n) (m : ℕ) :
    value T P (k+1) m =
      ((m+1:ℕ):ℝ) * value T P k (m+1) + value U P k m := by
  have hi (i j : ℕ) :
      T (k+1) j (P (k+1) i) = ((i+1:ℕ):ℝ) * T k j (P k (i+1)) +
        splitAt i (fun q p => T (k+1) j (D.insert k p (P k q))) := by
    rw [hp k hk,Precision.Shuffle.advance,map_add,map_smul,smul_eq_mul,h.relax k hk,Precision.Shuffle.through,
      Precision.Shuffle.flip i (fun p q => T (k+1) j (D.insert k p (P k q)))]
  unfold value
  rw [← smul_eq_mul,Precision.Shuffle.derivative m (fun i j => T k j (P k i))]
  have h₀ := Precision.Shuffle.group m
    (fun i p j => T (k+1) j (D.insert k p (P k i)))
  simp only [hi,← Precision.Shuffle.together]
  rw [h₀]
  simp only [h.insert k hk,← Precision.Shuffle.together,smul_eq_mul,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
