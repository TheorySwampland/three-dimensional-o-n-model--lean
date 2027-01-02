module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Step

/-! Tested interleavings give the same derivative history, including both counts of initial letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G H L : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}
    {ok : ℕ → (L →ₗ[ℝ] ℝ) → Prop} {f : L →ₗ[ℝ] ℝ}

theorem Tested.merged (h : Tested n D E R A ok) {P : ℕ → ℕ → G} {Q : ℕ → ℕ → H}
    (hP : follows n D P) (hQ : follows n E Q) (hk : k < n) (hf : ok (k+1) f) (m : ℕ) :
    f (merge A P Q (k+1) m) = f (Shuffle.advance R k (merge A P Q k) m) := by
  unfold merge
  rw [Shuffle.step,← advance_weave R k (fun p q => series (A p q) (P p) (Q q)) m]
  unfold weave
  rw [through,through]
  refine Shuffle.congr fun p q he => ?_
  have h₁ : P (p+1) = Shuffle.advance D p (P p) := funext (hP p (by omega))
  have h₂ : Q (q+1) = Shuffle.advance E q (Q q) := funext (hQ q (by omega))
  dsimp only
  rw [map_smul,map_smul,h₁,h₂]
  subst k
  exact congrArg ((Nat.choose (p+q) p:ℝ) • ·) (h.rule hk hf _ _ _)

variable {P : ℕ → ℕ → ℕ → G} {Q : ℕ → ℕ → ℕ → H} {Y : ℕ → ℕ → ℕ → L}
    (h : Tested n D E R A ok)
    (hP : ∀ l ≤ n, follows n D (P l)) (hQ : ∀ l ≤ n, follows n E (Q l))
    (hY : ∀ l ≤ n, follows n R (Y l))
    (h₀ : ∀ l ≤ n, ∀ m f, ok 0 f → f (Y l 0 m) = f (union A P Q l 0 m))
include h hP hQ hY h₀ in
theorem Tested.history (l : ℕ) (hl : l ≤ n) (hk : k ≤ n) (m : ℕ) (hf : ok k f) :
    f (Y l k m) = f (union A P Q l k m) := by
  induction k generalizing f m with
  | zero => exact h₀ l hl m f hf
  | succ k ih =>
    rw [hY l hl k hk m,h.advance hk hf
      (y := union A P Q l k) (fun i g hg => ih (by omega) i hg)]
    have he : union A P Q l k = splitAt l (fun i j => merge A (P i) (Q j) k) := by
      funext a
      simp only [union,splitAt,Finset.sum_apply]
    rw [he]
    refine Eq.trans (congrArg f (through (operator R k m) l
      (fun i j => merge A (P i) (Q j) k))) ?_
    rw [union,through,through]
    exact Shuffle.congr fun i j hij =>
      (h.merged (hP i (by omega)) (hQ j (by omega)) hk hf m).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
