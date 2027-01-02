module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Merge

/-! Terminal evaluation of the reverse coefficient is the convolution of both actual histories. -/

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
variable {P : ℕ → ℕ → ℕ → G} {Q : ℕ → ℕ → ℕ → H} {Y : ℕ → ℕ → ℕ → L}
    (h : Tested n D E R A ok)
    (hP : ∀ l ≤ n, follows n D (P l)) (hQ : ∀ l ≤ n, follows n E (Q l))
    (hY : ∀ l ≤ n, follows n R (Y l))
    (h₀ : ∀ l ≤ n, ∀ m f, ok 0 f → f (Y l 0 m) = f (union A P Q l 0 m))

include h hP hQ hY h₀ in
theorem Tested.final_factor
    {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℕ → G →ₗ[ℝ] U} {S : ℕ → H →ₗ[ℝ] V}
    {B : ℕ → L →ₗ[ℝ] ℝ} {J : U →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hp : Preserves A T S B J n) (hb : ∀ k ≤ n, ok k (B k))
    (t : ℝ) (hk : k ≤ n) :
    coefficient t B Y k = series J (coefficient t T P) (coefficient t S Q) k := by
  rw [← hp.factor t P Q hk]
  unfold coefficient
  refine Shuffle.congr fun l a hla => ?_
  unfold final
  refine congrArg (_ • ·) (Shuffle.congr fun i j hij => ?_)
  rw [evaluate,evaluate,
    h.history hP hQ hY h₀ l (by omega) (by omega : i ≤ n) j (hb i (by omega))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
