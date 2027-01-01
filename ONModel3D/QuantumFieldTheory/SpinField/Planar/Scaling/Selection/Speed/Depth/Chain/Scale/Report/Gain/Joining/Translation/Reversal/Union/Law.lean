module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Factor

/-! The product law is tested after undoing the prices. This accommodates permuted graph lists. -/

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

structure Tested (n : ℕ) (D : Operation G) (E : Operation H) (R : Operation L)
    (A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L) (ok : ℕ → (L →ₗ[ℝ] ℝ) → Prop) : Prop where
  pass : ∀ k < n, ∀ f, ok (k+1) f → ok k (f.comp (R.relax k).toLinearMap)
  step : ∀ k < n, ∀ i f, ok (k+1) f → ok k (f.comp (R.insert k i).toLinearMap)
  left : ∀ p q, p+q < n → ∀ f, ok (p+q+1) f → ∀ x y,
    f (A (p+1) q (D.relax p x) y) = f (R.relax (p+q) (A p q x y))
  right : ∀ p q, p+q < n → ∀ f, ok (p+q+1) f → ∀ x y,
    f (A p (q+1) x (E.relax q y)) = f (R.relax (p+q) (A p q x y))
  insert : ∀ p q, p+q < n → ∀ i f, ok (p+q+1) f → ∀ x y,
    f (A (p+1) q (D.insert p i x) y) + f (A p (q+1) x (E.insert q i y)) =
      f (R.insert (p+q) i (A p q x y))

theorem Tested.advance (h : Tested n D E R A ok) (hk : k < n)
    (hf : ok (k+1) f) {x y : ℕ → L} (he : ∀ i g, ok k g → g (x i) = g (y i)) (m : ℕ) :
    f (Shuffle.advance R k x m) = f (Shuffle.advance R k y m) := by
  simp only [Shuffle.advance,splitAt,map_add,map_smul,map_sum]
  refine congrArg₂ (· + ·) (congrArg (_ • ·) ?_) (sum_congr rfl fun i _ => ?_)
  · exact he _ _ (h.pass k hk f hf)
  exact he _ _ (h.step k hk i f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
