module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Order

/-! The two independent insertions share the global width schedule. The idle side only changes price. -/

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

structure Compatible (n : ℕ) (D : Operation G) (E : Operation H) (R : Operation L)
    (A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L) : Prop where
  left : ∀ p q, p+q < n → ∀ x y,
    A (p+1) q (D.relax p x) y = R.relax (p+q) (A p q x y)
  right : ∀ p q, p+q < n → ∀ x y,
    A p (q+1) x (E.relax q y) = R.relax (p+q) (A p q x y)
  insert : ∀ p q, p+q < n → ∀ i x y,
    A (p+1) q (D.insert p i x) y + A p (q+1) x (E.insert q i y) =
      R.insert (p+q) i (A p q x y)

def advance (D : Operation G) (k : ℕ) (X : ℕ → G) (m : ℕ) :=
  ((m+1:ℕ):ℝ) • D.relax k (X (m+1)) +
    splitAt m (fun i j => D.insert k i (X j))

def follows (n : ℕ) (D : Operation G) (P : ℕ → ℕ → G) :=
  ∀ k < n, ∀ m, P (k+1) m = advance D k (P k) m

def series (A : G →ₗ[ℝ] H →ₗ[ℝ] L) (X : ℕ → G) (Y : ℕ → H) (m : ℕ) :=
  splitAt m (fun i j => A (X i) (Y j))

theorem through {W : Type} [AddCommMonoid W] [Module ℝ W]
    (B : W →ₗ[ℝ] H) (n : ℕ) (f : ℕ → ℕ → W) :
    B (splitAt n f) = splitAt n (fun i j => B (f i j)) := map_sum _ _ _

omit [NormedSpace ℝ G] in
theorem together (m : ℕ) (f g : ℕ → ℕ → G) :
    splitAt m f + splitAt m g = splitAt m (fun i j => f i j + g i j) :=
  sum_add_distrib.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
