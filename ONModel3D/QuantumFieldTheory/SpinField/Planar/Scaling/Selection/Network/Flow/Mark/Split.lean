module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Record

/-! The two observed renewal identities and their errors are independent of the particular algebra of coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period.Magnetic.Germ (WeakBound)

variable {κ J X : Type} [CommRing J] [AddCommGroup X] [Module J X]

variable [Algebra ℝ J]

structure Split (R : Record κ J) (b : J) (w : ℕ → κ → J) (p : κ → J) (v : ℕ → J) (q : J) : Prop where
  initial : w 0 = 0
  base : v 0 = R.base
  solve : ∀ n, R.gram (w (n+1)) = R.source n +
    ∑ j ∈ Finset.range n, R.step j (w (n-j))
  observe : ∀ n, v (n+1) = R.direct n +
    ∑ j ∈ Finset.range n, R.edge j (w (n-j))
  vector : ∀ i, WeakBound fun n => w n i-b^n*p i
  scalar : WeakBound fun n => v n-b^n*q

theorem Chain.split {a : Chain κ J X} {γ : ℝ} {h : J} {x z : X} {O : X →ₗ[J] J}
    (hd : ∀ i, Asymptotic a.T γ h x z (a.detector i)) (ho : Asymptotic a.T γ h x z O) :
    Split ((a.weighted (algebraMap ℝ J γ)).record x O) (algebraMap ℝ J γ * h)
      ((a.weighted (algebraMap ℝ J γ)).signal x) (a.D (a.G z))
      (fun n => γ^n • a.read O x n) (O z) := by
  rw [show (fun n => γ^n • a.read O x n) = (a.weighted (algebraMap ℝ J γ)).read O x from
    funext fun n => (a.weighted_read O x γ n).symm]
  exact ⟨rfl,(a.weighted _).read_zero O x,(a.weighted _).solve x,
    (a.weighted _).observe O x,fun i => a.vector x z i (hd i),a.scalar O x z ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
