module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Adjoint

/-! The signed orbit gives the ordinary convolution required for reverse word prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Finset Meet Meet.Posterior
open Path.Series (trim trim_eq trim_series composition_eq)
open scoped Topology

variable {E F : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : FormalMultilinearSeries ℝ E E} {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {u : F} {N : ℕ}

open FormalMultilinearSeries Substitution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℤ → FormalMultilinearSeries ℝ X (E × F)}
    {A : FormalMultilinearSeries ℝ E (V →L[ℝ] V)}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ X)

/-- The dual operator is used only through its coefficientwise
transpose pairing. The fixed detector basis is unchanged. -/
theorem reading (h : Orbit.Solves (left T L u) (right L) (update T L u) p)
    (h₀ : baseline L u = u) (hz : ∀ i, p i 0 = 0)
    (J : F →L[ℝ] V →L[ℝ] ℝ) (ha : ∀ n v d x, J (L n v d) x = J d (A n v x))
    (i : ℤ) (d : ι →₀ ℕ) (x : V) :
    J (augmented b (functional p i) u d) x =
      ∑ a ∈ antidiagonal d, J (augmented b (functional p (i+1)) u a.1) (test b A p i a.2 x) := by
  refine (convolution b h h₀ hz i (J.flip x) d).trans ?_
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro a he
    rw [mem_antidiagonal] at he ⊢
    exact (add_comm _ _).trans he
  · intro a he
    rw [mem_antidiagonal] at he ⊢
    exact (add_comm _ _).trans he
  intro a _
  exact adjoint b J ha p i a.1 _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
