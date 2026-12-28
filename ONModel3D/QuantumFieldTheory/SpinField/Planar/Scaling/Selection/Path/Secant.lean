module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Evaluation

/-! A single secant operator for a moving, possibly divergent series.
The hypothesis tests ordinary finite polynomials with the actual
displacement retained, even at the origin. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Meet Series
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {w : ι → ℝ}
    {φ g : Family ι X E} {u : Family ι X X}

/-- A Taylor representative of the displacement in the new coordinate.
The total order of the source polynomial is chosen after the desired
accuracy. -/
def Step (l : Filter ι) (w : ι → ℝ) (φ : Family ι X E) (u : Family ι X X)
    (g : Family ι X E) : Prop :=
  ∀ y : ι × X → X, Tendsto y (l ×ˢ ⊤) (𝓝 0) → ∀ m N : ℕ, ∀ᶠ n in atTop,
    (fun z => jet (g ∘ Prod.fst) m y z -
      translated (φ ∘ Prod.fst) (u ∘ Prod.fst) m n y z)
      =O[l ×ˢ ⊤] error y (w ∘ Prod.fst) m N

variable [CompleteSpace E]

theorem Step.factor (hg : Step l w φ u g) (hφ : BoundedCoeff l φ) (hu : BoundedCoeff l u)
    (h₀ : (fun s => origin (u s)) =O[l] w) (hw : Tendsto w l (𝓝 0))
    (hn : ∀ᶠ s in l, 0 < w s) : Factor l w g u (slope φ u w) := by
  have hn' := hn.mono fun _ h => h.le
  refine (factor_iff_close hn').mpr ⟨slope_bound hφ (Order.one hu h₀) hw, ?_⟩
  apply Close.of_evaluation hw hn
  intro y hy m N
  obtain ⟨n, hi, hj⟩ := ((hg y hy m N).and
    (evaluate hφ hu h₀ hw hn' tendsto_fst hy m N)).exists
  exact (hi.sub hj).congr_left fun _ => sub_sub_sub_cancel_right _ _ _

/-- The same multiplier controls the finite displacement and agrees with
the coordinate derivative modulo the letter drift. The shifted Jacobian
also represents the actual translation of the derivative. -/
theorem Step.secant (hg : Step l w φ u g) (hφ : BoundedCoeff l φ) (hu : BoundedCoeff l u)
    (h₀ : (fun s => origin (u s)) =O[l] w) (hw : Tendsto w l (𝓝 0))
    (hn : ∀ᶠ s in l, 0 < w s) :
    ∃ A H : Family ι X (X →L[ℝ] E), Factor l w g u A ∧
      Modulo l w u A (derivative φ) ∧ BoundedCoeff l H ∧ Modulo l w u H (derivative φ) ∧
      Step l w (derivative φ) u (H - derivative φ) ∧
      Tendsto (fun t => origin (A t) - origin ((φ t).derivSeries)) l (𝓝 0) := by
  have hp : BoundedCoeff l (derivative φ) := bounded_deriv hφ
  have ho := Order.one hu h₀
  have hn' := hn.mono fun _ h => h.le
  refine ⟨slope φ u w, shift (derivative φ) u w, hg.factor hφ hu h₀ hw hn,
    slope_modulo hφ ho hw, shift_bound hp ho hw, shift_derivative hφ ho hw, ?_,
    origin_limit hφ ho hw hn' h₀⟩
  rw [shift, add_sub_cancel_left]
  exact fun _ hy m N => evaluate hp hu h₀ hw hn' tendsto_fst hy m N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant
