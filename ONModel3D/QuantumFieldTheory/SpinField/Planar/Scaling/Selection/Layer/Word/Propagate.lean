module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Previous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Transfer

/-! Convert the ordinary next-layer posterior convolution into the formal reverse equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}


open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent

variable [Fintype A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {D : Detector A X} {n : σ → ℕ}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {a : σ → ℝ} {y : σ → X} {τ : σ → Finset Site}

open Reference.Action (Series)
open Reference.Substitution (scalar)

open Action.Series (embed lift backward)

variable {u₀ : E →L[ℝ] ℝ} {T : (ι →₀ ℕ) → Module.End ℝ E}

theorem law_forward (b : Basis ι ℝ X)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (u₀ : E →L[ℝ] ℝ) (i : ℤ) (x : E) :
    Action.evaluate (law b u₀ P (i+1)) (embed x) =
      subst (Letter.step (generator b (reading V (B.cylinders.operator D)) P))
        (Action.evaluate (law b u₀ P i) (embed x)) := by
  rw [law_test,law_test,step]
  exact limit_step hr _ _ _

/-- It suffices to check the ordinary coefficient convolution with the
next-layer law. The inverse change of test coordinates is automatic. -/
theorem law_reverse (b : Basis ι ℝ X)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (he : ∀ d x, law b u₀ P 0 d x =
      ∑ a ∈ Finset.antidiagonal d, law b u₀ P 1 a.1 (T a.2 x))
    (x : E) :
    Action.evaluate (law b u₀ P 0) (embed x) =
      subst (Letter.step (generator b (reading V (B.cylinders.operator D)) P))
        (Action.evaluate (law b u₀ P 0)
          (backward (previous b (reading V (B.cylinders.operator D)) P) T (embed x))) := by
  have hh : Action.evaluate (law b u₀ P 0) (embed x) =
      Action.evaluate (law b u₀ P 1) (lift T (embed x)) := by
    ext d
    rw [Action.evaluate_embed,he]
    unfold Action.evaluate
    simp only [Series.value_coeff,Series.lift_embed]
    rfl
  exact hh.trans (Series.transfer (Letter.step_zero (generator_zero b hr))
    (previous_zero b hr) (undo b hr) (law_forward b hr u₀ 0) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
