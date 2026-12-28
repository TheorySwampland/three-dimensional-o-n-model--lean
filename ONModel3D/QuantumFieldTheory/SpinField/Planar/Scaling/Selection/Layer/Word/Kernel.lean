module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Reading

/-! The actual signed-law coefficients pair with the formal posterior on ordinary test vectors. -/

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

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {D : Detector A X} {n : σ → ℕ}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {q : Letters A} {c : ℕ} {K : Channel c A}
    {a : σ → ℝ} {y : σ → X} {τ : σ → Finset Site}

open Reference.Action (Series)
open Reference.Substitution (scalar)

open Action.Series (embed lift backward)

variable {u₀ : E →L[ℝ] ℝ}

abbrev Transform (V F : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  FormalMultilinearSeries ℝ V (F →L[ℝ] F)

variable {R : Transform V E} {L : Transform V (E →L[ℝ] ℝ)}
    {H : FormalMultilinearSeries ℝ V V}

theorem test_law (b : Basis ι ℝ X) (h : Orbit.Solves (left H L u₀) (right L) (update H L u₀) P)
    (h₀ : baseline L u₀ = u₀) (hz : ∀ i, P i 0 = 0)
    (ha : ∀ k v d x, L k v d x = d (R k v x)) (d : ι →₀ ℕ) (x : E) :
    law b u₀ P 0 d x =
      ∑ a ∈ Finset.antidiagonal d, law b u₀ P 1 a.1 (Kernel.test b R P 0 a.2 x) :=
  Kernel.reading b h h₀ hz (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) ha 0 d x

theorem test_transpose (b : Basis ι ℝ X) (P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ)))
    (ha : ∀ k v d x, L k v d x = d (R k v x))
    (d : E →L[ℝ] ℝ) (x : E) :
    baseline L d x = d (Kernel.test b R P 0 0 x) := by
  rw [Kernel.test_zero]
  exact ha _ _ d x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
