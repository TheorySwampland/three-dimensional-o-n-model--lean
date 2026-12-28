module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Base

/-! Read every word coefficient from the fixed columns and one stationary comparison. -/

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

variable [Fintype A] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Cylinders A E}
    {t : Base σ V E} {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × E))}
    {m : E →L[ℝ] ℝ} {D : E →L[ℝ] X} {n : σ → ℕ}

omit [Fintype A] in
theorem of_columns (b : Basis ι ℝ X)
    (h : ∀ j S x k v, ∃ c, Tendsto (fun s => u j S x s k v) l (𝓝 c)) :
    ∃ p, Limits l b u p := by
  have ht (j : ℤ) (x : Letter.Pattern A) (d : ι →₀ ℕ) :
      ∃ c, Tendsto (fun s => coeff d (series b u s j x)) l (𝓝 c) := by
    choose c hc using fun w : Fin d.degree → ι =>
      h j x.1 x.2 d.degree (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)
    simp only [series,coeff_taylor _ (d := d) rfl]
    exact ⟨_,tendsto_finsetSum _ fun w _ => hc w⟩
  choose p hp using ht
  exact ⟨p,hp⟩

theorem positive (h : Compare.Response l n t m D r) (B : Cylinders A E)
    (j : ℤ) (S : Finset Site) (x : ↥S → A) (k : ℕ) (v : Fin (k+1) → X) :
    ∃ c, Tendsto (fun s => B.words t r j S x s (k+1) v) l (𝓝 c) := by
  obtain ⟨z,hz⟩ := h.limit (k+1) v j
  have ht := ((B.entry S x).comp (ContinuousLinearMap.snd ℝ V E)).continuous.continuousAt.tendsto.comp hz
  refine ⟨_,ht.congr fun s => ?_⟩
  simp only [Cylinders.words,signal,ContinuousLinearMap.compFormalMultilinearSeries_apply',
    FormalMultilinearSeries.add_apply,constFormalMultilinearSeries_apply_succ,
    zero_add,layer_apply,Function.comp_apply]
  rfl

/-- The zeroth order is fixed by one genuine stationary comparison.
The same columns determine every positive order along the whole filter. -/
theorem consistent [MeasurableSpace A] {a : σ → ℝ} {y : σ → X} {q : Letters A}
    (b : Basis ι ℝ X) (h : Compare.Response l n t m D r)
    (hQ : Mild l t.law) (hy : Tendsto y l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (ht : ∀ j S, Accurate l y a (fun _ => entries q) (B.words t r j) S) :
    ∃ p, Limits l b (B.words t r) p := by
  refine of_columns b fun j S x k v => ?_
  cases k with
  | zero =>
    refine ⟨_,(origin_of_test (B.word_bound hQ h.growth j S x) hy ha (ht j S x 1)).congr ?_⟩
    exact fun s => congrArg (B.words t r j S x s 0) (Subsingleton.elim _ _)
  | succ k => exact positive h B j S x k v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
