module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Field

/-! Identify the zeroth coefficient of every limiting word using one actual stationary evaluation. -/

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

theorem series_zero (b : Basis ι ℝ X) (u : ℤ → Reference.Expansion σ A X)
    (s : σ) (j : ℤ) (x : Letter.Pattern A) :
    constantCoeff (series b u s j x) = Path.origin (u j x.1 x.2 s) := by
  rw [series,← coeff_zero_eq_constantCoeff_apply,coeff_taylor _ (map_zero Finsupp.degree)]
  simp only [counts,Finset.univ_eq_empty,Finset.sum_empty,Finset.filter_true,
    Fintype.sum_unique]
  exact congrArg (u j x.1 x.2 s 0) (Subsingleton.elim _ _)

private theorem origin_of_test {a : σ → ℝ} {y : σ → X}
    {r : σ → FormalMultilinearSeries ℝ X ℝ} {z : ℝ}
    (hb : BoundedCoeff l r) (hy : Tendsto y l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (h : ∀ᶠ m in atTop, (fun i => jet r m y i - z) =O[l] fun i => a i ^ (1:ℕ)) :
    Tendsto (fun i => Path.origin (r i)) l (𝓝 z) := by
  obtain ⟨m,hm⟩ := h.exists
  simp only [pow_one] at hm
  have ht := (hm.trans_tendsto ha).add_const z
  simp only [zero_add,sub_add_cancel] at ht
  have hu := (Path.centered_jet hb hy m).trans_tendsto
    (show Tendsto (fun i => ‖y i‖) l (𝓝 0) by simpa only [norm_zero] using hy.norm)
  have he := ht.sub hu
  rw [sub_zero] at he
  refine he.congr fun i => ?_
  rw [jet,Path.partialSum_split]
  exact add_sub_cancel_right _ _

variable [MeasurableSpace A]

/-- The true stationary law fixes the constant term of every cluster expansion,
without imposing any compatibility at a positive degree. -/
theorem Limits.base [l.NeBot] {a : σ → ℝ} {y : σ → X} {q : Letters A}
    (h : Limits l b u p) (hb : ∀ j S x, BoundedCoeff l (u j S x))
    (hy : Tendsto y l (𝓝 0)) (ha : Tendsto a l (𝓝 0))
    (ht : ∀ j S, Accurate l y a (fun _ => entries q) (u j) S)
    (j : ℤ) (x : Letter.Pattern A) : constantCoeff (p j x) = Letter.frequency q x := by
  have he := h j x 0
  simp only [coeff_zero_eq_constantCoeff_apply,series_zero] at he
  exact tendsto_nhds_unique he
    (origin_of_test (hb j x.1 x.2) hy ha (ht j x.1 x.2 1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
