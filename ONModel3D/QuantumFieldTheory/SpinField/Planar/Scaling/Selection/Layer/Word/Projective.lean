module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection

/-! The signed functional behind every finite word makes the actual coefficients projective at every order. -/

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

open Meet.Detection Meet.Posterior Meet.Reading Meet.Trajectory Meet.Resolvent
variable [Fintype A] {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}

theorem projective (B : Reading.Tests A E) (t : Base σ V (E →L[ℝ] ℝ))
    (r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ))))
    (b : Basis ι ℝ X) (s : σ) (j : ℤ) :
    Letter.Projective (series b (B.cylinders.words t r) s j) := by
  intro S T he x
  ext d
  simp only [map_sum,series,coeff_taylor _ (d := d) rfl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  let z := b.equivFunL.symm.toContinuousLinearMap ∘ letter w
  change (∑ y : ↥T → A with project he y = x, signal t r j s d.degree z (B.word T y)) =
    signal t r j s d.degree z (B.word S x)
  rw [B.split S T he x,map_sum]

theorem Limits.projective [l.NeBot] (h : Limits l b (B.cylinders.words t r) p)
    (j : ℤ) : Letter.Projective (p j) := by
  intro S T he x
  ext d
  rw [map_sum]
  refine tendsto_nhds_unique (tendsto_finsetSum _ (fun y _ => h j ⟨T,y⟩ d)) ?_
  refine (h j ⟨S,x⟩ d).congr fun s => ?_
  rw [← map_sum, Word.projective B t r b s j he x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
