module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Mask

/-! Pass finite differences between layer coefficients to any fixed
coefficient on an arc. No derivative of the arc of order greater than
the requested coefficient enters the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Meet.Weight Restriction
open scoped Topology

variable {ι Ω X V R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R] [NormedSpace ℝ R]
  {S : Space Ω V R} {l : Filter ι} {k : ℕ}
  {p q : ι → FormalMultilinearSeries ℝ X V}

theorem difference (v : FormalMultilinearSeries ℝ ℝ X)
    (h : ∀ i ≤ k, Tendsto (fun s => p s i - q s i) l (𝓝 0)) :
    Tendsto (fun s => ((p s).comp v).coeff k - ((q s).comp v).coeff k) l (𝓝 0) := by
  have hu := continuous_comp (q := fun s => p s - q s) (r := 0) (m := k)
    (u := v) (v := fun _ => v) (fun i hi => h i hi) (fun _ _ => tendsto_const_nhds)
  have he : ((0 : FormalMultilinearSeries ℝ X V).comp v).coeff k = 0 := by
    simp only [comp_coeff, FormalMultilinearSeries.zero_apply, _root_.zero_apply,
      Finset.sum_const_zero]
  rw [he] at hu
  exact hu.congr fun s => pull_sub p q (fun _ => v) _ _

theorem arc_tail (v : FormalMultilinearSeries ℝ ℝ X)
    (h : ∀ i ≤ k, Decay l (S.degree X i) (fun s => p s i)) :
    Tendsto (fun z : ℕ × ι =>
      S.mask z.1 (((p z.2).comp v).coeff k) - ((p z.2).comp v).coeff k)
      (atTop ×ˢ l) (𝓝 0) := by
  have he := difference (l := atTop ×ˢ l)
    (p := fun z : ℕ × ι => (S.mask z.1).compFormalMultilinearSeries (p z.2))
    (q := p ∘ Prod.snd) (k := k) v (fun i hi => tail (h i hi))
  simpa only [linear_coeff, Function.comp_apply] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
