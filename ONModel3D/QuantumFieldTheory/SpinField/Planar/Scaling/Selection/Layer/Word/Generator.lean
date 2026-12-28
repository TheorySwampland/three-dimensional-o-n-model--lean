module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior.Build

/-! The exact detector translation has zero constant displacement and vanishing first derivative. -/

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


open Reference.Substitution

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : σ → FormalMultilinearSeries ℝ X (Resolvent.Sequence H)}
    {D : H →L[ℝ] X} {P : ℤ → FormalMultilinearSeries ℝ X H}

/-- Detector displacement of the limiting orbit, expressed in the
basis used to read the actual word coefficients. -/
def generator (b : Basis ι ℝ X) (D : H →L[ℝ] X)
    (P : ℤ → FormalMultilinearSeries ℝ X H) (i : ι) : MvPowerSeries ι ℝ :=
  components b (D.compFormalMultilinearSeries (P 1)) i - MvPowerSeries.X i

theorem step (b : Basis ι ℝ X) (D : H →L[ℝ] X)
    (P : ℤ → FormalMultilinearSeries ℝ X H) :
    Letter.step (generator b D P) = components b (D.compFormalMultilinearSeries (P 1)) := by
  funext i
  rw [Letter.step,generator,add_sub_cancel]

theorem generator_zero (b : Basis ι ℝ X) (h : Orbit.Motion l D r P) (i : ι) :
    constantCoeff (generator b D P i) = 0 := by
  have hz : D.compFormalMultilinearSeries (P 1) 0 = 0 := by
    ext v
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',h.centered,_root_.zero_apply,
      map_zero]
  rw [generator,map_sub,components_zero b hz,constantCoeff_X,sub_zero]

theorem generator_flat (b : Basis ι ℝ X) (h : Orbit.Motion l D r P) (i j : ι) :
    constantCoeff (pderiv j (generator b D P i)) = 0 := by
  rw [← Letter.first_read,generator,map_sub,sub_eq_zero,components,coordinate,coeff_taylor _
    (Finsupp.degree_single j 1),← identity b i (Finsupp.degree_single j 1) zero_lt_one]
  refine Finset.sum_congr rfl fun w _ => ?_
  let v := b.equivFunL.symm.toContinuousLinearMap ∘ letter w
  change b.repr (D (P 1 1 v)) i = _
  rw [h.linear]
  exact congrArg (fun x => b.repr x i) (DFunLike.congr_fun (congrFun h.pin 1) v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
