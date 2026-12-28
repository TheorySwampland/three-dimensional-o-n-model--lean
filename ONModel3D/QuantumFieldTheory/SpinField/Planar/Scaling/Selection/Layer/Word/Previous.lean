module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Generator

/-! The preceding detector position gives an exact inverse for the current coordinate step. -/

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

def previous (b : Basis ι ℝ X) (D : H →L[ℝ] X)
    (P : ℤ → FormalMultilinearSeries ℝ X H) :=
  components b (D.compFormalMultilinearSeries (P (-1)))

theorem previous_zero (b : Basis ι ℝ X) (h : Orbit.Motion l D r P) (i : ι) :
    constantCoeff (previous b D P i) = 0 := by
  apply components_zero
  ext v
  simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',h.centered,
    _root_.zero_apply,map_zero]

theorem identity_component (b : Basis ι ℝ X) (i : ι) :
    components b (FormalMultilinearSeries.id ℝ X 0) i = MvPowerSeries.X i := by
  ext d
  by_cases hd : d = 0
  · have hz : FormalMultilinearSeries.id ℝ X 0 0 = 0 := by
      ext v
      exact FormalMultilinearSeries.id_apply_zero ℝ X 0 v
    rw [hd,coeff_zero_eq_constantCoeff_apply,components_zero b hz,coeff_zero_X]
  rw [components,coordinate,coeff_taylor _ (d := d) rfl]
  exact identity b i rfl (Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff d).not.mpr hd))

/-- The inverse substitution comes from a measured negative time.
No inverse series or choice of local analytic branch is needed. -/
theorem undo (b : Basis ι ℝ X) (h : Orbit.Motion l D r P) (i : ι) :
    subst (Letter.step (generator b D P)) (previous b D P i) = MvPowerSeries.X i := by
  let g := D.compFormalMultilinearSeries (P 1)
  let f := D.compFormalMultilinearSeries (P (-1))
  have hz : g 0 = 0 := by
    ext v
    simp only [g,ContinuousLinearMap.compFormalMultilinearSeries_apply',h.centered,
      _root_.zero_apply,map_zero]
  have he : f.comp g = FormalMultilinearSeries.id ℝ X 0 := by
    rw [← h.pin]
    unfold f g
    rw [← Orbit.observe_comp,← h.shift,neg_add_cancel]
  let L := (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  rw [step]
  change subst (components b g) (scalar b (L.compFormalMultilinearSeries f)) = _
  rw [← scalar_comp b _ hz,← Orbit.observe_comp,he]
  exact identity_component b i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
