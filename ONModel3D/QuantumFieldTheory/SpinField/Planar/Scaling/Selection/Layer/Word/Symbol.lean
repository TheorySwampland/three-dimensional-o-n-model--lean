module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Basis

/-! Identify scalar word symbols from limiting signed rows and transport them by one substitution. -/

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

theorem test_limit (h : Orbit.Motion l D r P)
    (J : H →L[ℝ] ℝ) (j : ℤ) (k : ℕ) (v : Fin k → X) :
    Tendsto (fun s => J (r s k v j)) l (𝓝 (J (P j k v))) :=
  (J.continuous.tendsto _).comp (h.limit j k v)

theorem Limits.identify [l.NeBot] (h : Limits l b u p)
    {j : ℤ} {x : Letter.Pattern A} {A₀ : FormalMultilinearSeries ℝ X ℝ}
    (hz : A₀ 0 = 0)
    (ht : ∀ k, 0 < k → ∀ v, Tendsto (fun s => u j x.1 x.2 s k v) l (𝓝 (A₀ k v))) :
    p j x = C (constantCoeff (p j x)) + scalar b A₀ := by
  ext d
  by_cases hd : d = 0
  · subst d
    rw [map_add,coeff_zero_C,scalar,coeff_taylor _ (map_zero Finsupp.degree)]
    have he (v : Fin 0 → ι → ℝ) :
        A₀.compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap 0 v = 0 := by
      change A₀ 0 _ = 0
      rw [hz]
      rfl
    simp only [he,Finset.sum_const_zero,add_zero,coeff_zero_eq_constantCoeff_apply]
  have hk := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff d).not.mpr hd)
  rw [map_add,coeff_C_of_ne_zero hd,zero_add]
  refine tendsto_nhds_unique (h j x d) ?_
  simp only [series,scalar,coeff_taylor _ (d := d) rfl]
  exact tendsto_finsetSum _ fun w _ => ht d.degree hk
    (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)

theorem limit_step (h : Orbit.Motion l D r P)
    (J : H →L[ℝ] ℝ) (j : ℤ) (c : ℝ) :
    C c + scalar b (J.compFormalMultilinearSeries (P (j+1))) =
      subst (components b (D.compFormalMultilinearSeries (P 1)))
        (C c + scalar b (J.compFormalMultilinearSeries (P j))) := by
  have hz : D.compFormalMultilinearSeries (P 1) 0 = 0 := by
    ext v
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply',h.centered,_root_.zero_apply,
      map_zero]
  rw [h.shift,Orbit.observe_comp,scalar_comp b _ hz,
    subst_add (hasSubst_of_constantCoeff_zero (components_zero b hz)),subst_C]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
