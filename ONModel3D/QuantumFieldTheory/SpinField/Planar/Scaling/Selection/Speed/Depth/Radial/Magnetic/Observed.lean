module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Module Filter MvPowerSeries
open UniqueCFT.Rigidity.Arc (complexSeries)
open Layer.Word
open scoped Topology

variable {ι A X : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b : Basis ι ℝ X}
    {σ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter σ}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}

omit [DecidableEq ι] in
/-- Keep the real coefficients of a single word profile at every
signed layer. The negative layer is the inverse iterate required by
the finite stationary sample. -/
theorem rewind (hz : ∀ i, constantCoeff (F i) = 0)
    (hF : Residue.Depth.Flat (fun i => complexSeries ι (F i)))
    (h : ∀ j x, p (j+1) x = subst (Letter.step F) (p j x))
    (j : ℕ) (x : Letter.Pattern A) :
    complexSeries ι (p (-(j : ℤ)) x) =
      Residue.Depth.rewind (fun i => complexSeries ι (F i)) j (complexSeries ι (p 0 x)) := by
  let G := fun i => complexSeries ι (F i)
  have hf : (fun i => complexSeries ι (Letter.step F i)) = Residue.Depth.forward G := by
    funext i
    rw [Letter.step,map_add,UniqueCFT.Rigidity.Arc.complexSeries_X]
    rfl
  have ht (m : ℤ) :
      complexSeries ι (p (m+1) x) =
        subst (Residue.Depth.forward G) (complexSeries ι (p m x)) := by
    rw [h,← hf]
    exact map_subst (hasSubst_of_constantCoeff_zero (Letter.step_zero hz))
      (h := algebraMap ℝ ℂ) _
  induction j with
  | zero => simp [Residue.Depth.rewind]
  | succ j ih =>
    have hsucc : complexSeries ι (p (-(j : ℤ)) x) =
        subst (Residue.Depth.forward G) (complexSeries ι (p (-((j+1:ℕ):ℤ)) x)) := by
      simpa only [show -((j+1:ℕ):ℤ) + 1 = -(j:ℤ) by omega] using ht (-((j+1:ℕ):ℤ))
    unfold Residue.Depth.rewind at ih ⊢
    rw [Function.iterate_succ_apply',← ih,hsucc]
    exact (hF.back_after_step _).symm

/-- A measured finite list of patterns at layer minus j, read
through the same linear kernel as the formal stationary tests. -/
def sample (b : Basis ι ℝ X) (u : ℤ → Reference.Expansion σ A X)
    (p : Letter.Pattern A → MvPowerSeries ι ℝ)
    {n : ℕ} (j : ℕ) (t : Fin n → Letter.Pattern A)
    (L : (Fin n → ℝ) →L[ℝ] V) : Residue.Depth.Sample ι σ V :=
  Linear.sample b (fun i => complexSeries ι (p (t i)))
    (fun s i => u (-(j:ℤ)) (t i).1 (t i).2 s) L

theorem observed (hu : Limits l b u p) (hz : ∀ i, constantCoeff (F i) = 0)
    (hF : Residue.Depth.Flat (fun i => complexSeries ι (F i)))
    (h : ∀ j x, p (j+1) x = subst (Letter.step F) (p j x)) {n : ℕ} (j : ℕ)
    (t : Fin n → Letter.Pattern A) (L : (Fin n → ℝ) →L[ℝ] V) :
    (sample b u (p 0) j t L).Observed l (fun i => complexSeries ι (F i)) j := by
  intro i d
  change Tendsto (fun s => coeff d (complexSeries ι (series b u s (-(j:ℤ)) (t i)))) l
    (𝓝 (coeff d (Residue.Depth.rewind (fun i => complexSeries ι (F i)) j
      (complexSeries ι (p 0 (t i))))))
  rw [← rewind hz hF h]
  exact (Complex.continuous_ofReal.tendsto _).comp (hu _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
