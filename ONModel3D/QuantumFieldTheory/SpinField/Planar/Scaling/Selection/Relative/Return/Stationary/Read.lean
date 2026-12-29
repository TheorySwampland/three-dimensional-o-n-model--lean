module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Law

/-! One quotient reading applies to the potential, the formal
posterior, and every scalar projection of either. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open MvPowerSeries Module
open Reference.Action Reference.Action.Series
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {ι : Type} [Fintype ι] {F G f : ι → MvPowerSeries ι ℝ}

def atRoot (F : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (f : ι → MvPowerSeries ι ℝ) (hf : ∀ i, constantCoeff (f i) = 0) :
    MvPowerSeries ι ℝ →ₐ[ℝ] QuotientRing ι F M :=
  (read F M).comp (substAlgHom (hasSubst_of_constantCoeff_zero hf))

theorem atRoot_apply (hf : ∀ i, constantCoeff (f i) = 0) (M : ℕ) (p : MvPowerSeries ι ℝ) :
    atRoot F M f hf p = read F M (subst f p) :=
  congrArg (read F M) (substAlgHom_apply (hasSubst_of_constantCoeff_zero hf) p)

theorem atRoot_step (hF : ∀ i, constantCoeff (F i) = 0)
    (hG : ∀ i, constantCoeff (G i) = 0) (hf : ∀ i, constantCoeff (f i) = 0)
    (h : ∀ i, subst (step F) (f i) = subst f (step G i))
    (M : ℕ) (p : MvPowerSeries ι ℝ) :
    atRoot F M f hf (subst (step G) p) = atRoot F M f hf p := by
  simp only [atRoot_apply]
  have hf' := hasSubst_of_constantCoeff_zero hf
  have hF' := hasSubst_of_constantCoeff_zero (step_zero hF)
  have hG' := hasSubst_of_constantCoeff_zero (step_zero hG)
  rw [subst_comp_subst_apply hG' hf',← funext h,← subst_comp_subst_apply hf' hF',read_step hF]

theorem atRoot_position (hf : ∀ i, constantCoeff (f i) = 0) (M : ℕ) (i : ι) :
    atRoot F M f hf (X i) = read F M (f i) := by
  rw [atRoot_apply,subst_X (hasSubst_of_constantCoeff_zero hf)]

theorem atRoot_change [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hF : ∀ i, constantCoeff (F i) = 0)
    (hG : ∀ i, constantCoeff (G i) = 0) (hf : ∀ i, constantCoeff (f i) = 0)
    (h : ∀ i, subst (step F) (f i) = subst f (step G i))
    (M : ℕ) (L : E →ₗ[ℝ] ℝ) (H : Series ι E) :
    atRoot F M f hf (evaluate L (change (step G) H)) = atRoot F M f hf (evaluate L H) := by
  rw [evaluate_change (step_zero hG),atRoot_step hF hG hf h]

theorem atRoot_law [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : (ι →₀ ℕ) → Module.End ℝ E} {q : Dual ℝ E} {e : E}
    {Q : Series ι (Dual ℝ E)} {b : ι → MvPowerSeries ι ℝ}
    (hF : ∀ i, constantCoeff (F i) = 0)
    (hG : ∀ i, constantCoeff (G i) = 0) (hf : ∀ i, constantCoeff (f i) = 0)
    (h : ∀ i, subst (step F) (f i) = subst f (step G i))
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst (step G) (b i) = X i)
    (hQ : Center.Law G A q e Q) (M : ℕ) :
    atRoot F M f hf (Center.reading Q (embed e)) = 1 ∧
      ∀ u : E, atRoot F M f hf (Center.reading Q (embed u)) =
        atRoot F M f hf (Center.reading Q (backward b A (embed u))) := by
  refine ⟨by rw [hQ.normalized,map_one],fun u => ?_⟩
  rw [hQ.reverse hG hb hab u,atRoot_step hF hG hf h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
