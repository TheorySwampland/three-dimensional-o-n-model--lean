module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Cyclic
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Domination
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Density

import Mathlib.Tactic.Ring

/-! Restrict the inserted form to the cyclic space of the end vector,
as in prism/layer.md, lines 43–59. Dividing once by the scale of
the transfer accounts for the edge carrying the observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable {A : Transfer X} {D : C(X × X,ℝ)} {K : ℝ}

def cyclicForm (A : Transfer X) (D : C(X × X,ℝ)) :
    Polynomial ℝ →ₗ[ℝ] Polynomial ℝ →ₗ[ℝ] ℝ :=
  A.scale⁻¹ • (A.observable D).compl₁₂ A.cyclic A.cyclic

theorem cyclicForm_apply (p q : Polynomial ℝ) :
    cyclicForm A D p q = A.observable D (A.cyclic p) (A.cyclic q) / A.scale := by
  simp only [cyclicForm,LinearMap.smul_apply,smul_eq_mul,LinearMap.compl₁₂_apply,div_eq_mul_inv]
  exact mul_comm _ _

theorem cyclicForm_pow (i j : ℕ) :
    cyclicForm A D (Polynomial.X ^ i) (Polynomial.X ^ j) =
      A.observable D (A.state i) (A.state j) / A.scale ^ (i+1+j) := by
  rw [cyclicForm_apply,A.cyclic_X_pow,A.cyclic_X_pow,pow_add,pow_succ]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

theorem Dominated.poly_bound (h : Dominated A D K) (p q : Polynomial ℝ) :
    ‖cyclicForm A D p q‖ ≤ K * Real.sqrt (energy A.spectral.toMeasure (poly p)) *
      Real.sqrt (energy A.spectral.toMeasure (poly q)) := by
  have hb := h.bound (A.cyclic p) (A.cyclic q)
  rw [A.cyclic_energy,A.cyclic_energy,Real.sqrt_mul A.scale_pos.le,
    Real.sqrt_mul A.scale_pos.le] at hb
  rw [cyclicForm_apply,norm_div,Real.norm_of_nonneg A.scale_pos.le,div_le_iff₀ A.scale_pos]
  refine hb.trans_eq ?_
  conv_rhs => rw [← Real.mul_self_sqrt A.scale_pos.le]
  simp only [energy,poly_apply]
  ac_rfl

theorem Dominated.represent (h : Dominated A D K) :
    ∃ M : E →L[ℝ] E →L[ℝ] ℝ, (∀ p q, M (poly p) (poly q) = cyclicForm A D p q) ∧
      ∀ f g, ‖M f g‖ ≤ K * Real.sqrt (energy A.spectral.toMeasure f) *
        Real.sqrt (energy A.spectral.toMeasure g) :=
  exists_energy_extension A.spectral.toMeasure (cyclicForm A D) h.nonneg h.poly_bound

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
