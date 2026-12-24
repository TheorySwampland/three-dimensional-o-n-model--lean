module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Identity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Mean products of two currents in a stationary state. The local variation
of one current produces the contact form of the two generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace
open PhaseDiagram.Infrared (Generator flow)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

theorem continuous_current (i : Fin 3) (x : Site) :
    Continuous (current (N := N) β T i x) :=
  continuous_const.mul ((T.continuous.comp (continuous_site x)).inner (continuous_site _))

/-- Mean of the product of two currents, as a function of their displacement. -/
def pairing (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T S : SpinSpace N →L[ℝ] SpinSpace N) (i j : Fin 3) (x : Site) : ℝ :=
  ∫ σ, current β T i 0 σ * current β S j x σ ∂ν.toMeasure

/-- Mean contact form of two generators on the positive `j` bond at the origin. -/
def contact (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T S : SpinSpace N →L[ℝ] SpinSpace N) (j : Fin 3) : ℝ :=
  β * ∫ σ, ⟪T (σ 0).val,S (σ (Pi.single j 1)).val⟫_ℝ ∂ν.toMeasure

theorem current_shift (a x : Site) (i : Fin 3) (σ : SpinConfiguration N) :
    current β T i x (fun y => σ (a + y)) = current β T i (a + x) σ := by
  simp only [current,add_assoc]

theorem integral_shift (ht : IsTranslationInvariant ν) (a : Site)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F (fun x => σ (a + x)) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have h := integral_map (ht a).aemeasurable hF.aestronglyMeasurable
  rw [(ht a).map_eq] at h
  exact h.symm

theorem integral_currents (ht : IsTranslationInvariant ν) (i j : Fin 3) (x y : Site) :
    (∫ σ, current β T i x σ * current β S j y σ ∂ν.toMeasure) =
      pairing β ν T S i j (y - x) := by
  rw [pairing,← integral_shift ht x
    (F := fun σ => current β T i 0 σ * current β S j (y - x) σ)
    ((continuous_current i 0).mul (continuous_current j _))]
  simp only [current_shift,add_zero,add_sub_cancel]

theorem integrable_currents (i j : Fin 3) (x y : Site) :
    Integrable (fun σ : SpinConfiguration N => current β T i x σ * current β S j y σ)
      ν.toMeasure :=
  integrable_of_continuous ((continuous_current i x).mul (continuous_current j y))

theorem integral_divergence_current (ht : IsTranslationInvariant ν) (j : Fin 3) (x y : Site) :
    (∫ σ, divergence β T x σ * current β S j y σ ∂ν.toMeasure) =
      ∑ i : Fin 3, (pairing β ν T S i j (y - x) -
        pairing β ν T S i j (y - x + Pi.single i 1)) := by
  simp only [divergence,Finset.sum_mul,sub_mul]
  refine (integral_finsetSum _ fun i _ => (integrable_currents i j x y).sub
    (integrable_currents i j _ y)).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_currents i j x y) (integrable_currents i j _ y),
    integral_currents ht,integral_currents ht,sub_sub_eq_add_sub,sub_add_eq_add_sub]

theorem twist_eq (i j : Fin 3) (x : Site) :
    twist β ν T S i j x = (if i = j ∧ x = 0 then
      (contact β ν T S i + contact β ν S T i) / 2 else 0) - pairing β ν T S i j x := by
  unfold twist pairing
  dsimp only
  refine congrArg (· - _) ?_
  split_ifs with h
  · have hc (T S : SpinSpace N →L[ℝ] SpinSpace N) : Integrable (fun σ : SpinConfiguration N =>
        ⟪T (σ 0).val,S (σ (Pi.single i 1)).val⟫_ℝ) ν.toMeasure :=
      integrable_of_continuous ((T.continuous.comp (continuous_site 0)).inner
        (S.continuous.comp (continuous_site _)))
    rw [integral_add (hc T S) (hc S T),contact,contact]
    ring
  · rfl

theorem integral_contact (ht : IsTranslationInvariant ν) (j : Fin 3) (y : Site) :
    β * (∫ σ, ⟪T (σ y).val,S (σ (y + Pi.single j 1)).val⟫_ℝ ∂ν.toMeasure) =
      contact β ν T S j := by
  rw [contact,← integral_shift ht y
    (F := fun σ => ⟪T (σ 0).val,S (σ (Pi.single j 1)).val⟫_ℝ)
    ((T.continuous.comp (continuous_site 0)).inner
      (S.continuous.comp (continuous_site (Pi.single j 1))))]
  simp only [add_zero]

/-- The local variation of a current is supported on its two ends. -/
theorem integral_flux_current (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (hS : S.adjoint = -S) (g : Site →₀ ℝ) (j : Fin 3) (y : Site) :
    (∫ σ, flux β T g σ * current β S j y σ ∂ν.toMeasure) =
      g y * contact β ν T S j - g (y + Pi.single j 1) * contact β ν S T j := by
  have hc (T S : SpinSpace N →L[ℝ] SpinSpace N) : Continuous (fun σ : SpinConfiguration N =>
      ⟪T (σ y).val,S (σ (y + Pi.single j 1)).val⟫_ℝ) :=
    (T.continuous.comp (continuous_site y)).inner (S.continuous.comp (continuous_site _))
  let G (σ : SpinConfiguration N) : ℝ :=
    β * (g (y + Pi.single j 1) * ⟪S (σ y).val,T (σ (y + Pi.single j 1)).val⟫_ℝ -
      g y * ⟪T (σ y).val,S (σ (y + Pi.single j 1)).val⟫_ℝ)
  have hG : Continuous G := continuous_const.mul
    ((continuous_const.mul (hc S T)).sub (continuous_const.mul (hc T S)))
  rw [flux_identity hg hT g (continuous_current j y) hG]
  · rw [integral_const_mul,integral_sub
      ((integrable_of_continuous (hc S T)).const_mul _)
      ((integrable_of_continuous (hc T S)).const_mul _),integral_const_mul,integral_const_mul,
      ← integral_contact ht j y,← integral_contact ht j y]
    ring
  · intro t σ
    have hs : HasDerivAt (fun r => S (flow (generator T hT) g r σ y).val)
        (g y • S (T (flow (generator T hT) g t σ y).val)) t := by
      refine (S.hasFDerivAt.comp_hasDerivAt t
        (PhaseDiagram.Infrared.hasDerivAt_flow (generator T hT) g t σ y)).congr_deriv ?_
      exact map_smul S _ _
    refine ((HasDerivAt.inner ℝ hs (PhaseDiagram.Infrared.hasDerivAt_flow (generator T hT) g t σ
      (y + Pi.single j 1))).const_mul β).congr_deriv ?_
    rw [real_inner_smul_right,real_inner_smul_left,skew_inner hS (T _)]
    change _ = β * (_ - _)
    dsimp only [generator]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
