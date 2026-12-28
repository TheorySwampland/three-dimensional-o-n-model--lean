module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! A derivative acts in exactly one slot of a labelled word. Simultaneous
continuity in the log spacing and the spin configuration justifies
differentiation under the fixed lattice measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Filter MeasureTheory FirstZero.Ball
open Speed (spacing)
open StatisticalMechanics.PhaseDiagram.Infrared (hasDerivAt_integral_compact)

variable {S : LatticeFamily} {n : ℕ} (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- Unnormalized labelled moment with the physical cell volume on each leg. -/
def rawWord (S : LatticeFamily) (t : ℝ) (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∫ σ, ∏ j, sample S (l j) (f j) t σ ∂ν.toMeasure

variable (hS : IsRawField S) (l : Fin n → Fin 2) (f : Fin n → RealTest)

include hS in
theorem word_law (z : Spacing → Spacing) (t : ℝ) :
    RealWord (law ν S z (spacing t)) l f =
      (z (spacing t)).val ^ n * rawWord ν S t l f := by
  unfold RealWord law
  rw [(lattice_scaled hS z).mixedMoment_map ν (spacing t)]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const,
    integral_const_mul, rawWord, sample]

private theorem product_update (S : LatticeFamily) (t : ℝ) (σ : SpinConfiguration 2)
    (i : Fin n) (g : RealTest) :
    (∏ j, sample S (l j) (Function.update f i g j) t σ) =
      (∏ j ∈ Finset.univ.erase i, sample S (l j) (f j) t σ) * sample S (l i) g t σ := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  refine congrArg (· * sample S (l i) g t σ) (Finset.prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

include hS in
theorem hasDerivAt_rawWord (t : ℝ) :
    HasDerivAt (fun s => rawWord ν S s l f)
      (∑ i, rawWord ν S t l (Function.update f i (generator (f i)))) t := by
  let P (g : Fin n → RealTest) (s : ℝ) (σ : SpinConfiguration 2) :=
    ∏ j, sample S (l j) (g j) s σ
  let g (i : Fin n) := Function.update f i (generator (f i))
  let D (s : ℝ) (σ : SpinConfiguration 2) := ∑ i, P (g i) s σ
  have hc (w) : Continuous (Function.uncurry (P w)) :=
    continuous_finsetProd _ fun j _ => continuous_sample (l j) (w j) hS
  have hp (w s) : Continuous (P w s) := (hc w).comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (Function.uncurry D) :=
    continuous_finsetSum _ fun i _ => hc (g i)
  have h (s : ℝ) (σ : SpinConfiguration 2) : HasDerivAt (fun u => P f u σ) (D s σ) s := by
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => hasDerivAt_sample (l i) (f i) σ hS s)).congr_deriv ?_
    exact Finset.sum_congr rfl fun i _ => (product_update l f S s σ i _).symm
  have he := hasDerivAt_integral_compact (μ := ν.toMeasure) (P f) D (hp f) hd h t
  unfold D at he
  rw [integral_finsetSum _ (fun i _ =>
    (hp (g i) t).integrable_of_hasCompactSupport (.of_compactSpace _))] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
