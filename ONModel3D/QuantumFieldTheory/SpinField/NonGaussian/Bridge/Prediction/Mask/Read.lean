module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Probe

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Field

/-! Read the clone limit against the original product spin law.
The boundary factor is independent of the remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

def fixedFactor (g : Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2) :=
  Real.exp (quadratic g (fixed S ξ)).re

def coefficients (g : Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2) (q : I → ℝ) :=
  Clone.sum (mask g S).jump (field g S (fixed S ξ)) (Clone.circle q)

variable (g : Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2)

theorem factor_pos : 0 < fixedFactor g S ξ := Real.exp_pos _

theorem factor_eq : (fixedFactor g S ξ:ℂ) = Complex.exp (quadratic g (fixed S ξ)) := by
  rw [fixedFactor,Complex.ofReal_exp]
  congr 1
  rw [expand_quadratic]
  have he (e : E) : ∀ t : ℝ, ((g.coupling e:ℂ) * t).im = 0 := by intro; simp
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im,Complex.im_sum]
  exact (Finset.sum_eq_zero fun i _ => he i _).symm

theorem field_density (q : I → ℝ) (η : I → Spin 2) :
    (fixedFactor g S ξ:ℂ) * Complex.exp
      (Clone.action (mask g S).jump (field g S (fixed S ξ)) (spin q η)) =
      density g (freeze S q) (splice S η ξ) := by
  rw [factor_eq,← exponential,freeze_spin,field_action,Complex.exp_add,mul_comm]

theorem read {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) :
    (fixedFactor g S ξ:ℂ) * coefficients g S ξ q p n =
      ∫ η, Clone.term q p n (XY.points I η) *
        (density g (freeze S q) (splice S η ξ):ℂ) ∂LeeYang.prior I 2 := by
  rw [coefficients,Clone.integral_sum _ _ hq,
    ← (XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [← field_density g S ξ q η,mul_left_comm]
  rfl

theorem zero_eq {q : I → ℝ} (hq : 0 ≤ q) :
    fixedFactor g S ξ * Clone.zero (coefficients g S ξ q) = fixedVacuum g S ξ (freeze S q) := by
  have he := read g S ξ hq 0 0
  simp only [Clone.term_zero,one_mul,integral_complex_ofReal] at he
  simpa only [Clone.zero,fixedVacuum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using congrArg Complex.re he

theorem axis {I : Type} (i : Fin 2) (η : I → Spin 2) (x : I) :
    (XY.complexCoord (EuclideanSpace.single i 1) * conj (XY.point (η x):ℂ)).re =
      coord i x η := by
  have he := XY.complexCoord.inner_map_map (EuclideanSpace.single i 1) (η x).val
  rw [real_inner_comm,Complex.inner] at he
  erw [EuclideanSpace.inner_single_left] at he
  change (XY.complexCoord (EuclideanSpace.single i 1) * conj (XY.complexCoord (η x).val)).re = _
  simpa only [coord,star_trivial,starRingEnd_apply,one_mul] using! he

theorem axis_norm (i : Fin 2) :
    ‖XY.complexCoord (EuclideanSpace.single i 1)‖ = 1 := by
  rw [XY.complexCoord.norm_map]
  erw [EuclideanSpace.single,PiLp.norm_single,norm_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
