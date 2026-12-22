module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Read
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Continuous

/-! Read both orientations of the complex four labels as the
product of the prescribed real coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open Clone (single term)

variable (g : Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2)

omit [Fintype I] in
theorem freeze_one : freeze S 1 = 1 := by funext i; simp [freeze]

theorem test_eq (p n : I → ℕ) (u : ℂ) :
    fixedFactor g S ξ * (u * coefficients g S ξ 1 p n).re =
      ∫ η, (u * term 1 p n (XY.points I η)).re * density g 1 (splice S η ξ) ∂LeeYang.prior I 2 := by
  have he := read g S ξ (q := 1) zero_le_one p n
  rw [freeze_one] at he
  have hc : Continuous (fun η => u * term 1 p n (XY.points I η) *
      (density g 1 (splice S η ξ):ℂ)) :=
    (continuous_const.mul ((term 1 p n).continuous.comp (XY.points I).continuous)).mul
      (Complex.continuous_ofReal.comp ((density_cont g).comp (continuous_const.prodMk
        ((continuous_splice S).comp (continuous_id.prodMk continuous_const)))))
  have hi := hc.integrable_of_hasCompactSupport (μ := LeeYang.prior I 2) (.of_compactSpace _)
  have ht := congrArg (fun x => (u*x).re) he
  rw [mul_left_comm,← integral_const_mul] at ht
  simp only [← mul_assoc u (term 1 p n _)] at ht
  have he' := ht.trans (integral_re hi).symm
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero] using he'

def unit (i : Fin 2) := XY.complexCoord (EuclideanSpace.single i 1)

omit [Fintype I] [DecidableEq I] in
theorem evaluate (η : I → Spin 2) (x : I) :
    Clone.amplitude 1 (XY.points I η) x = (XY.point (η x):ℂ) := by
  simp only [Clone.amplitude,Pi.one_apply,Real.sqrt_one,Complex.ofReal_one,one_mul]
  rfl

variable {a b : I}

theorem first_eq (i : Fin 2) (ha : a ∉ S) :
    fixedFactor g S ξ * Clone.one (coefficients g S ξ 1) a (unit i) =
      fixedMoment g S ξ (coord i a) := by
  rw [Clone.one,test_eq,fixedMoment]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  have h := Clone.term_right 1 0 0 (XY.points I η) a
  rw [zero_add,evaluate,Clone.term_zero,mul_one] at h
  simp only [h,unit,axis,coord,splice,ite_eq_right ha]

theorem product_eq (i : Fin 2) (η : I → Spin 2) (a b : I) :
    (conj (unit i) * unit i * term 1 (single a) (single b) (XY.points I η)).re +
      (unit i * unit i * term 1 0 (single b + single a) (XY.points I η)).re =
      2 * (coord i a η * coord i b η) := by
  have h := Clone.term_right 1 0 0 (XY.points I η) b
  rw [zero_add,evaluate,Clone.term_zero,mul_one] at h
  have hg := Clone.term_left 1 0 (single b) (XY.points I η) a
  rw [zero_add,evaluate,h] at hg
  rw [hg,Clone.term_right,evaluate,h,← axis,← axis]
  simp only [unit,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem second_eq (i : Fin 2) (ha : a ∉ S) (hb : b ∉ S) :
    fixedFactor g S ξ * Clone.two (coefficients g S ξ 1) a b (unit i) =
      2 * fixedMoment g S ξ (fun η => coord i a η * coord i b η) := by
  have hi (p n : I → ℕ) (u : ℂ) : Integrable
      (fun η => (u * term 1 p n (XY.points I η)).re * density g 1 (splice S η ξ))
      (LeeYang.prior I 2) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact (Complex.continuous_re.comp (continuous_const.mul
      ((term 1 p n).continuous.comp (XY.points I).continuous))).mul
      ((density_cont g).comp (continuous_const.prodMk
        ((continuous_splice S).comp (continuous_id.prodMk continuous_const))))
  rw [Clone.two,mul_add,test_eq,test_eq,← integral_add (hi _ _ _) (hi _ _ _),
    fixedMoment,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [← add_mul,product_eq]
  simp only [coord,splice,ite_eq_right ha,ite_eq_right hb,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
