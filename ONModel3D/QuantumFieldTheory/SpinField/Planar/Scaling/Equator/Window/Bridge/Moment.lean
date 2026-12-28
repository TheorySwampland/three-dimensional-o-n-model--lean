module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mixed

/-! Convert two oriented probes into a real mixed moment and keep
one factor of the partition function in the covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

open NonGaussian.Bridge.Prediction.Clone (single term)
namespace Tilt
variable {g : NonGaussian.Bridge.Graph I E} {S : Finset I} (T : Tilt g S)

theorem test_eq (p n : I → ℕ) (u : ℂ) :
    T.scale * (u * T.coefficient 1 p n).re =
      ∫ η, (u * term 1 p n (XY.points I η)).re * T.weight 1 η ∂LeeYang.prior I 2 := by
  have he := T.read (q := 1) zero_le_one p n
  rw [freeze_one] at he
  have hc : Continuous (fun η => u * term 1 p n (XY.points I η) *
      (T.weight 1 η:ℂ)) :=
    (continuous_const.mul ((term 1 p n).continuous.comp (XY.points I).continuous)).mul
      (Complex.continuous_ofReal.comp (T.weight_cont 1))
  have hi := hc.integrable_of_hasCompactSupport (μ := LeeYang.prior I 2) (.of_compactSpace _)
  have ht := congrArg (fun x => (u*x).re) he
  rw [mul_left_comm,← integral_const_mul] at ht
  simp only [← mul_assoc u (term 1 p n _)] at ht
  have he' := ht.trans (integral_re hi).symm
  simpa only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero] using he'

theorem first_eq (i : Fin 2) (a : I) :
    T.scale * Clone.one (T.coefficient 1) a (unit i) =
      T.moment (coord i a) := by
  rw [Clone.one,T.test_eq,moment]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  have h := Clone.term_right 1 0 0 (XY.points I η) a
  rw [zero_add,evaluate,Clone.term_zero,mul_one] at h
  simp only [h,unit,axis]

theorem product_eq (i j : Fin 2) (η : I → Spin 2) (a b : I) :
    (conj (unit i) * unit j * term 1 (single a) (single b) (XY.points I η)).re +
      (unit i * unit j * term 1 0 (single b + single a) (XY.points I η)).re =
      2 * (coord i a η * coord j b η) := by
  have h := Clone.term_right 1 0 0 (XY.points I η) b
  rw [zero_add,evaluate,Clone.term_zero,mul_one] at h
  have hg := Clone.term_left 1 0 (single b) (XY.points I η) a
  rw [zero_add,evaluate,h] at hg
  rw [hg,Clone.term_right,evaluate,h,← axis,← axis]
  simp only [unit,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem second_eq (i j : Fin 2) (a b : I) :
    T.scale * product (T.coefficient 1) a b (unit i) (unit j) =
      2 * T.moment (fun η => coord i a η * coord j b η) := by
  have hi (p n : I → ℕ) (u : ℂ) : Integrable
      (fun η => (u * term 1 p n (XY.points I η)).re * T.weight 1 η)
      (LeeYang.prior I 2) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact (Complex.continuous_re.comp (continuous_const.mul
      ((term 1 p n).continuous.comp (XY.points I).continuous))).mul
      (T.weight_cont 1)
  rw [product,mul_add,T.test_eq,T.test_eq,← integral_add (hi _ _ _) (hi _ _ _),
    moment,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [← add_mul, product_eq]
  rw [mul_assoc]

theorem covariance_eq (i j : Fin 2) (a b : I) :
    2 * T.covariance i j a b = T.scale *
      (contrast (T.coefficient 1) a b (unit i) (unit j) / T.normal 1) := by
  have h₀ := T.normal_pos 1
  have hc := T.pos
  have h₁ := T.normal_eq 1
  rw [freeze_one] at h₁
  have hn : Clone.zero (T.coefficient 1) = T.normal 1 := T.represents 1 zero_le_one le_rfl
  rw [covariance,mul_sub,← T.second_eq i j a b,← T.first_eq i a,← T.first_eq j b,
    ← h₁,contrast,hn]
  field_simp

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
