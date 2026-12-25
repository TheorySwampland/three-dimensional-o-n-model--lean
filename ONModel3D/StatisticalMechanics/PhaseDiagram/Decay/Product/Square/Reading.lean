module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Average
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model

/-! The reading and the energy of the two copies as finite sums of products
of two independent labels, non-gaussianity/reconnect/product.md, section on
finite graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {Y I : Type} [Fintype I]

/-- The product of the two labels, the first copy `z` carrying the square at
`o` and the second copy `w` the ordinary pair. -/
def reading (f : I → ℝ) (o : I) (z w : I → ℂ) : ℝ :=
  ∑ a, ∑ b, f a * f b * ((w a * conj (w b)).re * (z o^2 * conj (z a) * conj (z b)).re)

theorem reading_eq (f : I → ℝ) (o : I) (z w : I → ℂ) :
    reading f o z w = (z o^2 * (∑ a, (f a : ℂ) * (conj (z a) * w a)) *
      ∑ b, (f b : ℂ) * (conj (z b) * conj (w b))).re := by
  have hz : ∑ a, ∑ b, f a * f b * ((w a * conj (w b)).im * (z o^2 * conj (z a) * conj (z b)).im) = 0 := by
    have hs := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a b =>
      f a * f b * ((w a * conj (w b)).im * (z o^2 * conj (z a) * conj (z b)).im))
    have hn (a b : I) : f a * f b * ((w a * conj (w b)).im * (z o^2 * conj (z a) * conj (z b)).im) =
        -(f b * f a * ((w b * conj (w a)).im * (z o^2 * conj (z b) * conj (z a)).im)) := by
      have h1 : (w b * conj (w a)).im = -(w a * conj (w b)).im := by
        simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
        ring
      rw [h1,mul_right_comm (z o^2) (conj (z b))]
      ring
    have he : ∑ a, ∑ b, f a * f b * ((w a * conj (w b)).im * (z o^2 * conj (z a) * conj (z b)).im) =
        -∑ a, ∑ b, f b * f a * ((w b * conj (w a)).im * (z o^2 * conj (z b) * conj (z a)).im) := by
      simp only [← Finset.sum_neg_distrib,← hn]
    rw [← hs] at he
    linarith
  rw [mul_assoc,Finset.sum_mul_sum,Finset.mul_sum,Complex.re_sum,← sub_zero (reading f o z w),
    ← hz,reading,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Complex.re_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_sub,mul_comm (w a * conj (w b)).re,mul_comm (w a * conj (w b)).im,← Complex.mul_re,
    ← Complex.re_ofReal_mul]
  congr 1
  push_cast
  ring

/-- The feature of one angle configuration. -/
def feature (f r : I → ℝ) (o : I) (a : I → Circle) : ℂ :=
  (a o : ℂ)^2 * ∑ b, (f b * r b : ℝ) * conj (a b : ℂ)^2

theorem continuous_feature (f r : I → ℝ) (o : I) : Continuous (feature f r o) := by
  have hc (b : I) : Continuous fun a : I → Circle => (a b : ℂ) :=
    continuous_subtypeVal.comp (continuous_apply b)
  exact ((hc o).pow 2).mul (continuous_finsetSum _ fun b _ =>
    continuous_const.mul ((Complex.continuous_conj.comp (hc b)).pow 2))

theorem reading_phase (f r q : I → ℝ) (o : I) (a b : I → Circle) :
    reading f o (fun x => (r x : ℂ) * ((a x/b x : Circle) : ℂ))
      (fun x => (q x : ℂ) * ((a x*b x : Circle) : ℂ)) =
    r o^2 * (feature f (fun x => r x * q x) o a * conj (feature f (fun x => r x * q x) o b)).re := by
  have hu (c : Circle) : (c : ℂ) * conj (c : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  rw [reading_eq,← Complex.re_ofReal_mul]
  have h1 (x : I) : conj ((r x : ℂ) * ((a x/b x : Circle) : ℂ)) * ((q x : ℂ) *
      ((a x*b x : Circle) : ℂ)) = (r x * q x : ℝ) * (b x : ℂ)^2 := by
    simp only [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_conj,Complex.ofReal_mul]
    linear_combination (r x : ℂ) * q x * (b x : ℂ)^2 * hu (a x)
  have h2 (x : I) : conj ((r x : ℂ) * ((a x/b x : Circle) : ℂ)) * conj ((q x : ℂ) *
      ((a x*b x : Circle) : ℂ)) = (r x * q x : ℝ) * conj (a x : ℂ)^2 := by
    simp only [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_conj,Complex.ofReal_mul]
    linear_combination (r x : ℂ) * q x * conj (a x : ℂ)^2 * hu (b x)
  simp only [h1,h2]
  simp only [feature,map_mul,map_sum,map_pow,Complex.conj_ofReal,Complex.conj_conj,
    div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.ofReal_mul,← mul_assoc]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
