module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle

/-! The sum and difference of two independent uniform angles have the
product law again. These coordinates turn paired real parts into products
of two real parts or of two imaginary parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

theorem exists_square_root (z : Circle) : ∃ w : Circle, w*w = z := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t/2),by rw [← Circle.exp_add,add_halves]⟩

theorem real_div (a b : Circle) : re (a/b) = re a * re b + im a * im b := by
  simp only [re,im,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]

theorem real_mul (a b : Circle) : re (a*b) = re a * re b - im a * im b :=
  Complex.mul_re _ _

theorem real_add_pair (a b z : Circle) :
    re (a/b) + re (a*b*(z*z)) = 2 * re (a*z) * re (b*z) := by
  rw [show a*b*(z*z) = (a*z)*(b*z) by ac_rfl,← mul_div_mul_right_eq_div a b z,
    real_div,real_mul (a*z) (b*z)]
  ring

theorem real_sub_pair (a b z : Circle) :
    re (a/b) - re (a*b*(z*z)) = 2 * im (a*z) * im (b*z) := by
  rw [show a*b*(z*z) = (a*z)*(b*z) by ac_rfl,← mul_div_mul_right_eq_div a b z,
    real_div,real_mul (a*z) (b*z)]
  ring

variable {I : Type}

def doubleAngles (I : Type) :
    ((I → Circle) × (I → Circle)) →* ((I → Circle) × (I → Circle)) where
  toFun p := (p.1 / p.2,p.1 * p.2)
  map_one' := by simp
  map_mul' := by
    intro x y
    exact Prod.ext (by simp [div_eq_mul_inv]; ac_rfl) (by simp; ac_rfl)

theorem doubleAngles_surjective (I : Type) : Function.Surjective (doubleAngles I) := by
  rintro ⟨x,y⟩
  choose w hw using fun i => exists_square_root (y i / x i)
  have he : w*w = y/x := funext hw
  refine ⟨(x*w,w),Prod.ext ?_ ?_⟩
  · change x*w/w = x
    exact mul_div_cancel_right _ _
  · change x*w*w = y
    rw [mul_assoc,he,mul_div_cancel]

theorem continuous_doubleAngles (I : Type) : Continuous (doubleAngles I) :=
  (continuous_fst.div' continuous_snd).prodMk (continuous_fst.mul continuous_snd)

variable [Fintype I]

theorem doubleAngles_preserving (I : Type) [Fintype I] :
    MeasurePreserving (doubleAngles I) ((product I).prod (product I))
      ((product I).prod (product I)) :=
  MonoidHom.measurePreserving (continuous_doubleAngles I) (doubleAngles_surjective I) rfl

theorem integral_doubleAngles {K : ((I → Circle) × (I → Circle)) → ℝ} (hk : Continuous K) :
    (∫ a, ∫ b, K (a/b,a*b) ∂product I ∂product I) =
      ∫ x, ∫ y, K (x,y) ∂product I ∂product I := by
  let ρ := (product I).prod (product I)
  have hi : Integrable K ρ := hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd := doubleAngles_preserving I
  have he : (∫ p, K (doubleAngles I p) ∂ρ) = ∫ p, K p ∂ρ := by
    rw [← integral_map hd.aemeasurable hk.aestronglyMeasurable,hd.map_eq]
  exact (integral_prod _ (hd.integrable_comp_of_integrable hi)).symm.trans
    (he.trans (integral_prod _ hi))

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
