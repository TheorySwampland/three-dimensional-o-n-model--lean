module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Tensor

/-! Choose the complex phase before taking the next sign. One
specified real linear reading stays unchanged on both children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate

theorem choose_phase (p q : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℂ, ‖t‖^2 = (r^2)⁻¹ ∧ (t*p + conj t*q).re = 0 := by
  let c := p + conj q
  suffices ∃ t : ℂ, ‖t‖^2 = (r^2)⁻¹ ∧ (t*c).re = 0 by
    obtain ⟨t,ht,h⟩ := this
    exact ⟨t,ht,by
      simpa only [c,mul_add,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
        neg_mul,mul_neg] using h⟩
  by_cases h : c = 0
  · exact ⟨(r:ℂ)⁻¹,by rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_pow],
      by rw [h,mul_zero]; rfl⟩
  have hn := norm_pos_iff.mpr h
  refine ⟨Complex.I * conj c / (↑(r*‖c‖:ℝ) : ℂ),?_,?_⟩
  · rw [norm_div,norm_mul,Complex.norm_I,RCLike.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),one_mul]
    field_simp
  rw [div_mul_eq_mul_div,mul_assoc,← Complex.normSq_eq_conj_mul_self]
  simp [Complex.div_re]

theorem phase_bound {P U V W : ℂ} {a : ℝ} (h : (conj P * U - ↑a * (conj P * P)).re = 0) :
    (conj U * V + conj P * W - ↑(2*a:ℝ) * (conj P * V)).re ≤ ‖P*W - U*V‖ := by
  refine (Complex.abs_re_le_norm _ |>.trans' (le_abs_self _)).trans ?_
  push_cast
  by_cases hp : P = 0
  · simp only [hp,map_zero,zero_mul,add_zero,mul_zero,sub_zero,zero_sub,norm_neg,
      norm_mul,RCLike.norm_conj,le_refl]
  have ha : conj P * U + conj U * P = 2 * (a:ℂ) * (conj P * P) := by
    apply Complex.ext <;>
      simp only [Complex.sub_re,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.re_ofNat,
        Complex.im_ofNat] at h ⊢ <;> linarith
  have he : (conj U * V + conj P * W - 2 * (a:ℂ) * (conj P * V)) * P =
      conj P * (P*W-U*V) := by linear_combination V * ha
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hp)
  rw [← norm_mul,he,norm_mul,RCLike.norm_conj,mul_comm]

variable {I : Type} [DecidableEq I] [Fintype I]

def rank (v : I → ℂ) : Operator I := first (fun i => conj (v i)) * second v

def tick (r : ℝ) (v : I → ℂ) : Operator I := 1 + ((r^2)⁻¹:ℝ) • rank v

def blend (x y : Pair I) : Pair I := (2:ℂ)⁻¹ • (x+y)

theorem rank_apply (v : I → ℂ) (z : Vec I) :
    rank v (pair z z) = pair (diff v z) (diff v z) := by
  change first _ (second _ _) = _
  rw [second_pair,first_pair]

omit [DecidableEq I] [Fintype I] in
theorem sign_pair (z u : Vec I) (t : ℂ) :
    pair (z+t • u) (z+t • u) = pair z z + (‖t‖^2:ℝ) • pair u u +
      (t • pair z u + conj t • pair u z) := by
  funext p
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,
    Complex.real_smul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

theorem phase_pair (z : Vec I) (v : I → ℂ) {r : ℝ} (hr : 0 < r) (F : Pair I →ₗ[ℂ] ℂ) :
    ∃ t : ℂ, ‖t‖^2 = (r^2)⁻¹ ∧
      let A := pair (z+t • diff v z) (z+t • diff v z)
      let B := pair (z+(-t) • diff v z) (z+(-t) • diff v z)
      let X := tick r v (pair z z)
      X = blend A B ∧ (F A).re = (F X).re ∧ (F B).re = (F X).re := by
  obtain ⟨t,ht,h⟩ := choose_phase (F (pair z (diff v z))) (F (pair (diff v z) z)) hr
  refine ⟨t,ht,?_⟩
  simp only [tick,add_apply,smul_apply,one_apply_eq_self,
    rank_apply,sign_pair,norm_neg,ht,map_neg]
  simp only [neg_smul]
  constructor
  · funext p
    simp only [blend,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
    ring
  simp only [map_add,map_neg,map_smul,smul_eq_mul,Complex.add_re,Complex.neg_re] at *
  constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
