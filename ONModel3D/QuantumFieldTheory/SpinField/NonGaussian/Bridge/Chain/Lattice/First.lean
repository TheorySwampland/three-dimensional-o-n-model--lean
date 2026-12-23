module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Vertex

/-! The first time moment of one chain is the windowed reading of a double mark. Cauchy-Schwarz passes from the first moment of a dominated mark to all higher moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Marks (dose powerTime ensemble)
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
  {w V V' : I → ℝ}

theorem chain_first (g : Graph I E) (a b y : I) :
    Marked.total g 1 a b (fun r => ENNReal.ofReal (1-r y)) = ENNReal.ofReal (pairResponse g 1 a b y/2) := by
  have h := Marked.first g (q := 1) (by exact zero_le_one) le_rfl a b (Y := {y}) (fun _ _ => rfl) one_pos
  simp only [Marked.unitTime,Marked.stay,Finset.sum_singleton,div_one] at h
  exact h

/-- The mean of one mark is half the pairing of its double site with the two windows. -/
theorem time_first (hw : 0 ≤ w) (V : I → ℝ) :
    powerTime g w V 1 1 = ∑ y, V y * ((∑ a, ∑ b, w a * w b * pairResponse g 1 a b y)/2) := by
  have hf := Marks.ensemble_finite g hw 1
  have hc (y : I) : Continuous fun r : I → ℝ => 1-r y := by fun_prop
  have hi (y : I) : ∫ r, (1-r y) ∂ensemble g w 1 = (∑ a, ∑ b, w a * w b * pairResponse g 1 a b y)/2 := by
    have hp (a b : I) : 0 ≤ pairResponse g 1 a b y := pairResponse_nonneg g (by exact zero_le_one) a b y
    have hn : 0 ≤ (∑ a, ∑ b, w a * w b * pairResponse g 1 a b y)/2 :=
      div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hw a) (hw b)) (hp a b)) two_pos.le
    rw [← ENNReal.ofReal_eq_ofReal_iff (Marks.integral_nonneg (f := fun r => 1-r y) g w 1 fun r _ hr => sub_nonneg.mpr (hr y)) hn,
      ofReal_integral_eq_lintegral_ofReal (Marks.ensemble_integrable g hw 1 (hc y))
        ((Marks.ensemble_bound g w 1).mono fun r hr => sub_nonneg.mpr (hr.2 y)),
      ensemble_one g w (hc y).measurable.ennreal_ofReal,window]
    simp only [chain_first,Finset.sum_div]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      div_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (hp a b)) two_pos.le]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ =>
      div_nonneg (mul_nonneg (mul_nonneg (hw a) (hw b)) (hp a b)) two_pos.le,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ENNReal.ofReal_mul (hw b),← ENNReal.ofReal_mul (hw a)]
    congr 1
    ring
  simp only [powerTime,pow_one,dose,Pi.one_apply]
  rw [integral_finsetSum _ fun y _ => (Marks.ensemble_integrable g hw 1 (hc y)).const_mul (V y)]
  exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul,hi y]

theorem time_mono (g : Graph I E) (hw : 0 ≤ w) (hV : 0 ≤ V) (h : V ≤ V') (m : ℕ) :
    powerTime g w V 1 m ≤ powerTime g w V' 1 m := by
  refine integral_mono_ae (Marks.ensemble_integrable g hw 1 ((Marks.dose_cont V 1).pow m))
    (Marks.ensemble_integrable g hw 1 ((Marks.dose_cont V' 1).pow m)) ?_
  filter_upwards [Marks.ensemble_bound g w 1] with r hr
  exact pow_le_pow_left₀ (Marks.dose_nonneg hV hr.2)
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sub_nonneg.mpr (hr.2 i))) m

/-- Interpolation between the first and a high time moment. -/
theorem time_interpolate (g : Graph I E) (hw : 0 ≤ w) (hV : 0 ≤ V) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    powerTime g w V 1 (m+1) ≤ (c*powerTime g w V 1 1 + c⁻¹*powerTime g w V 1 (2*m+1))/2 := by
  have hi (k : ℕ) : Integrable (fun r => dose V 1 r^k) (ensemble g w 1) :=
    Marks.ensemble_integrable g hw 1 ((Marks.dose_cont V 1).pow k)
  have he : (c*powerTime g w V 1 1 + c⁻¹*powerTime g w V 1 (2*m+1))/2 =
      ∫ r, (c*dose V 1 r^1 + c⁻¹*dose V 1 r^(2*m+1))/2 ∂ensemble g w 1 := by
    rw [integral_div,integral_add ((hi 1).const_mul c) ((hi _).const_mul c⁻¹),integral_const_mul,integral_const_mul]
    rfl
  rw [he]
  refine integral_mono_ae (hi (m+1)) ((((hi 1).const_mul c).add ((hi (2*m+1)).const_mul c⁻¹)).div_const 2) ?_
  filter_upwards [Marks.ensemble_bound g w 1] with r hr
  have hd := Marks.dose_nonneg hV hr.2
  change dose V 1 r^(m+1) ≤ (c*dose V 1 r^1 + c⁻¹*dose V 1 r^(2*m+1))/2
  have hs : (c*dose V 1 r^1 + c⁻¹*dose V 1 r^(2*m+1))/2 - dose V 1 r^(m+1) =
      dose V 1 r*c⁻¹/2*(c-dose V 1 r^m)^2 := by
    field_simp
    ring
  have hq : 0 ≤ dose V 1 r*c⁻¹/2*(c-dose V 1 r^m)^2 := by positivity
  linarith only [hs,hq]

/-- Optimize the interpolation parameter. -/
theorem optimize {E C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h : ∀ c : ℝ, 0 < c → E ≤ C*(c*ρ+c⁻¹)) :
    E ≤ 2*C*Real.sqrt ρ := by
  rcases hρ.eq_or_lt with rfl | hp
  · rw [Real.sqrt_zero,mul_zero]
    by_contra! hE
    have h₁ := h ((C+1)/E) (by positivity)
    rw [mul_zero,zero_add,inv_div,mul_div_assoc',le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁,hE]
  · have hs := Real.sqrt_pos.mpr hp
    refine (h (Real.sqrt ρ)⁻¹ (by positivity)).trans_eq ?_
    have := Real.sq_sqrt hp.le
    rw [inv_inv]
    field_simp
    rw [this]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
