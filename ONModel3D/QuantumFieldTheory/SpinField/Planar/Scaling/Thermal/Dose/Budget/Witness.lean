module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Packet

/-! Normalize a failure of the distant-bond elimination at the outer
thermal unit. The resulting wall prediction has a fixed positive lower
bound at the outer radius, and a common two-scale bound at every inner
radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget

open Critical Filter MeasureTheory NonGaussian Stress.Fixed
open Scalar (Bound Test meter size)
open Mirror (grow scale null_scale)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {r n j k K : ℕ} {α C U L ε B δ : ℝ}

structure Witness (ν : ProbabilityMeasure (SpinConfiguration 2)) (δ : ℝ)
    (K r n : ℕ) (X : Observable) : Prop where
  start : 2 ≤ r
  large : K*r ≤ n
  test : Test ν r X
  null : meter ν n X = 0
  upper : ∀ j, r ≤ j → j ≤ n → ∀ l : ℕ, n ≤ 2^l*j →
    prediction X j ≤ weight l * (Unit.p ν j / Unit.p ν n)
  lower : δ ≤ prediction X n

private theorem rescale (hν : IsFreeBoundaryState betaChi ν)
    (h : Test ν r F) (hn : K*r ≤ n) (hr : 2 ≤ r) (h0 : meter ν n F = 0)
    (hB : 0 < B) (he : Envelope ν r n F B) (hd : δ * B ≤ size ν n F) :
    Witness ν δ K r n ((B * Unit.p ν n)⁻¹ • F) := by
  have hp := Unit.p_pos hν n
  have hb := mul_pos hB hp
  refine ⟨hr,hn,scale h _,null_scale h0 _,?_,?_⟩
  · intro j hj hj' l hl
    have h' := he j hj hj' l hl
    rw [size,div_le_iff₀ (Unit.p_pos hν j)] at h'
    rw [prediction_smul,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb]
    exact h'.trans_eq (by field_simp)
  · rw [prediction_smul,abs_of_pos (inv_pos.mpr hb),inv_mul_eq_div,le_div_iff₀ hb,
      ← mul_assoc]
    exact (le_div_iff₀ hp).mp hd

theorem failure (hν : IsFreeBoundaryState betaChi ν) (h : Bound ν k C U L)
    (hf : ¬Eliminates ν) :
    ∃ δ > (0 : ℝ), ∀ K : ℕ, ∃ r n X, Witness ν δ (K+1) r n X := by
  unfold Eliminates at hf
  push Not at hf
  obtain ⟨ε,hε,hf⟩ := hf
  let D := C * ((2:ℕ):ℝ)^3
  have hD : 0 < D := mul_pos h.basic (by positivity)
  refine ⟨ε/D,by positivity,fun K => ?_⟩
  obtain ⟨r,hr,n,hn,F,hT,h0,B,hB,he,j,hj,hj',hb⟩ :=
    hf (max (K+1) k) (by omega)
  have hkr : k ≤ n := (le_max_right ..).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < r by omega)).trans hn)
  have hn' : (K+1)*r ≤ n := (Nat.mul_le_mul_right _ (le_max_left ..)).trans hn
  have hrn := (Nat.le_mul_of_pos_left r (Nat.succ_pos K)).trans hn'
  have h₁ : ε*B < D * size ν n F := hb.trans_le
    (h.start 2 _ hkr _ hj hj' _ (grow hT hrn))
  have hp : 0 < B := by
    have hs := he n hrn le_rfl 0 (by simp)
    norm_num [weight] at hs
    by_contra! hz
    exact h₁.not_ge ((mul_nonpos_of_nonneg_of_nonpos hD.le (hs.trans hz)).trans
      (mul_nonneg hε.le hB))
  refine ⟨r,n,_,rescale hν hT hn' hr h0 hp he ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' hD]
  exact h₁.le

/-- A single family of counterexamples can be used at every
positive growth slack. Only the overall normalization changes. -/
theorem weight_cover (ha : 0 < α)
    (hw : ∀ l : ℕ, weight l ≤ C * ((2:ℝ)^α)^l)
    (hj : 0 < j) (hn : j ≤ n) :
    ∃ l : ℕ, n ≤ 2^l*j ∧ Scalar.weight α j n * weight l ≤ C * (2:ℝ)^α := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (hj.trans_le hn)
  obtain ⟨l,hl,hl'⟩ := exists_nat_pow_near
    ((one_le_div hj').mpr (Nat.cast_le.mpr hn)) one_lt_two
  refine ⟨l+1,by exact_mod_cast ((div_lt_iff₀ hj').mp hl').le,?_⟩
  have hC : 0 ≤ C := (zero_le_one.trans (weight_one 0)).trans
    (by simpa only [pow_zero,mul_one] using hw 0)
  refine (mul_le_mul_of_nonneg_left (hw _) (Scalar.weight_nonneg ..)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Scalar.weight,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    mul_comm α,Real.rpow_natCast_mul (by norm_num),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ ha.le
  rw [div_mul_eq_mul_div,div_le_iff₀ hn',pow_succ]
  linarith only [(le_div_iff₀ hj').mp hl]

theorem Witness.power (h : Witness ν δ K r n F) (ha : 0 < α) (hC : 0 < C)
    (hw : ∀ l : ℕ, weight l ≤ C * ((2:ℝ)^α)^l) :
    let D := C * (2:ℝ)^α
    Mirror.Witness ν α (δ/D) K r n (D⁻¹ • F) := by
  intro D
  have hD : 0 < D := by unfold D; positivity
  refine ⟨h.start,h.large,scale h.test _,null_scale h.null _,?_,?_⟩
  · intro j hj hj'
    obtain ⟨l,hl,hb⟩ := weight_cover ha hw (by have := h.start; omega) hj'
    rw [prediction_smul,abs_of_pos (inv_pos.mpr hD),mul_left_comm,inv_mul_le_iff₀ hD]
    refine (mul_le_mul_of_nonneg_left (h.upper j hj hj' _ hl)
      (Scalar.weight_nonneg ..)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (div_nonneg (Unit.p_nonneg ..) (Unit.p_nonneg ..))
  · rw [prediction_smul,abs_of_pos (inv_pos.mpr hD),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h.lower hD.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
end
