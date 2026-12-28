module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Normalize a failure of the distant-bond elimination at the outer
thermal unit. The resulting wall prediction has a fixed positive lower
bound at the outer radius, and a common two-scale bound at every inner
radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical Scalar Filter MeasureTheory NonGaussian Stress.Fixed

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {r n j k K : ℕ} {α C U L ε B δ : ℝ}

structure Witness (ν : ProbabilityMeasure (SpinConfiguration 2)) (α δ : ℝ)
    (K r n : ℕ) (X : Observable) : Prop where
  start : 2 ≤ r
  large : K*r ≤ n
  test : Test ν r X
  null : meter ν n X = 0
  upper : ∀ j, r ≤ j → j ≤ n →
    Scalar.weight α j n * prediction X j ≤ Unit.p ν j / Unit.p ν n
  lower : δ ≤ prediction X n

theorem grow (h : Test ν r F) (hr : r ≤ n) : Test ν n F :=
  ⟨h.scalar,h.support.mono (Finset.coe_subset.mpr
    (Cut.box_subset (Nat.div_le_div_right hr))),h.center⟩

theorem scale (h : Test ν r F) (b : ℝ) : Test ν r (b • F) := by
  refine ⟨?_,fun _ _ he => congrArg (b * ·) (h.support he),?_⟩
  · simpa using h.scalar.combination h.scalar b 0
  · simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,h.center,mul_zero]

theorem null_scale (h : meter ν n F = 0) (b : ℝ) : meter ν n (b • F) = 0 := by
  simp only [meter,Pi.smul_apply,smul_eq_mul,mul_assoc b,integral_const_mul,mul_div_assoc]
  exact mul_eq_zero_of_right b h

private theorem rescale (hν : IsFreeBoundaryState betaChi ν)
    (h : Test ν r F) (hn : K*r ≤ n) (hr : 2 ≤ r) (h0 : meter ν n F = 0)
    (hB : 0 < B) (he : Envelope ν α r n F B) (hd : δ * B ≤ size ν n F) :
    Witness ν α δ K r n ((B * Unit.p ν n)⁻¹ • F) := by
  have hp := Unit.p_pos hν n
  have hb := mul_pos hB hp
  refine ⟨hr,hn,scale h _,null_scale h0 _,?_,?_⟩
  · intro j hj hj'
    have h' := he j hj hj'
    rw [size,← mul_div_assoc,div_le_iff₀ (Unit.p_pos hν j)] at h'
    rw [prediction_smul,abs_of_pos (inv_pos.mpr hb),mul_left_comm,inv_mul_le_iff₀ hb]
    exact h'.trans_eq (by field_simp)
  · rw [prediction_smul,abs_of_pos (inv_pos.mpr hb),inv_mul_eq_div,le_div_iff₀ hb,
      ← mul_assoc]
    exact (le_div_iff₀ hp).mp hd

theorem failure (hν : IsFreeBoundaryState betaChi ν) (h : Bound ν k C U L)
    (hf : ¬Eliminates ν α) :
    ∃ δ > (0 : ℝ), ∀ K : ℕ, ∃ r n X, Witness ν α δ (K+1) r n X := by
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
    have hs := he n hrn le_rfl
    have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Scalar.weight, div_self hnp.ne', Real.one_rpow,one_mul] at hs
    by_contra! hz
    exact h₁.not_ge ((mul_nonpos_of_nonneg_of_nonpos hD.le (hs.trans hz)).trans
      (mul_nonneg hε.le hB))
  refine ⟨r,n,_,rescale hν hT hn' hr h0 hp he ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' hD]
  exact h₁.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
