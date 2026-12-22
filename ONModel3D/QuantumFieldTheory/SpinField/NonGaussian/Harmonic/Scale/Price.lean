module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Spacing

/-! Normalize the two label types at exactly the same outer radius. A double costs the square of the ordinary comparison scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale

open Filter MeasureTheory Threshold
open Qualification (amplitude amplitude_pos)
open Long.Profile (gain Selected Bounds)
variable {ι : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {x : ι → Site} {R r i j v : ℕ} {t δ ε C ρ γ η : ℝ}

theorem dyadic {H t ε : ℝ} (hH : 1 ≤ H) (ht : 0 < t) (ht' : t ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ j : ℕ, H ≤ ε*t*(2:ℝ)^j ∧ (2:ℝ)^(j+2) ≤ (8/ε)*(H/t) := by
  have hf : 1 ≤ H / (ε*t) := (one_le_div (by positivity)).mpr
    (((mul_le_of_le_one_left ht.le he').trans ht').trans hH)
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near hf (by norm_num : (1:ℝ)<2)
  refine ⟨n+1,((div_lt_iff₀' (by positivity)).mp hu).le,?_⟩
  rw [show n+1+2 = n+3 by omega,pow_add]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (2:ℝ)^3)).trans_eq (by ring)

theorem radius {H : ℝ} (hj : j ≤ v) (h : H ≤ ε*t*(2:ℝ)^j) :
    (↑(2^(v-j):ℕ):ℝ)*H ≤ ε*(t*(2:ℝ)^v) := by
  push_cast
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^(v-j))).trans_eq ?_
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hj,mul_assoc]

variable [Fintype ι]

theorem compare {a b s u H : ℝ} (q : ι → Label)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ≤ Real.sqrt H*s) (hu : b ≤ H*u) :
    scale q a b ≤ scale q (Real.sqrt H) H * scale q s u := by
  rw [scale,scale,scale,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · cases q i <;> first | exact ha | exact hb
  cases q i <;> first | exact hs | exact hu

theorem normalized (hν : IsFreeBoundaryState betaChi ν)
    (h : RowBound ν ε C) (hC : 0 < C) (hr : 0 < r) (hx : Sparse x r ε)
    {H : ℝ} (hg : 4*axial ν r ≤ H*axial ν R)
    (hb : 4*(C*amplitude ν (r/4)) ≤ H*amplitude ν R) (q : ι → Label) :
    kernel ν R q x ≤ scale q (Real.sqrt H) H := by
  have hu := axial_pos hν r
  have hh := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ 4*axial ν r).trans hg)
    (axial_pos hν _)
  rw [kernel,div_le_iff₀ (norm_pos hν ..)]
  refine (h hr hx q).trans (compare q (by positivity)
    (mul_nonneg (by norm_num) (mul_pos hC (amplitude_pos hν _)).le) ?_ hb)
  rw [← Real.sqrt_mul hh,show (2:ℝ) = Real.sqrt 4 by norm_num,← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale
end
