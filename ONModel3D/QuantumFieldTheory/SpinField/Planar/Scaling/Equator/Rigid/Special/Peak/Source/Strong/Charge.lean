module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Route
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the aperture on an integer logarithmic grid. The sum of both outer prices loses at most the fourth power of the inverse wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

open Cloud (wall fullCost diffCost)
open Equator.Quiet.Profile.Insertion

def reach (T : Rate ν) (J : ℕ) := 10^8 * exp 1 * exp J + T.margin

theorem select_radius (T : Rate ν) (J : ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    ∃ j : ℕ, J ≤ j ∧ ∃ d > (0:ℝ), T.margin*exp (-j) = d ∧
      10^8*d ≤ s ∧ s ≤ reach T J*d := by
  have hm : 0 < T.margin := lt_of_lt_of_le (by norm_num) T.margin_ge
  let v := 10^8*T.margin/s
  have hp := hs.1
  have hv : 1 ≤ v := (le_div_iff₀ hp).mpr (by linarith only [hs.2,T.margin_ge])
  let n := ⌈log v⌉₊
  have hi : v ≤ exp n := (exp_log (zero_lt_one.trans_le hv)).symm.le.trans
    (exp_le_exp.mpr (Nat.le_ceil _))
  have hj : exp n ≤ v * exp 1 := by
    rw [← exp_log (zero_lt_one.trans_le hv),← exp_add]
    exact exp_le_exp.mpr (Nat.ceil_lt_add_one (log_nonneg hv)).le
  refine ⟨n+J,Nat.le_add_left ..,_,mul_pos hm (exp_pos _),rfl,?_ ,?_⟩
  · rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm s]
    apply (div_le_iff₀ hp).mp
    exact hi.trans (exp_le_exp.mpr (Nat.cast_le.mpr (Nat.le_add_right ..)))
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),Nat.cast_add,exp_add]
  have ht : s * v = 10^8*T.margin := mul_div_cancel₀ _ hp.ne'
  unfold reach
  calc
    s * (exp n * exp J) ≤ s * (v * exp 1 * exp J) := by gcongr
    _ = (s*v)*exp 1*exp J := by ring
    _ ≤ _ := by rw [ht]; nlinarith only [sq_nonneg T.margin]

def toll (P : Pricing ν H) (T : Rate ν) (C K R σ D : ℝ) :=
  1 + (|Short.scalar P T C + Short.fee P T C K R σ| +
    |Short.fee P T C K R σ|)*2 + |H*P.magnetic| *D*T.margin

theorem toll_bound (P : Pricing ν H) (T : Rate ν) (C K R σ : ℝ)
    {D d : ℝ} (hD : 0 ≤ D) {j : ℕ} (hd : d ∈ Ioc (0:ℝ) 1)
    (he : T.margin * exp (-j) = d) :
    1 ≤ toll P T C K R σ D ∧
    fullCost P T C K R σ d (D*exp j) ≤ toll P T C K R σ D / d^4 ∧
    diffCost P T C K R σ d ≤ toll P T C K R σ D / d^4 := by
  have hm : 0 < T.margin := lt_of_lt_of_le (by norm_num) T.margin_ge
  have hp := hd.1
  have hw : Cloud.wall d ≤ 2*(d^4)⁻¹ := by
    rw [Cloud.wall,rpow_neg hp.le,rpow_ofNat]
    linarith only [(one_le_inv₀ (pow_pos hp 4)).mpr (pow_le_one₀ hp.le hd.2)]
  have ht : exp j * d^(-(3/4:ℝ)) ≤ T.margin*(d^4)⁻¹ := by
    have h₁ : exp j * d = T.margin := by
      rw [← he,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
    apply (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hp hd.2 (by norm_num : -(3:ℝ) ≤ -(3/4:ℝ)))
      (exp_pos j).le).trans
    rw [rpow_neg hp.le,rpow_ofNat,← h₁]
    exact le_of_eq (by field_simp)
  unfold toll
  refine ⟨by linarith only [show 0 ≤ (|Short.scalar P T C + Short.fee P T C K R σ| +
      |Short.fee P T C K R σ|)*2 + |H*P.magnetic| *D*T.margin by positivity],?_⟩
  rw [div_eq_mul_inv,fullCost,diffCost]
  have h₁ := mul_le_mul_of_nonneg_left hw (abs_nonneg (Short.scalar P T C + Short.fee P T C K R σ))
  have h₂ := mul_le_mul_of_nonneg_left hw (abs_nonneg (Short.fee P T C K R σ))
  have h₃ := mul_le_mul_of_nonneg_left ht (show 0 ≤ |H*P.magnetic| *D by positivity)
  have h₄ : 0 ≤ |Short.fee P T C K R σ| *(d^4)⁻¹ := by positivity
  have h₅ : 0 ≤ (1+|Short.scalar P T C + Short.fee P T C K R σ| *2+
    |H*P.magnetic| *D*T.margin)*(d^4)⁻¹ := by positivity
  constructor
  · linarith only [h₁,h₃,h₄,inv_nonneg.mpr (pow_nonneg hp.le 4)]
  · linarith only [h₂,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
