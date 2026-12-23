module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Survival

/-! The lattice shells cover the continuous cone potential once the two directions are close. Every shell carries at least the continuous rate at the points it contains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter
open Harmonic (Limit.Joint)
open Bridge Threshold
open Height.Wave (Space)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {m n : ℕ}
  {η α x B V : ℝ} {v : ℕ → ℕ} {e u : Space}

theorem dyadic_shell (m : ℕ) (h : ((2:ℝ)^m)⁻¹ ≤ x) (hx : x < 2) :
    ∃ t ≤ m, ((2:ℝ)^t)⁻¹ ≤ x ∧ x < 2*((2:ℝ)^t)⁻¹ := by
  induction m with
  | zero => exact ⟨0,le_rfl,h,by simpa using hx⟩
  | succ m ih =>
    rcases le_or_gt ((2:ℝ)^m)⁻¹ x with hm|hm
    · obtain ⟨t,ht,he⟩ := ih hm
      exact ⟨t,by omega,he⟩
    refine ⟨m+1,le_rfl,h,hm.trans_eq ?_⟩
    rw [pow_succ,mul_inv]
    ring

theorem covered (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (hB : 0 < B) (hu : ‖u - e‖ ≤ 1/(2*B)) (hn : m ≤ n)
    (hr : ∀ t ≤ m, B^4/(α * ball (lift (green ν v)) (((2:ℝ)^t)⁻¹)) ≤
      V * boxSum ν (2^n) / boxSum ν (2^(n-t))) :
    S.Covered ν n V (1/(4*B)) m u (rate (potential α (green ν v)) (((2:ℝ)^m)⁻¹) B e) := by
  intro b y hw
  let d := Height.point y.val - Height.point b.val
  let z := place n b.val y.val
  have hs := green_scale h hη hη'
  obtain ⟨h₁,h₂,h₃⟩ := shape_support (by positivity) hB (right_ne_zero_of_mul hw)
  obtain ⟨t,ht,hl,hg⟩ := dyadic_shell m h₁.le h₂
  have hp : (0:ℝ) < 2^n := by positivity
  have hd : d = (2:ℝ)^n • z := by
    change _ = (2:ℝ)^n • (((2:ℝ)^n)⁻¹ • d)
    rw [smul_inv_smul₀ hp.ne']
  have hv : (2:ℝ)^(n-t) = (2:ℝ)^n * ((2:ℝ)^t)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity),← pow_add,Nat.sub_add_cancel (ht.trans hn)]
  have hz : ‖d‖ = (2:ℝ)^n * ‖z‖ := by rw [hd,norm_smul,Real.norm_of_nonneg hp.le]
  refine ⟨t,ht,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩,?_⟩
  · change _ ≤ ‖d‖
    rw [hz,hv]
    exact mul_le_mul_of_nonneg_left hl hp.le
  · change ‖d‖ < _
    rw [hz,hv,mul_left_comm]
    exact mul_lt_mul_of_pos_left hg hp
  · change _ < ⟪u,d⟫_ℝ
    rw [hd,inner_smul_right,hv,mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ hp
    have hc := (abs_le.mp (abs_real_inner_le_norm (u-e) z)).1
    rw [inner_sub_left] at hc
    have hq := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
    have hf := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/(4*B))
    have hi : ‖z‖/B = 1/(2*B)*‖z‖ + 2*(1/(4*B)*‖z‖) := by field_simp; ring
    have hk : 0 < 1/(4*B)*‖z‖ := mul_pos (by positivity) (by linarith only [h₁,show (0:ℝ) < (2^m)⁻¹ by positivity])
    change ‖z‖/B < ⟪e,z⟫_ℝ at h₃
    linarith only [hc,hq,hf,hi,hk,h₃]
  refine le_trans ?_ (hr t ht)
  have hb : 0 < ((2:ℝ)^t)⁻¹ := by positivity
  rw [rate,ball_potential]
  refine (mul_le_of_le_one_right (div_nonneg (by positivity)
    (mul_nonneg hα.le (hs.pos (hb.trans_le hl)).le)) (shape_mem ..).2).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hα (hs.pos hb))
    (mul_le_mul_of_nonneg_left (hs.mono hb hl) hα.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
