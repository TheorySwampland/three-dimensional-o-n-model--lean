module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Selected

/-! Pass to the limit in the alternating series of independent chains. When every term factorizes in the limit and a geometric majorant is uniform, the series tends to one positive exponential factor times the value of its operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open Filter Signed
open scoped ENNReal Topology
variable {ι : Type} {l : Filter ι}

/-- The coefficient of α single and m double insertions. -/
def beat (h p : ℝ) (s : ℕ × ℕ) : ℝ :=
  (-1)^(s.1+s.2) * h^s.1 * p^(s.1+2*s.2) / (s.1.factorial * s.2.factorial)

/-- The alternating series of a table of values. -/
def tide (h p : ℝ) (f : ℕ × ℕ → ℝ) : ℝ := ∑' s, beat h p s * f s

theorem tide_mul (h p c : ℝ) (f : ℕ × ℕ → ℝ) : tide h p (fun s => c * f s) = c * tide h p f := by
  rw [tide,tide,← tsum_mul_left]
  exact tsum_congr fun s => mul_left_comm ..

/-- The common factor of all limits. -/
def calm (h p v μ : ℝ) : ℝ := Real.exp (-(h*p*v)) * Real.exp (-(p^2*μ))

theorem calm_pos (h p v μ : ℝ) : 0 < calm h p v μ := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem beat_summable (h p : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable fun s : ℕ × ℕ => |beat h p s| * (A^s.1 * B^s.2) := by
  have h₁ := Real.summable_pow_div_factorial (|h| * |p| * A)
  have h₂ := Real.summable_pow_div_factorial (|p|^2 * B)
  refine (h₁.mul_of_nonneg h₂ (fun _ => by positivity) fun _ => by positivity).congr fun s => ?_
  have h₀ : |beat h p s| = |h|^s.1 * |p|^(s.1+2*s.2) / (s.1.factorial * s.2.factorial) := by
    rw [beat,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_pow,
      abs_of_pos (by positivity : (0:ℝ) < s.1.factorial * s.2.factorial)]
  rw [h₀,mul_pow,mul_pow,mul_pow,pow_add,pow_mul]
  field_simp

theorem tide_calm (h p v μ : ℝ) : tide h p (fun s => v^s.1 * μ^s.2) = calm h p v μ := by
  have h₁ := NormedSpace.expSeries_div_hasSum_exp (-(h*p*v))
  have h₂ := NormedSpace.expSeries_div_hasSum_exp (-(p^2*μ))
  have hs (z : ℝ) : Summable fun n : ℕ => ‖z^n/n.factorial‖ := by
    simpa only [norm_div,norm_pow,Real.norm_natCast] using Real.summable_pow_div_factorial ‖z‖
  have hh := h₁.mul h₂ (summable_mul_of_summable_norm (hs _) (hs _))
  rw [← Real.exp_eq_exp_ℝ] at hh
  rw [calm,← hh.tsum_eq,tide]
  refine tsum_congr fun s => ?_
  rw [beat,neg_pow (h*p*v),neg_pow (p^2*μ),mul_pow,mul_pow,mul_pow,pow_add,pow_add,← pow_mul]
  ring

/-- Dominated passage to the limit in the alternating series. -/
theorem tide_tendsto (h p : ℝ) {f : ι → ℕ × ℕ → ℝ} {κ v μ A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ᶠ i in l, ∀ s, |f i s| ≤ D * (A^s.1 * B^s.2))
    (ht : ∀ s : ℕ × ℕ, Tendsto (fun i => f i s) l (𝓝 (κ * (v^s.1 * μ^s.2)))) :
    Tendsto (fun i => tide h p (f i)) l (𝓝 (κ * calm h p v μ)) := by
  rw [← tide_calm,← tide_mul]
  refine tendsto_tsum_of_dominated_convergence ((beat_summable h p hA hB).mul_left D)
    (fun s => (ht s).const_mul _) (hf.mono fun i hi s => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hi s) (abs_nonneg _)).trans_eq (mul_left_comm ..)

/-- Remove the contact term by scaling, then choose the source which balances the arm. -/
theorem semidefinite {A J M N S Y : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ h p : ℝ, A*(h^2*J+4*h*p*N+4*p^2*S-2*Y) ≤ (h*A+2*p*M)*(2*h*J+4*p*N)) :
    A^2*S - 2*A*M*N + J*M^2 ≤ 0 := by
  have hs (x p : ℝ) : 0 ≤ x^2*(A*J)+4*x*p*(M*J)+4*p^2*(2*M*N-A*S) := by
    by_contra! hn
    let c := x^2*(A*J)+4*x*p*(M*J)+4*p^2*(2*M*N-A*S)
    have hc : c < 0 := hn
    have ht (t : ℝ) : 0 ≤ t^2*c + 2*(A*Y) := by
      have := h (t*x) (t*p)
      simp only [c]
      linarith only [this]
    have hq := ht (1 + |A*Y|/(-c))
    have h₁ : (0:ℝ) ≤ |A*Y|/(-c) := by have := neg_pos.mpr hc; positivity
    have h₂ : |A*Y|/(-c) * c = -|A*Y| := by rw [div_neg,neg_mul,div_mul_cancel₀ _ hc.ne]
    have h₃ := le_abs_self (A*Y)
    nlinarith only [hq,h₁,h₂,h₃,hc,mul_nonneg h₁ (abs_nonneg (A*Y))]
  rcases hA.eq_or_lt with hz | hp
  · subst hz
    have hx : M*J ≤ 0 := by
      by_contra! hn
      have h₁ := hs (-(1+2*|M*N|)/(M*J)) 1
      have h₂ : (-(1+2*|M*N|)/(M*J)) * (M*J) = -(1+2*|M*N|) := div_mul_cancel₀ _ hn.ne'
      have h₃ := le_abs_self (M*N)
      rw [zero_mul,mul_zero,zero_add,mul_one,mul_assoc,h₂] at h₁
      linarith only [h₁,h₃]
    nlinarith only [mul_le_mul_of_nonneg_left hx hM]
  · have := hs (-(2*M)) A
    have hq : A*(A^2*S - 2*A*M*N + J*M^2) ≤ 0 := by nlinarith only [this]
    exact nonpos_of_mul_nonpos_right hq hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
