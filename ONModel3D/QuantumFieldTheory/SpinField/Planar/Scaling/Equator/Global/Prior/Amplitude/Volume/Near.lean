module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Densities vary by a bounded factor on small cells

Two nonnegative quantities are near when each is at most a fixed factor
times the other. Moving every spin by a small distance changes the
Boltzmann weight and all its marginal densities by such a factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)

variable {ε δ a b c d : ℝ}

def Near (ε a b : ℝ) : Prop := a ≤ Real.exp ε * b ∧ b ≤ Real.exp ε * a

namespace Near

theorem symm (h : Near ε a b) : Near ε b a := ⟨h.2,h.1⟩

theorem trans (h : Near ε a b) (k : Near δ b c) : Near (ε+δ) a c := by
  constructor
  · refine h.1.trans ((mul_le_mul_of_nonneg_left k.1 (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_add,mul_assoc]
  refine k.2.trans ((mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le).trans_eq ?_)
  rw [Real.exp_add,← mul_assoc,mul_comm (Real.exp δ)]

theorem mono (h : Near ε a b) (hl : ε ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Near δ a b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) hb),
    h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hl) ha)⟩

theorem refl (a : ℝ) : Near 0 a a := by simp [Near]

theorem mul (h : Near ε a b) (k : Near δ c d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : Near (ε+δ) (a*c) (b*d) := by
  constructor
  · refine (mul_le_mul h.1 k.1 hc (by positivity)).trans_eq ?_
    rw [Real.exp_add]
    ring
  refine (mul_le_mul h.2 k.2 hd (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  ring

theorem inv (h : Near ε a b) (ha : 0 ≤ a) (hb : 0 ≤ b) : Near ε a⁻¹ b⁻¹ := by
  rcases ha.eq_or_lt with he|hl
  · have hz : b = 0 := le_antisymm (by simpa [← he] using h.2) hb
    rw [← he,hz]
    exact ⟨by simp,by simp⟩
  have hp : 0 < b := pos_of_mul_pos_right (hl.trans_le h.1) (Real.exp_pos _).le
  constructor
  · rw [← div_eq_mul_inv,inv_le_comm₀ hl (div_pos (Real.exp_pos _) hp),inv_div,
      div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact h.2
  rw [← div_eq_mul_inv,inv_le_comm₀ hp (div_pos (Real.exp_pos _) hl),inv_div,
    div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact h.1

theorem div (h : Near ε a b) (k : Near δ c d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : Near (ε+δ) (a/c) (b/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv hc hd) ha hb (inv_nonneg.mpr hc) (inv_nonneg.mpr hd)

theorem sqrt (h : Near ε a b) (hε : 0 ≤ ε) : Near ε (√a) (√b) := by
  have he : √(Real.exp ε) ≤ Real.exp ε := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le]
    exact le_self_pow₀ (Real.one_le_exp hε) two_ne_zero
  constructor
  · refine (Real.sqrt_le_sqrt h.1).trans ?_
    rw [Real.sqrt_mul (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)
  refine (Real.sqrt_le_sqrt h.2).trans ?_
  rw [Real.sqrt_mul (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)

theorem integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {E : Set X} (he : MeasurableSet E) (hf : IntegrableOn f E μ)
    (h : ∀ x ∈ E, Near ε (f x) c) : Near ε (∫ x in E, f x ∂μ) (μ.real E * c) := by
  have hc (r : ℝ) : (∫ _ in E, r ∂μ) = μ.real E * r := by
    rw [setIntegral_const,smul_eq_mul]
  have hi (r : ℝ) : IntegrableOn (fun _ => r) E μ := integrable_const r
  constructor
  · refine (setIntegral_mono_on hf (hi (Real.exp ε * c)) he fun x hx => (h x hx).1).trans_eq ?_
    rw [hc]
    ring
  rw [← hc,← integral_const_mul]
  exact setIntegral_mono_on (hi c) (hf.const_mul _) he fun x hx => (h x hx).2

end Near

/-- The spins on `S` differ by at most `δ`. -/
def Close (δ : ℝ) (S : Finset Site) (σ τ : Config) : Prop :=
  ∀ x ∈ S, ‖(σ x).val - (τ x).val‖ ≤ δ

/-- Logarithmic sensitivity of the free cube to its spins. -/
def rate (n : ℕ) : ℝ := |betaChi| * (2 * (inner n).card)

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n := by unfold rate; positivity

theorem spin_norm (u : Spin 2) : ‖u.val‖ = 1 := norm_eq_of_mem_sphere _

theorem bond_close {σ τ : Config} (h : ∀ x, ‖(σ x).val - (τ x).val‖ ≤ δ) (e : Site × Fin 3) :
    |bond σ e - bond τ e| ≤ 2*δ := by
  have h₁ := (abs_real_inner_le_norm ((σ e.1).val - (τ e.1).val) (σ (target e)).val).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (spin_norm _).le).trans (h e.1))
  have h₂ := (abs_real_inner_le_norm (τ e.1).val ((σ (target e)).val - (τ (target e)).val)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (spin_norm _).le).trans (h (target e)))
  rw [inner_sub_left] at h₁
  rw [inner_sub_right] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem weight_close {n : ℕ} {σ τ : Config} (h : ∀ x, ‖(σ x).val - (τ x).val‖ ≤ δ) :
    (cube n).f σ ≤ Real.exp (rate n * δ) * (cube n).f τ := by
  change weight betaChi (box n) 0 _ / total n ≤ _ * (weight betaChi (box n) 0 _ / total n)
  rw [weight_inner,weight_inner,← mul_div_assoc,← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (total_pos n).le
  rw [← sub_le_iff_le_add,← mul_sub,← Finset.sum_sub_distrib]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,rate,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum fun e _ => bond_close h e).trans_eq ?_)) (abs_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

theorem dens_close {n : ℕ} {S : Finset Site} {σ τ : Config} (hδ : 0 ≤ δ) (h : Close δ S σ τ) :
    Near (rate n * δ) ((cube n).dens S σ) ((cube n).dens S τ) := by
  have hh (σ τ : Config) (h : Close δ S σ τ) :
      (cube n).dens S σ ≤ Real.exp (rate n * δ) * (cube n).dens S τ := by
    have hc (σ : Config) : Continuous fun ρ => (cube n).f (blend S σ ρ) :=
      (cube n).continuous.comp ((continuous_blend S).comp (Continuous.prodMk_right σ))
    refine (integral_mono (integrable (hc σ) haar) ((integrable (hc τ) haar).const_mul _)
      fun ρ => weight_close fun x => ?_).trans_eq (integral_const_mul _ _)
    by_cases hx : x ∈ S
    · rw [blend_of_mem hx,blend_of_mem hx]
      exact h x hx
    rw [blend_of_notMem hx,blend_of_notMem hx,sub_self,norm_zero]
    exact hδ
  exact ⟨hh σ τ h,hh τ σ fun x hx => (norm_sub_rev _ _).trans_le (h x hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
