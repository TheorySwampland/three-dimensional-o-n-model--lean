module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Closure.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.Family

/-! Variational comparison of a conditional tilt and a positive test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange mean_add mean_sub mean_const_mul mean_neg mean_const mean_mono continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Closure (q p slack power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {H ρ F G : (V → Spin N) → ℝ} {u v : E → V} {J s : E → ℝ}
  {c D ε Λ : ℝ}

def expect (H ρ F : (V → Spin N) → ℝ) :=
  mean H (fun σ => ρ σ * F σ) / mean H ρ

theorem pos (hH : Continuous H) (hF : Continuous F) (h₀ : ∀ σ, 0 < F σ) : 0 < mean H F := by
  refine div_pos ?_ (LeeYang.partition_pos hH)
  have h := integral_exp_pos (μ := prior V N) (f := fun σ => Real.log (F σ) + H σ)
    ((((hF.log fun σ => (h₀ σ).ne').add hH).rexp).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  simpa only [Real.exp_add,Real.exp_log (h₀ _)] using h

theorem entropy (hH : Continuous H) (hr : Continuous ρ) (hp : ∀ σ, 0 < ρ σ) :
    mean H ρ * Real.log (mean H ρ) ≤ mean H (fun σ => ρ σ * Real.log (ρ σ)) := by
  have h := variation hH hr (continuous_const (y := (1:ℝ))) hp (fun _ => one_pos)
    (pos hH hr hp) ((mean_const hH 1).symm ▸ one_pos)
  simp only [mean_const hH,Real.log_one,mul_zero,zero_sub,mul_neg,mean_neg] at h
  linarith

theorem compare (hH : Continuous H) (hr : Continuous ρ) (hp : ∀ σ, 0 < ρ σ)
    (hF : Continuous F) (hG : Continuous G) (hg : ∀ σ, 0 < G σ) (hc : 1 ≤ c)
    (h : ∀ σ, c * Real.log (ρ σ) + F σ ≤ Real.log (G σ)) :
    c * Real.log (mean H ρ) + expect H ρ F ≤ Real.log (mean H G) := by
  have hZ := pos hH hr hp
  have he := mul_le_mul_of_nonneg_left (entropy hH hr hp) (sub_nonneg.mpr hc)
  have hV := variation hH hr hG hp hg hZ (pos hH hG hg)
  have hl := hr.log (fun σ => (hp σ).ne')
  have hv := hG.log (fun σ => (hg σ).ne')
  have ht : mean H (fun σ => (c-1) * (ρ σ * Real.log (ρ σ)) + ρ σ * F σ) ≤
      mean H (fun σ => ρ σ * (Real.log (G σ) - Real.log (ρ σ))) :=
    mean_mono hH ((continuous_const (y := c-1) |>.mul (hr.mul hl)).add (hr.mul hF))
    (hr.mul (hv.sub hl)) fun σ => by
      linarith only [mul_le_mul_of_nonneg_left (h σ) (hp σ).le]
  rw [mean_add (F := fun σ => (c-1) * (ρ σ * Real.log (ρ σ))) (G := fun σ => ρ σ * F σ)
    H (continuous_const.mul (hr.mul hl)) (hr.mul hF) hH,mean_const_mul] at ht
  rw [expect,← le_sub_iff_add_le',div_le_iff₀ hZ]
  linarith only [ht,hV,he]

theorem expect_add (hH : Continuous H) (hr : Continuous ρ) (hF : Continuous F) (hG : Continuous G) :
    expect H ρ (fun σ => F σ + G σ) = expect H ρ F + expect H ρ G := by
  simp only [expect,mul_add]
  rw [mean_add (F := fun σ => ρ σ * F σ) (G := fun σ => ρ σ * G σ) H
    (hr.mul hF) (hr.mul hG) hH,add_div]

theorem expect_const (hH : Continuous H) (hr : Continuous ρ) (hp : ∀ σ, 0 < ρ σ) (b : ℝ) :
    expect H ρ (fun _ => b) = b := by
  simp only [expect,mul_comm _ b,mean_const_mul]
  exact mul_div_cancel_right₀ b (pos hH hr hp).ne'

theorem expect_sum {L : Type} {Y : L → (V → Spin N) → ℝ}
    (hH : Continuous H) (hr : Continuous ρ) (hY : ∀ l, Continuous (Y l)) (S : Finset L) :
    expect H ρ (fun σ => ∑ l ∈ S, Y l σ) = ∑ l ∈ S, expect H ρ (Y l) := by
  simp only [expect,mul_sum,← sum_div]
  rw [mean_sum (F := fun l σ => ρ σ * Y l σ) hH S (fun l => hr.mul (hY l))]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
