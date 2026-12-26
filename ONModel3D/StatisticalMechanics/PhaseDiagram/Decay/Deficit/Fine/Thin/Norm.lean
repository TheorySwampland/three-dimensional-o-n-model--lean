module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Row

/-! The one-slot moment of the square sum and the cost of replacing the layer width by the record radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

variable {C ε : ℝ}

theorem base_power (hw : 1 ≤ w) (hr : w ≤ R) (ht : 2 ≤ ε*(t:ℝ))
    (hd : (d:ℝ) ≤ w * ((R:ℝ)/w)^(-ε)) :
    ((R:ℝ)/w)^2 * ((d:ℝ)/w)^(t+1) ≤ (d:ℝ)/w := by
  have hw' : (0:ℝ) < w := by positivity
  have h₁ : 1 ≤ (R:ℝ)/w := (one_le_div hw').mpr (Nat.cast_le.mpr hr)
  have h₂ : (d:ℝ)/w ≤ ((R:ℝ)/w)^(-ε) := (div_le_iff₀' hw').mpr hd
  have h₃ := Real.rpow_le_rpow_of_exponent_le h₁ ht
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h₃
  have h₄ : ((d:ℝ)/w)^t ≤ (((R:ℝ)/w)^(ε*(t:ℝ)))⁻¹ := by
    refine (pow_le_pow_left₀ (by positivity) h₂ t).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity), neg_mul,Real.rpow_neg (by positivity)]
  rw [pow_succ ((d:ℝ)/w) t,← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  exact (mul_le_mul h₃ h₄ (by positivity) (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))

theorem norm (h : Threshold.BoundaryState β ν) (hq : 2 ≤ q)
    (hb : 0 < B) (h₁ : Basic i j ν R w q B) (h₂ : Basic i j ν R w (2*q) B)
    (hw : 1 ≤ w) (hl : w ≤ R) (p : ℤ) (ht : 1 ≤ t) (hk : t+1 ≤ k)
    (hh : High o d k b H) (hd : 8*d ≤ w) :
    squareNorm ν q (fun _ : Fin 1 => front₀ p w (2*w) R) (table i j ν R p o d H) ≤
      12 * √((R:ℝ)^3) * ((1+b) * (costAt q t * B) * ((d:ℝ)/w)^t) := by
  let S := Fintype.piFinset fun _ : Fin 1 => front₀ p w (2*w) R
  let A := (1+b) * (costAt q t * B) * ((d:ℝ)/w)^t
  have hA : 0 ≤ A := by
    have := hh.toLocal.nonneg
    have := costAt_pos q t
    unfold A
    positivity
  refine (Terminal.square_moment_le (s := S) hq (fun _ _ => mem hq)).trans ?_
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) hA,?_⟩
  refine le_trans (sum_le_card_nsmul _ _ (A^2) fun y hy => ?_) ?_
  · have hx := (mem_front₀.mp (Fintype.mem_piFinset.mp hy 0)).1
    exact pow_le_pow_left₀ (root_nonneg _ _ _) (given_row h hq hb h₁ h₂ hx ht hk hh hd) 2
  rw [nsmul_eq_mul,mul_pow (12 * √((R:ℝ)^3)) _ 2,mul_pow 12 _ 2,Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_right ((front_card p hl (hw.trans hl)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (sq_nonneg _)

theorem save (h : Threshold.BoundaryState β ν) (hq : 2 ≤ q)
    (hc : 0 < C) (h₁ : Basic i j ν R w q (C*scale R w))
    (h₂ : Basic i j ν R w (2*q) (C*scale R w))
    (hw : 1 ≤ w) (hl : w ≤ R) (p : ℤ) (ht : 2 ≤ ε*(t:ℝ)) (hk : t+1+1 ≤ k)
    (hh : High o d k b H) (hd : 8*d ≤ w) (hv : (d:ℝ) ≤ w * ((R:ℝ)/w)^(-ε)) :
    squareNorm ν q (fun _ : Fin 1 => front₀ p w (2*w) R) (table i j ν R p o d H) ≤
      12*(1+b)*costAt q (t+1)*C * ((d:ℝ)/w) := by
  have hR : 1 ≤ R := hw.trans hl
  have hr : 0 < √((R:ℝ)^3) := by positivity
  refine (norm h hq (mul_pos hc (scale_pos hw hR)) h₁ h₂ hw hl p (by omega : 1 ≤ t+1)
    hk hh hd).trans ?_
  have := hh.toLocal.nonneg
  have := costAt_pos q (t+1)
  unfold scale
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (base_power hw hl ht hv)
    (by positivity : 0 ≤ 12*(1+b)*costAt q (t+1)*C))
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
