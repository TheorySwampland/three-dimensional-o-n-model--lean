module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Maximum

/-! Absorb the off-axis normalization at one fixed point. This gives a purely finite coefficient bound uniform in the original polynomial degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

theorem Control.value (h : Control p q k) (hk : 0 < k) (hn : k ≤ n)
    (hr : 1 ≤ R) (hr' : 2*14^k ≤ R) (h0 : p.eval 0 = 1)
    (hp : ∀ w : ℂ, ‖w‖ ≤ R → read p w ≠ 0) :
    ‖read q I / read p I‖ ≤ 4 * size p.coeff q.coeff (n+1) := by
  obtain ⟨u,hu,-⟩ := remainder h0 q (n+1)
  have hR : 0 < R := one_pos.trans_le hr
  have hi : ‖I‖ ≤ R := by simpa using hr
  have he : read q I / read p I - read (cut p q (n+1)) I =
      I^(n+1) * (read u I / read p I) := by
    have hv := congrArg (aeval I) hu
    simp only [map_sub,map_mul,map_pow,aeval_X] at hv
    rw [div_sub' (hp _ hi),mul_comm (read p I),← mul_div_assoc]
    exact congrArg (· / read p I) hv
  have ha := norm_le_norm_sub_add (read q I/read p I) (read (cut p q (n+1)) I)
  rw [he,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul] at ha
  have hb := cut_le p q n le_rfl (le_of_eq Complex.norm_I)
  rw [one_pow,one_mul] at hb
  have hc := h.disk hk hn hr hu hp hi
  rw [norm_mul,norm_pow] at hc
  have hd := le_mul_of_one_le_left (norm_nonneg (read u I/read p I))
    (one_le_pow₀ (cap_one hR) (n := k))
  have hs : 0 ≤ size p.coeff q.coeff (n+1) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h₂ : (2:ℝ)^k ≤ R := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ 14) k).trans (by linarith [show 0 < (14:ℝ)^k by positivity])
  apply le_of_mul_le_mul_left _ hR
  linarith only [hc,mul_le_mul_of_nonneg_right hr' (norm_nonneg (read q I/read p I)),
    mul_le_mul_of_nonneg_right h₂ hs,mul_le_mul_of_nonneg_left
      (ha.trans (add_le_add hd hb)) hR.le]

theorem Control.high (h : Control p q k) (hk : 0 < k) (hn : k ≤ n)
    (hr : 1 ≤ R) (hr' : 2*14^k ≤ R) (h0 : p.eval 0 = 1)
    (hs : p.Splits) (hR : powerSum p.coeff 3 < R⁻¹^4) :
    R * |jet p.coeff q.coeff (n+1)| ≤ (4*14^k + 2^k) * size p.coeff q.coeff (n+1) := by
  have hr₀ := one_pos.trans_le hr
  have hp : ∀ w : ℂ, ‖w‖ ≤ R → read p w ≠ 0 := fun _ => zero_free hs h0 hr₀ hR
  obtain ⟨u,hu,hc⟩ := remainder h0 q (n+1)
  have hv := h.disk hk hn hr hu hp (z := 0) (by simp [hr₀.le])
  have he : cap R 0 = 1 := by
    simp [cap,Complex.ofReal_ne_zero.mpr hr₀.ne']
  rw [he,one_pow,one_mul,read_zero u,read_zero p,hc,coeff_zero_eq_eval_zero,h0,
    Complex.ofReal_one,div_one,Complex.norm_real,Real.norm_eq_abs] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left (h.value hk hn hr hr' h0 hp)
    (by positivity : (0:ℝ) ≤ 14^k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
