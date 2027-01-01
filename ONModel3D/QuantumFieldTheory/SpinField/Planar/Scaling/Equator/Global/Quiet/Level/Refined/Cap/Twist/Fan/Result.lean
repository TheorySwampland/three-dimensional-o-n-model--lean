module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Classification
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the physical width and the relative thickness into the two
geometric weights of the tree, including the endpoint of twist one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Filter

variable {k n j N : ℕ} {s c d l e p K : ℝ} {a : ℝ → ℂ}

def factor (d l : ℝ) : ℝ := (1/2:ℝ)^(d-l-1)

theorem factor_le (hl : 1 ≤ d-l) : factor d l ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold factor; positivity,rpow_le_one (by norm_num) (by norm_num) (sub_nonneg.mpr hl)⟩

theorem factor_lt (hl : 1 < d-l) : factor d l < 1 :=
  rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hl)

theorem paid (hk : 0 < k) (d l : ℝ) (n : ℕ) :
    width k n ^ (d-l) = width k 0 ^ (d-l) * (factor d l / 2)^n := by
  have he : factor d l / 2 = (1/2:ℝ)^(d-l) := by
    rw [div_eq_mul_one_div,factor,← rpow_add_one (by norm_num : (0:ℝ) < 1/2).ne',
      sub_add_cancel]
  rw [he,level k n,mul_rpow (positive hk 0).le (by positivity),← rpow_natCast_mul (by norm_num),
    mul_comm (n:ℝ),rpow_mul_natCast (by norm_num)]

theorem geometric (e : ℝ) (N n : ℕ) :
    (relative N n)^e = ((1/2:ℝ)^e)^(N-n) := by
  rw [relative,← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num)]

/-- Every prefix and every clipped reading uses the same coefficient.
The hypotheses are the two estimates in physical widths. -/
theorem windows {α : Type*} (hk : 0 < k) (hc : 0 < c) (he : 0 < e)
    (hK : 0 ≤ K) (l : ℝ)
    (h : ∀ s : ℝ, 0 < |s| → ∀ N, Height k N c |s|⁻¹ →
      ∃ (D : ℝ → Set α) (W : ℕ → ℕ → Set α) (f : Set α → ℂ),
        f (D (2*π)) - f (D 0) = change a d s ∧
        (∀ j < count k N, ‖increment k D f W N j‖ ≤ K * width k N ^ (d-l)) ∧
        (∀ n ≤ N, ∀ j < count k n, ‖difference f
          (D (angle k n j)) (D (angle k n (j+1))) (W n j) (parent W n j)‖ ≤
            K * width k n ^ (d-l) * (relative N n)^e)) :
    Windows a d (factor d l) := by
  obtain ⟨N,hN,R,hR,hs⟩ := depth hk hc
  have hp := positive hk 0
  refine ⟨k,N,hN,(1/2:ℝ)^e,⟨by positivity,rpow_lt_one (by norm_num) (by norm_num) he⟩,
    K * width k 0 ^ (d-l),by positivity,R,hR,fun s h₀ => ?_⟩
  obtain ⟨D,W,f,hf,ht,hq⟩ := h s (hR.trans_le h₀) (N s) (hs s h₀)
  refine ⟨partition hk (N s) D f W hf,fun j hj => ?_,fun n hn j hj => ?_⟩
  · exact (ht j hj).trans_eq (by rw [paid hk,← mul_assoc])
  rw [charge]
  exact (hq n hn j hj).trans_eq (by rw [paid hk,geometric,← mul_assoc K])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
