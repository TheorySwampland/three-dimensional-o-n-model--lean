module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A pure estimate in each variable controls all mixed differences at half the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

private theorem scale {h d L : ℕ} (hd : h * 2^d ≤ L+1) :
    (h:ℝ) / (L+1) ≤ (1/2:ℝ)^d := by
  rw [one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hd

variable {f : ℕ → ℕ → ℝ} {C : ℝ} {m L : ℕ}
    (hc : 0 ≤ C)
    (hf : ∀ i j, |f i j| ≤ C)
    (hx : ∀ h i j : ℕ, |(dx h ^ (2*m)) f i j| ≤ C * ((h:ℝ)/(L+1))^(2*m))
    (hy : ∀ h i j : ℕ, |(dy h ^ (2*m)) f i j| ≤ C * ((h:ℝ)/(L+1))^(2*m))

include hc hf hx hy in
theorem estimate (d h : ℕ) (hh : h * 2^d ≤ L+1)
    (p a q b i j : ℕ) (hlo : m ≤ p+a+q+b) (hp : p+a ≤ 2*m) (hq : q+b ≤ 2*m) :
    |value h p a q b f i j| ≤ C * 2048^m * weight d m (p+a+q+b) (a+b) := by
  induction d generalizing h p a q b with
  | zero =>
    apply (value_bound h p a q b f i j hf).trans
    simpa only [pow_zero,one_pow,mul_one] using terminal (m := m) (k := p+a+q+b)
      (n := p+a+q+b) 0 (a+b) (by omega) (by omega) hc
  | succ d ih =>
    refine refine_step f i j h m (d+1) (C * 2048^m) ?_ ?_ p a q b hlo hp hq
    · intro a b ht ha hb
      have hd : 2*h * 2^d ≤ L+1 := by
        rwa [pow_succ',← mul_assoc,mul_comm h] at hh
      have hs := ih (2*h) hd a 0 b 0 (by omega) (by omega) (by omega)
      simp only [Nat.add_zero, zero_add] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (weight_step d ht) (by positivity))
    · intro p a q b ha hb he
      have hscale := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (scale hh) (2*m)) hc
      rcases he with hp'|hq'
      · have hd (i j : ℕ) : |(dx h ^ (p+a)) f i j| ≤ C * ((1/2:ℝ)^(d+1))^(2*m) := by
          rw [hp']
          exact (hx h i j).trans hscale
        exact (value_bound_x h p a q b f i j hd).trans
          (terminal (d+1) (a+b) (by omega) (by omega) hc)
      · have hd (i j : ℕ) : |(dy h ^ (q+b)) f i j| ≤ C * ((1/2:ℝ)^(d+1))^(2*m) := by
          rw [hq']
          exact (hy h i j).trans hscale
        exact (value_bound_y h p a q b f i j hd).trans
          (terminal (d+1) (a+b) (by omega) (by omega) hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
