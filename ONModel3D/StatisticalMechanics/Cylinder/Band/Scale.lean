module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Diagonal
import Mathlib.Tactic

/-! Choosing the number of replicated pairs and diagonal buffer length.
Their product is uniformly comparable to the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

variable {k d a p M : ℕ}

theorem scales (hM : 32*d ≤ M) (hk : 0 < k) (hd : 16384*k ≤ d) :
    ∃ a p : ℕ, 0 < a ∧ 0 < p ∧ 16*a*d ≤ M ∧ M ≤ 32*a*d ∧ 2*a*d < M ∧
      6*p + 10*k ≤ d ∧ d ≤ 32*p ∧ M ≤ 256*(p*(4*a)) ∧ p*(4*a) ≤ M := by
  let a := M / (16*d)
  let p := d / 16
  have hd' : 0 < 16*d := by omega
  have ha : 0 < a := Nat.div_pos (by omega) hd'
  have hp : 0 < p := by unfold p; omega
  have hup : 16*d*a ≤ M := Nat.mul_div_le _ _
  have hlo : M < 16*d*(a+1) := Nat.lt_mul_div_succ _ hd'
  have h₁ : 16*a*d ≤ M := by linarith only [hup]
  have h₂ : M ≤ 32*a*d := by
    have hh := Nat.mul_le_mul_left (16*d) (by omega : a+1 ≤ 2*a)
    linarith only [hlo,hh]
  have h₃ : d ≤ 32*p := by unfold p; omega
  refine ⟨a,p,ha,hp,h₁,h₂,?_,by unfold p; omega,h₃,?_,?_⟩
  · have : 0 < a*d := Nat.mul_pos ha (by omega)
    linarith only [h₁,this]
  · linarith only [h₂,Nat.mul_le_mul_left a h₃]
  · have h₄ : p ≤ d := Nat.div_le_self _ _
    linarith only [h₁,Nat.mul_le_mul_left a h₄,Nat.zero_le (a*d)]

theorem ratio_conditions (hp : 0 < p) (hd : 0 < d) (hk : 16384*k ≤ d) (h : d ≤ 32*p) :
    64*(k:ℝ)/d ∈ Set.Icc (0:ℝ) 1 ∧ 2*(k:ℝ)/p ≤ 64*(k:ℝ)/d := by
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · rw [div_le_one (Nat.cast_pos.mpr hd)]
    exact_mod_cast (by omega : 64*k ≤ d)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hd)]
  have hd' : (d:ℝ) ≤ 32*p := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) k)]

theorem price (a k d : ℕ) (B : ℝ) :
    4^(4*a*k) * (B * (64*(k:ℝ)/d)^(a*k)) = B * (16384*(k:ℝ)/d)^(a*k) := by
  rw [mul_left_comm,Nat.mul_assoc 4,pow_mul,← mul_pow]
  congr 2
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
