module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Limited

/-! One period of unmarked transport can be restored after taking finitely many bounded subtractions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

variable {ι P : Type*} [Fintype ι] {f g : P → ℕ → ℝ} {r : ℝ}

def Decays (r : ℝ) (f : P → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p n, |f p n| ≤ C * r^n

namespace Decays

theorem sub (hf : Decays r f) (hg : Decays r g) : Decays r fun p n => f p n - g p n := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun p n => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h p n) (k p n))

theorem sum {x : ι → P → ℕ → ℝ} (h : ∀ i, Decays r (x i)) :
    Decays r fun p n => ∑ i, x i p n := by
  unfold Decays at h
  choose c hc hb using h
  refine ⟨∑ i, c i,Finset.sum_nonneg fun i _ => hc i,fun p n => ?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i p n)

theorem mul {x : P → ℝ} (h : Limited x) (hf : Decays r f) :
    Decays r fun p n => x p * f p n := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := hf
  refine ⟨C*D,mul_nonneg hC hD,fun p n => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (h p) (k p n) (abs_nonneg _) hC

theorem extend (hr : 0 < r) (h₀ : Limited fun p => f p 0)
    (hs : Decays r fun p n => f p (n+1)) : Decays r f := by
  obtain ⟨C,hC,h⟩ := h₀
  obtain ⟨D,hD,k⟩ := hs
  refine ⟨max C (D/r),le_max_of_le_left hC,fun p n => ?_⟩
  cases n with
  | zero => simpa only [pow_zero,mul_one] using (h p).trans (le_max_left C (D/r))
  | succ n =>
    rw [pow_succ',← mul_assoc]
    exact (k p n).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hr).mp (le_max_right _ _)) (pow_pos hr _).le)

end Decays

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
