module

public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Graph

/-! Exponential weights in the graph distance. Neighbours change the weight by
a bounded factor and every site has at most six internal bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay

variable {Λ : Finset Site}

theorem length_zero : length 0 = 0 := by simp [length]

theorem length_step (b : Site × Fin 3) (y : Site) :
    |length (b.1 - y) - length (target b - y)| ≤ 1 := by
  unfold length
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 3) : |(|((b.1 - y) i : ℝ)| - |((target b - y) i : ℝ)|)| ≤
      if i = b.2 then (1:ℝ) else 0 := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    by_cases hi : i = b.2
    · subst hi
      simp [target]
    · simp [target, hi]
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

theorem exp_gap {r s t : ℝ} (hr : 0 ≤ r) (h : |s - t| ≤ 1) :
    |Real.exp (r * s) - Real.exp (r * t)| ≤ (Real.exp r - 1) * Real.exp (r * s) := by
  have hs := abs_le.mp h
  have hp := Real.exp_pos (r * s)
  have h₁ : Real.exp (r * t) ≤ Real.exp r * Real.exp (r * s) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h₂ : Real.exp (-r) * Real.exp (r * s) ≤ Real.exp (r * t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h₃ : 1 - Real.exp (-r) ≤ Real.exp r - 1 := by
    linarith [Real.add_one_le_exp r, Real.add_one_le_exp (-r)]
  refine abs_le.mpr ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_right h₃ hp.le
  linarith

/-- The exponential weight centered at `y`. -/
def weightAt (r : ℝ) (y : Site) (x : ↥Λ) : ℝ := Real.exp (r * length (x.val - y))

theorem weight_gap {r : ℝ} (hr : 0 ≤ r) (y : Site) (b : Internal Λ) :
    |weightAt r y (tail b) - weightAt r y (head b)| ≤
      (Real.exp r - 1) * weightAt r y (tail b) ∧
    |weightAt r y (tail b) - weightAt r y (head b)| ≤
      (Real.exp r - 1) * weightAt r y (head b) := by
  have h := length_step b.val y
  refine ⟨exp_gap hr h, ?_⟩
  rw [abs_sub_comm]
  rw [abs_sub_comm] at h
  exact exp_gap hr h

private theorem sum_injective_le {K : Type} [Fintype K] {φ : K → ↥Λ × Fin 3}
    (hφ : Function.Injective φ) {g : ↥Λ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ b, g (φ b).1 ≤ 3 * ∑ x, g x := by
  classical
  calc
    _ = ∑ p ∈ Finset.univ.image φ, g p.1 :=
      (Finset.sum_image (f := fun p : ↥Λ × Fin 3 => g p.1) hφ.injOn).symm
    _ ≤ ∑ p : ↥Λ × Fin 3, g p.1 := Finset.sum_le_univ_sum_of_nonneg fun p => hg p.1
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Finset.mul_sum]

theorem sum_tail_le {g : ↥Λ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ b : Internal Λ, g (tail b) ≤ 3 * ∑ x, g x := by
  refine sum_injective_le (φ := fun b : Internal Λ => (tail b, b.val.2)) (fun b c h => ?_) hg
  have h₁ : b.val.1 = c.val.1 := congrArg (fun p : ↥Λ × Fin 3 => p.1.val) h
  have h₂ : b.val.2 = c.val.2 := congrArg (fun p : ↥Λ × Fin 3 => p.2) h
  exact Subtype.ext (Prod.ext h₁ h₂)

theorem sum_head_le {g : ↥Λ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ b : Internal Λ, g (head b) ≤ 3 * ∑ x, g x := by
  refine sum_injective_le (φ := fun b : Internal Λ => (head b, b.val.2)) (fun b c h => ?_) hg
  have h₁ : target b.val = target c.val := congrArg (fun p : ↥Λ × Fin 3 => p.1.val) h
  have h₂ : b.val.2 = c.val.2 := congrArg (fun p : ↥Λ × Fin 3 => p.2) h
  unfold target at h₁
  rw [h₂] at h₁
  exact Subtype.ext (Prod.ext (add_right_cancel h₁) h₂)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay
end
