module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Raw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Exponent

/-! Specialize the fixed-position estimate to the identity in each slot. All orders
up to twice the current order can be used at the same threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Filter

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {k R r q : ℕ} {A C B : ℝ}

theorem identity_rows (f : (Fin k → Site) → ℝ) (x : Fin k → Site) :
    rows (fun _ => 0) (fun _ => 1) (fun _ x y => if x = y then 1 else 0) f x = f x := by
  unfold rows
  rw [sum_eq_single_of_mem x (Fintype.mem_piFinset.mpr fun a => by simp [cell_one])]
  · simp
  intro y hy h
  exact absurd (funext fun a => by simpa [cell_one] using Fintype.mem_piFinset.mp hy a) h

/-- The unmarked projection on a full box one reserved depth from the mirror. -/
def Full (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : ℝ) (R r q : ℕ) (B : ℝ) : Prop :=
  ∀ p : ℤ, ∀ k, 1 ≤ k → k ≤ 2*r →
    rect (fun _ => front₀ p (depth A R r) R R) (forecast (k := k) i j ν R q p) ≤
      (r:ℝ)^(B*k)

theorem ratio_cost (hA : 0 ≤ A) (hC : 1 ≤ C) (B : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → ∀ k : ℕ, 1 ≤ k → k ≤ 2*r →
      (C*k*((R:ℝ)/depth A R r))^(B*k) ≤ (r:ℝ)^(((A+3)*max B 1)*k) := by
  filter_upwards [eventually_ge_atTop 1,Screen.late_power (128*C)
    (by linarith : A+2 < A+3)] with r hr hlate R hR k hk hk'
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0:ℝ) < depth A R r := Nat.cast_pos.mpr (depth_one _ _ _)
  have hd' : 1 ≤ (R:ℝ) / depth A R r := (one_le_div hd).mpr (by exact_mod_cast depth_le hA hr hR)
  have hc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
    (show (1:ℝ) ≤ k by exact_mod_cast hk)) hd'
  have hb : C*k*((R:ℝ)/depth A R r) ≤ (r:ℝ)^(A+3) := by
    have h₁ : (k:ℝ) ≤ 2*r := by exact_mod_cast hk'
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ C))
      (depth_ratio hA hr) (by positivity) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) hlate
    rw [show A+2 = A+1+1 by ring,Real.rpow_add_one (by positivity : (r:ℝ) ≠ 0) (A+1)]
    ring
  have h₀ := le_max_right B 1
  refine (Real.rpow_le_rpow_of_exponent_le hc (mul_le_mul_of_nonneg_right
    (le_max_left B 1) (Nat.cast_nonneg k))).trans ?_
  rw [mul_assoc (A+3),Real.rpow_mul (Nat.cast_nonneg r)]
  exact Real.rpow_le_rpow (by positivity) hb (by positivity)

theorem FinePoint.full (h : FinePoint i j ν) (hA : 0 ≤ A) (hq : 2 ≤ q) :
    ∃ η₁ > 0, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ B ≥ (1:ℝ), ∃ r₀ : ℕ,
      Late i j ν η C₀ fun R => ∀ r ≥ r₀, Full i j ν A R r q B := by
  obtain ⟨_,_,k₀,η₁,hη₁,h⟩ := h
  refine ⟨η₁,hη₁,fun η hη hη' C₀ => ?_⟩
  obtain ⟨B,C,hC,R₀,h⟩ := h η hη hη' C₀ 1 k₀ le_rfl q hq
  obtain ⟨r₀,hr₀⟩ := (ratio_cost hA hC B).exists_forall_of_atTop
  have hB := le_max_right B 1
  refine ⟨(A+3)*max B 1,one_le_mul_of_one_le_of_one_le (by linarith) hB,
    max r₀ 1,max R₀ 1,fun R hR hrec r hr p k hk hk' => ?_⟩
  have he := h R (le_of_max_le_left hR) hrec (depth A R r) (depth_one _ _ _)
    (depth_le hA (le_of_max_le_right hr) (le_of_max_le_right hR)) p 0 k hk ∅
    (fun _ => 1) (fun _ x y => if x = y then 1 else 0)
    (by simp) (by simp)
  simp only [identity_rows,prod_empty,mul_one] at he
  exact he.trans (hr₀ r (le_of_max_le_left hr) R (le_of_max_le_right hR) k hk hk')

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
