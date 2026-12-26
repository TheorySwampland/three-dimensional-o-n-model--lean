module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Conditional

/-! The finite-graph tests from `center/pair.md`, in expanded form. For the
averaged lower bound the endpoint may have zero magnetization. A zero
endpoint then contributes nothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Moderate Moderate.Compare
open LayerBridge.Capacity (mean_const_mul)
open Large.Plane (energy)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+}
  {a b : Fin N} {hab : a ≠ b} {J : E → ℝ} {g c : I → ℝ} {U : (I → Spin N) → ℝ}
  {R t : ℝ}

private theorem zero_column {L : ((I → Spin N) → ℝ) → ℝ} (hc : ∀ i, 0 ≤ c i)
    (j : I) (hj : 0 = mag L a j) (x : ℝ) :
    mag L a j * x ≤ ∑ i, c i * test L a b i j := by
  rw [← hj, zero_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (Real.sqrt_nonneg _)

private theorem center_le {x y z : ℝ} (he : x ≤ Real.exp (y+z)) :
    Real.exp (-y)*x ≤ Real.exp z :=
  (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, neg_add_cancel_left])

variable (h : Easy hab J g U) (u v : E → I)
include h

theorem centered (hc : ∀ i, 0 ≤ c i) (hR : 0 < R)
    (hk : spread (mean (energy a u v J g U)) b c ≤ R^2) (ht : |t| ≤ 1/(4*R)) :
    let L := mean (energy a u v J g U)
    L (fun η => Real.exp (t*(projection c a η - L (projection c a)))) ≤ Real.exp (16*R^2*t^2) := by
  intro L
  have he (x y : ℝ) : Real.exp (t*(x-y)) = Real.exp (-(t*y)) * Real.exp (t*x) := by
    rw [← Real.exp_add, mul_sub, sub_eq_neg_add]
  simp only [L, he, mean_const_mul]
  exact center_le (subgaussian h u v hc hR hk ht)

theorem column_sum (hc : ∀ i, 0 ≤ c i) (j : I) :
    let L := mean (energy a u v J g U)
    mag L a j * ((∑ i, c i * mag L a i) -
      4*(1+Real.log (1/mag L a j))*√(∑ i, ∑ k, c i*c k*pair L b i k)) ≤
      ∑ i, c i * √(same L a b i j * (same L a b i j + 2*pair L b i j)) := by
  intro L
  rcases (first_nonneg h u v j).eq_or_lt with hj | hj
  · exact zero_column (a := a) (L := L) hc j hj _
  have he := column h u v hc j hj
  dsimp only at he
  rw [mean_projection (h.continuous_energy u v), mean_spread (h.continuous_energy u v)] at he
  exact he

variable [DecidableEq I] (S : Finset I) (σ : I → Spin N)

theorem look_centered (hc : ∀ i, 0 ≤ c i) (hR : 0 < R)
    (hk : spread (read hab (energy a u v J g U) S σ) b c ≤ R^2) (ht : |t| ≤ 1/(4*R)) :
    let L := read hab (energy a u v J g U) S σ
    L (fun η => Real.exp (t*(projection c a η - L (projection c a)))) ≤ Real.exp (16*R^2*t^2) := by
  intro L
  have he (x y : ℝ) : Real.exp (t*(x-y)) = Real.exp (-(t*y)) * Real.exp (t*x) := by
    rw [← Real.exp_add, mul_sub, sub_eq_neg_add]
  simp only [L, read, he, Record.look_const_mul]
  exact center_le (look_subgaussian h u v S σ hc hR hk ht)

theorem look_column_sum (hc : ∀ i, 0 ≤ c i) (j : I) :
    let L := read hab (energy a u v J g U) S σ
    mag L a j * ((∑ i, c i * mag L a i) -
      4*(1+Real.log (1/mag L a j))*√(∑ i, ∑ k, c i*c k*pair L b i k)) ≤
      ∑ i, c i * √(same L a b i j * (same L a b i j + 2*pair L b i j)) := by
  intro L
  rcases (look_first_nonneg h u v S σ j).eq_or_lt with hj | hj
  · exact zero_column (a := a) (L := L) hc j hj _
  have he := look_column h u v S σ hc j hj
  dsimp only at he
  rw [look_projection h u v S σ c, look_spread h u v S σ c] at he
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
