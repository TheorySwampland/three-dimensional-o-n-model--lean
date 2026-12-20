module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Wall
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Bound

/-! The two-source pressure estimate on finite shells, ising-ii/center.md,
lines 20–49 and os/vector/bridge.md, lines 40–48. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I E : Type*} [Fintype I] {N : ℕ+}

theorem indicator_abs_sum [DecidableEq I] (S : Finset I) :
    (∑ i, |indicator S i|) = (S.card : ℝ) := by
  simp [indicator, apply_ite abs]

variable [Fintype E]

theorem pressure_eq_log (u v : E → I) (J : E → ℝ) (j : Fin N) (f g : I → ℝ)
    (U : (I → Spin N) → ℝ) (t s : ℝ) :
    pressure u v J j f g U t s =
      Real.log (partition (potential u v J j (fun i => t * f i + s * g i) U)) := by
  have he : field u v J j f g t s U = potential u v J j (fun i => t * f i + s * g i) U := by
    funext σ
    simp only [field, potential, projection, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc, add_assoc]
  rw [pressure, he]

variable [DecidableEq I] {a j : Fin N} {J : E → ℝ} {U : (I → Spin N) → ℝ} {r : I → ℝ}

theorem shell_bound (u v : E → I) (hJ : ∀ e, 0 ≤ J e) (haj : a ≠ j)
    (hU : Allowed a U) (hfix : Fixed a j U) {S T : Finset I}
    (hs : ∀ i ∈ S, r i = 1) (ht : ∀ i ∈ T, r i = 0)
    {A l M : ℝ} (hs' : (S.card : ℝ) ≤ A) (ht' : (T.card : ℝ) ≤ A)
    (hl : 0 < l) (hm : l ≤ M) :
    let P := pressure u v J j (indicator S) (indicator T) U
    |P 0 0 + P M M - P l M - P M l| ≤
      cost u v J r * (Real.log M - Real.log l)^2 + A * (l+l) := by
  have hn (D : Finset I) (i : I) : 0 ≤ indicator D i := ite_nonneg zero_le_one le_rfl
  refine pressure_bound u v hJ haj hU hfix (hn S) (hn T) ?_ ?_ ?_ ?_ hl hm
  · intro i
    by_cases hi : i ∈ S
    · rw [hs i hi, one_mul]
    · simp [indicator, hi]
  · intro i
    by_cases hi : i ∈ T
    · rw [ht i hi, zero_mul]
    · simp [indicator, hi]
  · exact (indicator_abs_sum S).trans_le hs'
  · exact (indicator_abs_sum T).trans_le ht'

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
