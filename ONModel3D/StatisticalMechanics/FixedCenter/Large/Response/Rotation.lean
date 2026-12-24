module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Fourth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Ratio
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic

/-! The sum of the squared mixed readings over the longitudinal weights in a
homogeneous field, uniform-phase-diagram/arm/rotation.md, (5). The two row
sums are used for each configuration, and only the fourth moment is
averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory LeeYang PhaseDiagram Plane
open LayerBridge.Capacity (exchange mean_mono mean_const_mul mean_add mean_const)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h r : ℝ}

/-- The readings which control the variance of the projected squares. -/
def debt (a b : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ i, ∑ j, triple a b u v J h σ i i j ^ 2 / split a b u v J h σ i j

theorem debt_nonneg (hJ : ∀ e, 0 ≤ J e) {h : I → ℝ} (hh : ∀ i, 0 ≤ h i) (σ : I → Spin N) :
    0 ≤ debt a b u v J h σ :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (split_nonneg hJ hh σ i j)

theorem debt_le (hJ : ∀ e, 0 ≤ J e) (hh : 0 < h) (hr : 0 < r)
    (hd : ∀ (σ : I → Spin N) (i j : I), 2 * split a b u v J (fun _ => h) σ i i *
      pair a b u v J (fun _ => h) σ i j ≤ split a b u v J (fun _ => h) σ i j) (σ : I → Spin N) :
    h * debt a b u v J (fun _ => h) σ ≤ r * (8/9 * Fintype.card I +
      1/9 * (h * ∑ i, ∑ j, pair a b u v J (fun _ => h) σ i j ^ 4 / r^9)) := by
  let g : I → ℝ := fun _ => h
  have hg : ∀ i, 0 ≤ g i := fun _ => hh.le
  let m := magnet a b u v J g σ
  let A (i : I) := split a b u v J g σ i i
  let K := pair a b u v J g σ
  let H (i j : I) := triple a b u v J g σ i i j
  have hm (i) : 0 ≤ m i := magnet_nonneg hJ hg σ i
  have hA (i) : 0 ≤ A i := split_nonneg hJ hg σ i i
  have hK (i j) : 0 ≤ K i j := pair_nonneg hJ hg σ i j
  have hH (i j) : 0 ≤ H i j := triple_nonneg hJ hg σ i i j
  have sK (i) : ∑ j, h * K i j = m i := sum_pair (a := a) (b := b) (u := u) (v := v) (J := J)
    (h := g) (σ := σ) i
  have sH (i) : ∑ j, h * H i j = A i := sum_triple (a := a) (b := b) (u := u) (v := v) (J := J)
    (h := g) (σ := σ) i i
  have hKm (i j) : h * K i j ≤ m j := by
    rw [← sK j, show K i j = K j i from pair_comm σ i j]
    exact Finset.single_le_sum (f := fun k => h * K j k)
      (fun k _ => mul_nonneg hh.le (hK j k)) (Finset.mem_univ i)
  have hpt (i j) : H i j ^ 2 / split a b u v J g σ i j ≤
      r * (5/9 * (H i j / A i) + 3/9 * (K i j / m j) + 1/9 * (K i j ^ 4 / r^9)) :=
    ratio_le hr hh (hm i) (hm j) (hA i) (hK i j) (hH i j)
      (triple_le hJ hg σ i i j) (split_lower hJ hg σ i j)
        (magnet_pow_four_le_split hJ hg σ i) (hd σ i j) (hKm i j)
  have hone {s t : ℝ} (hs : s = t) : s / t ≤ 1 := by
    rw [hs]
    exact div_self_le_one t
  have t1 : ∑ i, ∑ j, h * (H i j / A i) ≤ Fintype.card I := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ => ?_).trans_eq (by simp)
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div]
    exact hone (sH i)
  have t2 : ∑ i, ∑ j, h * (K i j / m j) ≤ Fintype.card I := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun j _ => ?_).trans_eq (by simp)
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div]
    refine hone ?_
    rw [← sK j]
    exact Finset.sum_congr rfl fun i _ => by rw [show K i j = K j i from pair_comm σ i j]
  calc
    h * debt a b u v J g σ ≤ h * ∑ i, ∑ j,
        r * (5/9 * (H i j / A i) + 3/9 * (K i j / m j) + 1/9 * (K i j ^ 4 / r^9)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        hpt i j) hh.le
    _ = r * (5/9 * ∑ i, ∑ j, h * (H i j / A i) + 3/9 * ∑ i, ∑ j, h * (K i j / m j) +
        1/9 * (h * ∑ i, ∑ j, K i j ^ 4 / r^9)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hr.le

/-- The averaged bound, once the sum of the fourth moments is at most `r^9` per site. -/
theorem mean_debt_le (hN : 2 ≤ N.val) (hJ : ∀ e, 0 ≤ J e) (hh : 0 < h) (hr : 0 < r)
    (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a)
    (hd : ∀ (σ : I → Spin N) (i j : I), 2 * split a b u v J (fun _ => h) σ i i *
      pair a b u v J (fun _ => h) σ i j ≤ split a b u v J (fun _ => h) σ i j)
    (hs : h * ∑ i, ∑ j, mean (Plane.energy (N := N) a u v J (fun _ => h) 0) (quadruple c b i j) ≤
      2 * r^9 * Fintype.card I) :
    h * mean (Plane.energy (N := N) a u v J (fun _ => h) 0) (debt a b u v J fun _ => h) ≤
      r * Fintype.card I := by
  let H := Plane.energy (N := N) a u v J (fun _ => h) 0
  have hH : Continuous H := continuous_energy continuous_const
  let P (i j : I) (σ : I → Spin N) := pair a b u v J (fun _ => h) σ i j ^ 4
  have hP (i j : I) : Continuous (P i j) := (continuous_pair_reading _ i j).pow 4
  have hS : Continuous fun σ => ∑ i, ∑ j, P i j σ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hP i j
  have hi {F : (I → Spin N) → ℝ} (hF : Continuous F) :
      Integrable (fun σ => F σ * Real.exp (H σ)) (prior I N) :=
    (hF.mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum : mean H (fun σ => ∑ i, ∑ j, P i j σ) = ∑ i, ∑ j, mean H (P i j) := by
    simp only [mean, Finset.sum_mul, ← Finset.sum_div]
    congr 1
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi (hP i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi (hP i j)
  have h4 : h * mean H (fun σ => ∑ i, ∑ j, P i j σ) ≤ r^9 * Fintype.card I := by
    have : 2 * ∑ i, ∑ j, mean H (P i j) ≤ ∑ i, ∑ j, mean H (quadruple c b i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => fourth_moment_le hN hJ (fun _ => hh.le) hab hcb hca i j
    rw [hsum]
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have hle : mean H (fun σ => h * debt a b u v J (fun _ => h) σ) ≤
      mean H (fun σ => r * (8/9 * Fintype.card I) + r * (1/9 * h / r^9) * ∑ i, ∑ j, P i j σ) := by
    refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos hH).le
    refine integral_mono_of_nonneg (.of_forall fun σ => ?_)
      (hi (continuous_const.add (continuous_const.mul hS))) (.of_forall fun σ => ?_)
    · exact mul_nonneg (mul_nonneg hh.le (debt_nonneg hJ (fun _ => hh.le) σ)) (Real.exp_pos _).le
    · refine mul_le_mul_of_nonneg_right ((debt_le hJ hh hr hd σ).trans_eq ?_) (Real.exp_pos _).le
      simp only [P, ← Finset.sum_div]
      ring
  rw [mean_const_mul] at hle
  refine hle.trans ?_
  have hS' : Continuous fun σ => r * (1/9 * h / r^9) * ∑ i, ∑ j, P i j σ := continuous_const.mul hS
  rw [mean_add H continuous_const hS' hH, mean_const hH, mean_const_mul]
  have h9 : 0 < r^9 := by positivity
  have : r * (1/9 * h / r^9) * mean H (fun σ => ∑ i, ∑ j, P i j σ) ≤
      r * (1/9 * Fintype.card I) := by
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ r * (1/9) / r^9)
    calc
      _ = r * (1/9) / r^9 * (h * mean H (fun σ => ∑ i, ∑ j, P i j σ)) := by ring
      _ ≤ _ := h5
      _ = _ := by field_simp
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
