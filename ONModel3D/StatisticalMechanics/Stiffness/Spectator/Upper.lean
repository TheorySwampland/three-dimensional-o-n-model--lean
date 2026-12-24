module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Taylor
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Small

/-! The rotated integral is at most the partition function with its curvature and a
fourth-order term, for a rotation in any plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

theorem one_add_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := sum_le_hasSum (Finset.range 2) (fun n _ => by
    rw [pow_mul]
    positivity) (Real.hasSum_cosh x)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

theorem sinh_reduced {s x : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : 0 ≤ x) :
    s * x ≤ Real.sinh (s * x) ∧ Real.sinh (s * x) ≤ s * x + s ^ 3 * Real.sinh x := by
  refine ⟨Real.self_le_sinh_iff.mpr (mul_nonneg h0 hx),?_⟩
  have hf : HasSum (fun n : ℕ => if n = 0 then s * x else 0) (s * x) := hasSum_ite_eq (0:ℕ) _
  refine hasSum_le (fun n => ?_) (Real.hasSum_sinh (s * x))
    (hf.add ((Real.hasSum_sinh x).mul_left (s ^ 3)))
  have hp : 0 ≤ x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by positivity
  by_cases hn : n = 0
  · subst hn
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, ite_true]
    exact le_add_of_nonneg_right (by positivity)
  · have h2 : s ^ (2 * n + 1) ≤ s ^ 3 := pow_le_pow_of_le_one h0 h1 (by omega)
    simp only [hn, ite_false, zero_add, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h2 hp

/-- The two coefficients of an imaginary rotation at a reduced angle. -/
theorem reduced_bounds {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x : ℝ) :
    |Real.cosh (s * x) - 1 - s ^ 2 * (x ^ 2 / 2)| ≤ s ^ 4 * Real.cosh x ∧
      |Real.cosh (s * x) - 1| ≤ s ^ 2 * (2 * Real.cosh x) ∧
        |Real.sinh (s * x) - s * x| ≤ s ^ 3 * Real.cosh x ∧
          |Real.sinh (s * x)| ≤ s * (2 * Real.cosh x) ∧ |x| ≤ Real.cosh x := by
  have hc := Real.cosh_pos x
  have hs4 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have hs3 : s ^ 3 ≤ s := pow_le_of_le_one h0 h1 (by norm_num)
  have hq : x ^ 2 / 2 ≤ Real.cosh x := by
    have := one_add_sq_le_cosh x
    linarith
  have e1 : |Real.cosh (s * x) - 1 - s ^ 2 * (x ^ 2 / 2)| ≤ s ^ 4 * Real.cosh x := by
    have h2 := cosh_reduced h0 h1 x
    have h3 := one_add_sq_le_cosh (s * x)
    rw [mul_pow] at h3
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hx1 : |x| ≤ Real.sinh |x| := Real.self_le_sinh_iff.mpr (abs_nonneg x)
  have hx2 : Real.sinh |x| ≤ Real.cosh x := by
    rw [← Real.cosh_abs x]
    exact (Real.sinh_lt_cosh _).le
  obtain ⟨h4,h5⟩ := sinh_reduced h0 h1 (abs_nonneg x)
  have e3 : |Real.sinh (s * x) - s * x| = Real.sinh (s * |x|) - s * |x| := by
    rw [← abs_of_nonneg (sub_nonneg.mpr h4)]
    rcases abs_cases x with ⟨h,-⟩ | ⟨h,-⟩
    · rw [h]
    · rw [h, mul_neg, Real.sinh_neg, ← neg_sub, abs_neg, neg_sub_neg]
  have h6 : s ^ 3 * Real.sinh |x| ≤ s ^ 3 * Real.cosh x := mul_le_mul_of_nonneg_left hx2 (by positivity)
  refine ⟨e1,?_,by rw [e3]; linarith,?_,hx1.trans hx2⟩
  · have h7 := (abs_le.mp e1)
    have h8 : s ^ 4 * Real.cosh x ≤ s ^ 2 * Real.cosh x := mul_le_mul_of_nonneg_right hs4 hc.le
    have h9 : s ^ 2 * (x ^ 2 / 2) ≤ s ^ 2 * Real.cosh x := mul_le_mul_of_nonneg_left hq (sq_nonneg s)
    rw [abs_of_nonneg (by linarith [Real.one_le_cosh (s * x)])]
    linarith
  · have h7 : |Real.sinh (s * x)| = Real.sinh (s * |x|) := by
      rw [Real.abs_sinh, abs_mul, abs_of_nonneg h0]
    have h8 : s ^ 3 * Real.cosh x ≤ s * Real.cosh x := mul_le_mul_of_nonneg_right hs3 hc.le
    have h9 : s * |x| ≤ s * Real.cosh x := mul_le_mul_of_nonneg_left (hx1.trans hx2) h0
    rw [h7]
    linarith

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {u v : E → I} {J : E → ℝ}

omit [Fintype I] [Fintype E] in
theorem plane_products (hab : a ≠ b) (s t : Spin N) : |contact a b s t| ≤ 1 ∧ |wedge a b s t| ≤ 1 := by
  have hr (s : Spin N) : s.val a ^ 2 + s.val b ^ 2 ≤ 1 := by
    rw [← radius_sq hab]
    exact pow_le_one₀ (radius_nonneg s) (radius_le_one s)
  have h1 := hr s
  have h2 := hr t
  constructor
  · rw [contact, abs_le]
    constructor <;> nlinarith [sq_nonneg (s.val a - t.val a), sq_nonneg (s.val b - t.val b),
      sq_nonneg (s.val a + t.val a), sq_nonneg (s.val b + t.val b)]
  · rw [wedge, abs_le]
    constructor <;> nlinarith [sq_nonneg (s.val a - t.val b), sq_nonneg (s.val b - t.val a),
      sq_nonneg (s.val a + t.val b), sq_nonneg (s.val b + t.val a)]

omit [Fintype I] in
theorem abs_weighted_le (hJ : ∀ e, 0 ≤ J e) {f p : E → ℝ} {g : E → ℝ} (hf : ∀ e, |f e| ≤ g e)
    (hp : ∀ e, |p e| ≤ 1) : |∑ e, J e * f e * p e| ≤ ∑ e, J e * g e := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hJ e)]
  have h1 : 0 ≤ J e * |f e| := mul_nonneg (hJ e) (abs_nonneg _)
  exact (mul_le_of_le_one_right h1 (hp e)).trans (mul_le_mul_of_nonneg_left (hf e) (hJ e))

/-- The rotated integral to second order. -/
theorem exists_spun_upper (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) {H : (I → Spin N) → ℝ}
    (hH : Continuous H) (α : E → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      spun a b u v J H (fun e => s * α e) ≤
        partition H * (1 + s ^ 2 * curvature u v J a b H α / 2 + s ^ 4 * C) := by
  let c : ℝ := 2 * ∑ e, J e * Real.cosh (α e)
  have hc0 : 0 ≤ ∑ e, J e * Real.cosh (α e) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hJ e) (Real.cosh_pos _).le
  have hc : 0 ≤ c := mul_nonneg zero_le_two hc0
  let D : ℝ := c + c ^ 2 + (c ^ 2 + c ^ 3 + 16 * c ^ 4 * Real.exp (2 * c))
  refine ⟨D,by positivity,fun s h0 h1 => ?_⟩
  have hpoint (σ : I → Spin N) : (Complex.exp (twist u v J a b (fun e => s * α e) σ)).re ≤
      1 + s ^ 2 / 2 * (cost u v J a b α σ - flow u v J a b α σ ^ 2) + s ^ 4 * D := by
    let A := ∑ e, J e * (Real.cosh (s * α e) - 1) * contact a b (σ (u e)) (σ (v e))
    let B := ∑ e, J e * Real.sinh (s * α e) * wedge a b (σ (u e)) (σ (v e))
    have hk (e : E) := (plane_products hab (σ (u e)) (σ (v e))).1
    have hw (e : E) := (plane_products hab (σ (u e)) (σ (v e))).2
    have hA : |A| ≤ s ^ 2 * c := (abs_weighted_le hJ
      (fun e => (reduced_bounds h0 h1 (α e)).2.1) hk).trans_eq (by
        simp only [c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring)
    have hB : |B| ≤ s * c := (abs_weighted_le hJ
      (fun e => (reduced_bounds h0 h1 (α e)).2.2.2.1) hw).trans_eq (by
        simp only [c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring)
    have hA2 : |A - s ^ 2 / 2 * cost u v J a b α σ| ≤ s ^ 4 * c := by
      have e1 : A - s ^ 2 / 2 * cost u v J a b α σ = ∑ e, J e *
          (Real.cosh (s * α e) - 1 - s ^ 2 * (α e ^ 2 / 2)) * contact a b (σ (u e)) (σ (v e)) := by
        simp only [A, cost, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [e1]
      refine (abs_weighted_le hJ (fun e => (reduced_bounds h0 h1 (α e)).1) hk).trans ?_
      have e2 : ∑ e, J e * (s ^ 4 * Real.cosh (α e)) = s ^ 4 * ∑ e, J e * Real.cosh (α e) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by simp only [c]; linarith) (by positivity)
    have hB2 : |B - s * flow u v J a b α σ| ≤ s ^ 3 * c := by
      have e1 : B - s * flow u v J a b α σ = ∑ e, J e *
          (Real.sinh (s * α e) - s * α e) * wedge a b (σ (u e)) (σ (v e)) := by
        simp only [B, flow, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [e1]
      refine (abs_weighted_le hJ (fun e => (reduced_bounds h0 h1 (α e)).2.2.1) hw).trans ?_
      have e2 : ∑ e, J e * (s ^ 3 * Real.cosh (α e)) = s ^ 3 * ∑ e, J e * Real.cosh (α e) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by simp only [c]; linarith) (by positivity)
    have hF : |s * flow u v J a b α σ| ≤ s * c := by
      rw [abs_mul, abs_of_nonneg h0]
      refine mul_le_mul_of_nonneg_left ?_ h0
      refine (abs_weighted_le hJ (fun e => (reduced_bounds h0 h1 (α e)).2.2.2.2) hw).trans ?_
      simp only [c]
      linarith
    have hBF : (s * flow u v J a b α σ) ^ 2 - B ^ 2 ≤ s ^ 4 * (2 * c ^ 2) := by
      have e1 : (s * flow u v J a b α σ) ^ 2 - B ^ 2 =
          -((B - s * flow u v J a b α σ) * (B + s * flow u v J a b α σ)) := by ring
      rw [e1]
      refine (le_abs_self _).trans ?_
      rw [abs_neg, abs_mul]
      have h2 : |B + s * flow u v J a b α σ| ≤ s * (2 * c) := (abs_add_le _ _).trans (by linarith)
      exact (mul_le_mul hB2 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 := re_exp_le h0 h1 hc hA hB
    have h3 := (abs_le.mp hA2).2
    have h4 : twist u v J a b (fun e => s * α e) σ = (A : ℂ) + Complex.I * (B : ℂ) := rfl
    rw [h4]
    refine h2.trans ?_
    have e5 : (s * flow u v J a b α σ) ^ 2 = s ^ 2 * flow u v J a b α σ ^ 2 := by ring
    rw [e5] at hBF
    simp only [D]
    linarith
  have hZ : 0 < partition H := LeeYang.partition_pos hH
  have ct : Continuous fun σ : I → Spin N => (Complex.exp (twist u v J a b (fun e => s * α e) σ)).re :=
    Complex.continuous_re.comp (continuous_twist _).cexp
  have e1 : spun a b u v J H (fun e => s * α e) = mean H
      (fun σ => (Complex.exp (twist u v J a b (fun e => s * α e) σ)).re) * partition H := by
    have hi : Integrable (fun σ : I → Spin N => Complex.exp (twist u v J a b (fun e => s * α e) σ) *
        (Real.exp (H σ) : ℂ)) (prior I N) := ((continuous_twist _).cexp.mul
      (Complex.continuous_ofReal.comp hH.rexp)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [mean, div_mul_cancel₀ _ hZ.ne', spun]
    refine (Complex.reCLM.integral_comp_comm hi).symm.trans ?_
    exact integral_congr_ae (.of_forall fun σ => by
      exact Complex.re_mul_ofReal _ _)
  have hq : Continuous fun σ : I → Spin N => cost u v J a b α σ - flow u v J a b α σ ^ 2 :=
    (continuous_cost α).sub ((continuous_flow α).pow 2)
  have h2 := LayerBridge.Capacity.mean_mono hH (G := fun σ => 1 + s ^ 2 / 2 *
      (cost u v J a b α σ - flow u v J a b α σ ^ 2) + s ^ 4 * D) ct ((continuous_const.add
    (continuous_const.mul hq)).add continuous_const) hpoint
  rw [LayerBridge.Capacity.mean_add H (F := fun σ => 1 + s ^ 2 / 2 *
      (cost u v J a b α σ - flow u v J a b α σ ^ 2)) (G := fun _ => s ^ 4 * D)
      (continuous_const.add (continuous_const.mul hq)) continuous_const hH,
    LayerBridge.Capacity.mean_add H (F := fun _ => 1) (G := fun σ => s ^ 2 / 2 *
      (cost u v J a b α σ - flow u v J a b α σ ^ 2)) continuous_const (continuous_const.mul hq) hH,
    LayerBridge.Capacity.mean_const hH, LayerBridge.Capacity.mean_const hH,
    LayerBridge.Capacity.mean_const_mul, LayerBridge.Capacity.mean_sub H
      (F := cost u v J a b α) (G := fun σ => flow u v J a b α σ ^ 2) (continuous_cost α)
      ((continuous_flow α).pow 2) hH] at h2
  rw [e1, mul_comm]
  refine mul_le_mul_of_nonneg_left (h2.trans_eq ?_) hZ.le
  rw [curvature]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
