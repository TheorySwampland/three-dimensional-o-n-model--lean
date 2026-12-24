module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Visible
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Curvature
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The rotated integral is bounded below by the curvature at angle zero. The field
may lie in the plane of the rotation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {u v : E → I}
  {J : E → ℝ} {h : I → ℝ} {U : (I → Spin N) → ℝ}

theorem localCurvature_field (hab : a ≠ b) (t : E → ℝ) (σ : I → Spin N) :
    localCurvature a b u v J h t σ =
      bracket a b u v J h σ (fun x => cost u v J a b t (place hab σ x)) -
        bracket a b u v J h σ (fun x => (flow u v J a b t (place hab σ x))^2) := by
  rw [localCurvature, tableCurvature]
  refine congrArg₂ (· - ·) (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
    (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
  · rw [cost, Fintype.sum_sum_type]
    simp only [contact_place, coupling, Sum.elim_inl, Sum.elim_inr, charge_edge, Pi.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun e _ => by ring
  · rw [flow, Fintype.sum_sum_type, ← neg_sq (∑ e, J e * t e * _)]
    simp only [wedge_place, coupling, Sum.elim_inl, Sum.elim_inr, charge_edge, Pi.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ => by ring)

theorem continuous_curvature_parts (hab : a ≠ b) (t : E → ℝ) :
    Continuous (fun σ : I → Spin N =>
      bracket a b u v J h σ (fun x => cost u v J a b t (place hab σ x))) ∧
    Continuous (fun σ : I → Spin N =>
      bracket a b u v J h σ (fun x => (flow u v J a b t (place hab σ x))^2)) :=
  ⟨continuous_bracket (F := fun σ x => cost u v J a b t (place hab σ x))
    ((continuous_cost t).comp (continuous_place hab)),
    continuous_bracket (F := fun σ x => (flow u v J a b t (place hab σ x))^2)
      (((continuous_flow t).comp (continuous_place hab)).pow 2)⟩

/-- The conditional curvatures average to the curvature of the law, with a field. -/
theorem mean_curvature_field (hab : a ≠ b) (hU : Visible hab U) (hc : Continuous U) (t : E → ℝ) :
    mean (energy a u v J h U) (localCurvature a b u v J h t) =
      curvature u v J a b (energy a u v J h U) t := by
  have hH : Continuous (energy a u v J h U) := FixedCenter.Large.Plane.continuous_energy hc
  have hb1 := mean_bracket (u := u) (v := v) (J := J) (h := h) hab hU hc
    (F := cost u v J a b t) (continuous_cost t)
  have hb2 := mean_bracket (u := u) (v := v) (J := J) (h := h) hab hU hc
    (F := fun σ => (flow u v J a b t σ)^2) ((continuous_flow t).pow 2)
  obtain ⟨h1,h2⟩ := continuous_curvature_parts (N := N) (u := u) (v := v) (J := J) (h := h) hab t
  rw [curvature, ← hb1, ← hb2, ← LayerBridge.Capacity.mean_sub _ h1 h2 hH]
  exact congrArg _ (funext fun σ => localCurvature_field hab t σ)

theorem spun_eq_mean (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (hU : Visible hab U)
    (hc : Continuous U) (t : E → ℝ) : spun a b u v J (energy a u v J h U) t =
      mean (energy a u v J h U) (localRatio a b u v J h t) * partition (energy a u v J h U) := by
  have h1 := integral_twist (u := u) (v := v) hab hJ hh hU hc t (F := fun _ => 1)
    continuous_const fun _ _ => rfl
  simp only [mul_one] at h1
  have hp : 0 < partition (energy a u v J h U) :=
    LeeYang.partition_pos (FixedCenter.Large.Plane.continuous_energy hc)
  rw [spun, h1, mean, div_mul_cancel₀ _ hp.ne']
  simp only [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- The rotated integral exceeds the partition function by at least the curvature. -/
theorem curvature_le_spun (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hU : Visible hab U) (hc : Continuous U) (t : E → ℝ) :
    partition (energy a u v J h U) * (1 + curvature u v J a b (energy a u v J h U) t / 2) ≤
      spun a b u v J (energy a u v J h U) t := by
  let H := energy a u v J h U
  have hH : Continuous H := FixedCenter.Large.Plane.continuous_energy hc
  obtain ⟨h1,h2⟩ := continuous_curvature_parts (N := N) (u := u) (v := v) (J := J) (h := h) hab t
  have hl : Continuous (localCurvature (N := N) (I := I) a b u v J h t) :=
    (h1.sub h2).congr fun σ => (localCurvature_field hab t σ).symm
  have hm : 1 + mean H (localCurvature a b u v J h t) / 2 ≤ mean H (localRatio a b u v J h t) := by
    have h3 := LayerBridge.Capacity.mean_mono hH
      (F := fun σ => 1 + 1/2 * localCurvature a b u v J h t σ) (G := localRatio a b u v J h t)
      (continuous_const.add (continuous_const.mul hl)) (continuous_localRatio t) fun σ => by
        refine le_trans ?_ (exp_localCurvature_le hJ hh t σ)
        have := Real.add_one_le_exp (localCurvature a b u v J h t σ / 2)
        linarith
    have h4 := LayerBridge.Capacity.mean_add H (F := fun _ => 1)
      (G := fun σ => 1/2 * localCurvature a b u v J h t σ) continuous_const
        (continuous_const.mul hl) hH
    rw [h4, LayerBridge.Capacity.mean_const hH, LayerBridge.Capacity.mean_const_mul] at h3
    linarith
  rw [spun_eq_mean hab hJ hh hU hc, mul_comm, ← mean_curvature_field hab hU hc]
  exact mul_le_mul_of_nonneg_right hm (LeeYang.partition_pos hH).le

theorem curvature_smul (H : (I → Spin N) → ℝ) (r : ℝ) (t : E → ℝ) :
    curvature u v J a b H (fun e => r * t e) = r ^ 2 * curvature u v J a b H t := by
  have h1 : cost (N := N) (I := I) u v J a b (fun e => r * t e) = fun σ =>
      r ^ 2 * cost u v J a b t σ := by
    funext σ
    simp only [cost, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h2 : (fun σ : I → Spin N => flow u v J a b (fun e => r * t e) σ ^ 2) = fun σ =>
      r ^ 2 * flow u v J a b t σ ^ 2 := by
    funext σ
    rw [← mul_pow, flow, flow, Finset.mul_sum]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ => by ring)
  rw [curvature, curvature, h1, h2, LayerBridge.Capacity.mean_const_mul,
    LayerBridge.Capacity.mean_const_mul]
  ring

/-- The curvature is at most the total coupling of the table. -/
theorem curvature_le_cost {H : (I → Spin N) → ℝ} (hH : Continuous H) (hJ : ∀ e, 0 ≤ J e)
    (hab : a ≠ b) (t : E → ℝ) : curvature u v J a b H t ≤ ∑ e, J e * t e ^ 2 := by
  have h1 : mean H (cost u v J a b t) ≤ ∑ e, J e * t e ^ 2 := by
    refine (LayerBridge.Capacity.mean_mono hH (continuous_cost t) continuous_const fun σ => ?_).trans_eq
      (LayerBridge.Capacity.mean_const hH _)
    refine Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (mul_nonneg (hJ e) (sq_nonneg _)) ?_
    have hr (s : Spin N) : s.val a ^ 2 + s.val b ^ 2 ≤ 1 := by
      rw [← radius_sq hab]
      exact pow_le_one₀ (radius_nonneg s) (radius_le_one s)
    rw [contact]
    nlinarith [hr (σ (u e)), hr (σ (v e)), sq_nonneg ((σ (u e)).val a - (σ (v e)).val a),
      sq_nonneg ((σ (u e)).val b - (σ (v e)).val b)]
  have h2 : 0 ≤ mean H (fun σ => (flow u v J a b t σ)^2) :=
    (LayerBridge.Capacity.mean_const hH 0).symm.trans_le (LayerBridge.Capacity.mean_mono hH
      continuous_const ((continuous_flow t).pow 2) fun σ => sq_nonneg _)
  rw [curvature]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
