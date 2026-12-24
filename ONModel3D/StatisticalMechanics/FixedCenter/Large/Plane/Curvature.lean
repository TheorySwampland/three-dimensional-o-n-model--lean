module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ratio
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-! The mean of the conditional second derivative is the curvature of the whole
law, because the current in a plane without field has zero conditional mean.
Convexity of the exponential gives the lower bound for the gain,
continuity/density-energy.md, lines 122–140. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {U : (I → Spin N) → ℝ}

omit [Fintype I] in
theorem continuous_cost (t : E → ℝ) : Continuous (cost (N := N) u v J a b t) := by
  have hv (i : I) (k : Fin N) : Continuous (fun σ : I → Spin N => (σ i).val k) := continuous_bias i k
  have hc (i k : I) : Continuous (fun σ : I → Spin N => contact a b (σ i) (σ k)) :=
    ((hv i a).mul (hv k a)).add ((hv i b).mul (hv k b))
  exact continuous_finsetSum _ fun e _ => continuous_const.mul (hc _ _)

omit [Fintype I] in
theorem continuous_flow (t : E → ℝ) : Continuous (flow (N := N) u v J a b t) := by
  have hv (i : I) (k : Fin N) : Continuous (fun σ : I → Spin N => (σ i).val k) := continuous_bias i k
  have hc (i k : I) : Continuous (fun σ : I → Spin N => wedge a b (σ i) (σ k)) :=
    ((hv i a).mul (hv k b)).sub ((hv i b).mul (hv k a))
  exact continuous_finsetSum _ fun e _ => continuous_const.mul (hc _ _)

theorem localCurvature_eq (hab : a ≠ b) (t : E → ℝ) (σ : I → Spin N) :
    localCurvature a b u v J 0 t σ =
      bracket a b u v J 0 σ (fun x => cost u v J a b t (place hab σ x)) -
        bracket a b u v J 0 σ (fun x => (flow u v J a b t (place hab σ x))^2) := by
  rw [localCurvature, tableCurvature]
  refine congrArg₂ (· - ·) (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
    (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
  · rw [cost, Fintype.sum_sum_type]
    simp only [contact_place, coupling, Sum.elim_inl, Sum.elim_inr, charge_edge, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun e _ => by ring
  · rw [flow, Fintype.sum_sum_type, ← neg_sq (∑ e, J e * t e * _)]
    simp only [wedge_place, coupling, Sum.elim_inl, Sum.elim_inr, charge_edge, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ => by ring)

theorem continuous_cost_bracket (hab : a ≠ b) (t : E → ℝ) :
    Continuous (fun σ : I → Spin N =>
      bracket a b u v J 0 σ (fun x => cost u v J a b t (place hab σ x))) :=
  continuous_bracket (F := fun σ x => cost u v J a b t (place hab σ x))
    ((continuous_cost t).comp (continuous_place hab))

theorem continuous_flow_bracket (hab : a ≠ b) (t : E → ℝ) :
    Continuous (fun σ : I → Spin N =>
      bracket a b u v J 0 σ (fun x => (flow u v J a b t (place hab σ x))^2)) :=
  continuous_bracket (F := fun σ x => (flow u v J a b t (place hab σ x))^2)
    (((continuous_flow t).comp (continuous_place hab)).pow 2)

theorem continuous_localCurvature (hab : a ≠ b) (t : E → ℝ) :
    Continuous (localCurvature (N := N) (I := I) a b u v J 0 t) :=
  ((continuous_cost_bracket hab t).sub (continuous_flow_bracket hab t)).congr
    fun σ => (localCurvature_eq hab t σ).symm

/-- The conditional curvatures average to the curvature of the law. -/
theorem mean_localCurvature (hab : a ≠ b) (hU : Visible hab U) (hc : Continuous U) (t : E → ℝ) :
    mean (energy a u v J 0 U) (localCurvature a b u v J 0 t) =
      curvature u v J a b (energy a u v J 0 U) t := by
  have hH : Continuous (energy a u v J 0 U) := continuous_energy hc
  have hb1 := mean_bracket (u := u) (v := v) (J := J) (h := 0) hab hU hc
    (F := cost u v J a b t) (continuous_cost t)
  have hb2 := mean_bracket (u := u) (v := v) (J := J) (h := 0) hab hU hc
    (F := fun σ => (flow u v J a b t σ)^2) ((continuous_flow t).pow 2)
  rw [curvature, ← hb1, ← hb2, ← LayerBridge.Capacity.mean_sub _
    (continuous_cost_bracket hab t) (continuous_flow_bracket hab t) hH]
  exact congrArg _ (funext fun σ => localCurvature_eq hab t σ)

theorem exp_mean_le {H F : (I → Spin N) → ℝ} (hH : Continuous H) (hF : Continuous F) :
    Real.exp (mean H F) ≤ mean H (fun σ => Real.exp (F σ)) := by
  let m := mean H F
  have hl : Continuous (fun σ => Real.exp m * (F σ - m + 1)) :=
    continuous_const.mul ((hF.sub continuous_const).add continuous_const)
  have h := LayerBridge.Capacity.mean_mono hH hl hF.rexp fun σ => by
    calc
      _ ≤ Real.exp m * Real.exp (F σ - m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (F σ) := by
        rw [← Real.exp_add]
        exact congrArg _ (by ring)
  refine le_trans (le_of_eq ?_) h
  have hs : Continuous (fun σ => F σ - m) := hF.sub continuous_const
  rw [LayerBridge.Capacity.mean_const_mul, LayerBridge.Capacity.mean_add H hs
    (continuous_const (y := (1:ℝ))) hH, LayerBridge.Capacity.mean_sub H hF
      (continuous_const (y := m)) hH, LayerBridge.Capacity.mean_const hH,
        LayerBridge.Capacity.mean_const hH, sub_self, zero_add, mul_one]

variable {L : Type} [Fintype L] (P : Family N L)

theorem mean_sum {H : (I → Spin N) → ℝ} (hH : Continuous H) {F : L → (I → Spin N) → ℝ}
    (hF : ∀ l, Continuous (F l)) : mean H (fun σ => ∑ l, F l σ) = ∑ l, mean H (F l) := by
  classical
  have h (S : Finset L) : mean H (fun σ => ∑ l ∈ S, F l σ) = ∑ l ∈ S, mean H (F l) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact LayerBridge.Capacity.mean_const hH 0
    | @insert l S hl ih =>
      simp only [Finset.sum_insert hl]
      rw [LayerBridge.Capacity.mean_add _ (hF l) (continuous_finsetSum _ fun l _ => hF l) hH, ih]
  exact h Finset.univ

/-- The logarithm of the ratio is at least half of the sum of the curvatures. -/
theorem sum_curvature_le_log (hJ : ∀ e, 0 ≤ J e) (hU : Outside P U) (hc : Continuous U)
    (t : L → E → ℝ) (c : Fin N) :
    (∑ l, curvature u v J (P.first l) (P.second l) (energy c u v J 0 U) (t l)) / 2 ≤
      Real.log (familyRatio P u v J (energy c u v J 0 U) t) := by
  let H := energy c u v J 0 U
  have hH : Continuous H := continuous_energy hc
  let K (l : L) (σ : I → Spin N) := localCurvature (P.first l) (P.second l) u v J 0 (t l) σ / 2
  have hK (l : L) : Continuous (K l) := (continuous_localCurvature (P.ne l) (t l)).div_const 2
  have hm (l : L) : mean H (K l) =
      curvature u v J (P.first l) (P.second l) H (t l) / 2 := by
    have h := mean_localCurvature (u := u) (v := v) (J := J) (P.ne l) (hU l) hc (t l)
    have he : energy (P.first l) u v J 0 U = H := funext fun σ => energy_zero_field _ _ σ
    rw [he] at h
    have hk : K l = fun σ => (1/2 : ℝ) * localCurvature (P.first l) (P.second l) u v J 0 (t l) σ :=
      funext fun σ => by unfold K; ring
    rw [hk, LayerBridge.Capacity.mean_const_mul, h]
    ring
  have h0 : 0 < familyRatio P u v J H t := zero_lt_one.trans_le (one_le_familyRatio P hJ hU hc t c)
  refine (Real.le_log_iff_exp_le h0).mpr ?_
  rw [Finset.sum_div, ← Finset.sum_congr rfl fun l _ => hm l, ← mean_sum hH hK]
  refine (exp_mean_le hH (continuous_finsetSum _ fun l _ => hK l)).trans ?_
  rw [familyRatio_eq P hJ hU hc]
  refine LayerBridge.Capacity.mean_mono hH (continuous_finsetSum _ fun l _ => hK l).rexp
    (continuous_product P t _) fun σ => ?_
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    fun l _ => exp_localCurvature_le hJ (fun _ => le_rfl) (t l) σ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
