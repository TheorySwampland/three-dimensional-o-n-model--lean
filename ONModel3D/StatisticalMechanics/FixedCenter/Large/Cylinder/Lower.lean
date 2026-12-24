module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Tilt
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Curvature
import Mathlib.Tactic.Ring

/-! The quadratic lower bound for an imaginary rotation in a plane which
contains a nonnegative field, continuity/density-energy.md, lines 122–140.
The field enters the conditional law of the angles and is not rotated -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}


private theorem local_eq (hab : a ≠ b) (t : E → ℝ) (σ : I → Spin N) :
    Plane.localCurvature a b u v J h t σ =
      Plane.bracket a b u v J h σ (fun x => cost u v J a b t (Plane.place hab σ x)) -
        Plane.bracket a b u v J h σ (fun x => (flow u v J a b t (Plane.place hab σ x))^2) := by
  rw [Plane.localCurvature, Plane.tableCurvature]
  refine congrArg₂ (· - ·) (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
    (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
  · rw [cost, Fintype.sum_sum_type]
    simp only [Plane.contact_place, Plane.coupling, Sum.elim_inl, Sum.elim_inr, Plane.charge_edge,
      Pi.zero_apply, zero_pow two_ne_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun e _ => by ring
  · rw [flow, Fintype.sum_sum_type, ← neg_sq (∑ e, J e * t e * _)]
    simp only [Plane.wedge_place, Plane.coupling, Sum.elim_inl, Sum.elim_inr, Plane.charge_edge,
      Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      ← Finset.sum_neg_distrib]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ => by ring)

theorem quadraticLower (hab : a ≠ b) : QuadraticLower N a b := by
  intro I E _ _ u v J h t hJ hh
  let U : (I → Spin N) → ℝ := fun _ => 0
  have hU : Plane.Visible hab U := fun _ _ => rfl
  have hc : Continuous U := continuous_const
  have hE : (fun σ => exchange u v J σ + projection h a σ) = Plane.energy a u v J h U := by
    funext σ
    simp [Plane.energy, U]
  rw [hE]
  let H := Plane.energy a u v J h U
  have hH : Continuous H := Plane.continuous_energy hc
  have c1 : Continuous fun σ : I → Spin N =>
      Plane.bracket a b u v J h σ (fun x => cost u v J a b t (Plane.place hab σ x)) :=
    Plane.continuous_bracket (F := fun σ x => cost u v J a b t (Plane.place hab σ x))
      ((Plane.continuous_cost t).comp (Plane.continuous_place hab))
  have c2 : Continuous fun σ : I → Spin N =>
      Plane.bracket a b u v J h σ (fun x => (flow u v J a b t (Plane.place hab σ x))^2) :=
    Plane.continuous_bracket (F := fun σ x => (flow u v J a b t (Plane.place hab σ x))^2)
      (((Plane.continuous_flow t).comp (Plane.continuous_place hab)).pow 2)
  let K := Plane.localCurvature (N := N) (I := I) a b u v J h t
  have hK : Continuous K := (c1.sub c2).congr fun σ => (local_eq hab t σ).symm
  have hm : mean H K = curvature u v J a b H t := by
    have hb1 := Plane.mean_bracket (u := u) (v := v) (J := J) (h := h) hab hU hc
      (F := cost u v J a b t) (Plane.continuous_cost t)
    have hb2 := Plane.mean_bracket (u := u) (v := v) (J := J) (h := h) hab hU hc
      (F := fun σ => (flow u v J a b t σ)^2) ((Plane.continuous_flow t).pow 2)
    rw [curvature, ← hb1, ← hb2, ← LayerBridge.Capacity.mean_sub _ c1 c2 hH]
    exact congrArg _ (funext fun σ => local_eq hab t σ)
  have hr : ratio u v J a b H t = mean H (Plane.localRatio a b u v J h t) := by
    have hi := Plane.integral_twist (u := u) (v := v) hab hJ hh hU hc t
      (F := fun _ => 1) continuous_const fun _ _ => rfl
    simp only [mul_one] at hi
    rw [ratio, hi, mean]
    refine congrArg (· / partition _) ?_
    simp only [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hR : Continuous (Plane.localRatio (N := N) (I := I) a b u v J h t) :=
    Plane.continuous_localRatio t
  have h1 : Real.exp (mean H fun σ => (1/2 : ℝ) * K σ) ≤ ratio u v J a b H t := by
    rw [hr]
    refine (Plane.exp_mean_le hH (continuous_const.mul hK)).trans
      (LayerBridge.Capacity.mean_mono hH (continuous_const.mul hK).rexp hR fun σ => ?_)
    have h2 := Plane.exp_localCurvature_le (a := a) (b := b) (u := u) (v := v) hJ hh t σ
    rwa [show Plane.localCurvature a b u v J h t σ / 2 = (1/2 : ℝ) * K σ by
      unfold K
      ring] at h2
  rw [LayerBridge.Capacity.mean_const_mul, hm] at h1
  rw [gain, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)]
  rwa [show curvature u v J a b H t / 2 = (1/2 : ℝ) * curvature u v J a b H t by ring]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
