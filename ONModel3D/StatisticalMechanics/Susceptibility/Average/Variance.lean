module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Curvature
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Total variance after conditioning at fixed field in disorder/average.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open LeeYang (mean)
open FixedCenter.Large.Plane
open LayerBridge.Capacity (mean_sub mean_const_mul sq_mean_le)
open ExternalField.Decay (continuous_coord)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)

omit [Fintype V] in
theorem continuous_field (x : V) :
    Continuous fun σ => (conditional A hf σ).f x :=
  continuous_const.fun_mul ((continuous_radius A.i A.j).comp (continuous_apply x))

theorem continuous_total :
    Continuous fun σ => (conditional A hf σ).total :=
  continuous_finsetSum _ fun x _ => (continuous_field A hf x).fun_mul (continuous_moment A hf x 1)

theorem continuous_second :
    Continuous fun σ => (conditional A hf σ).second :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    ((continuous_field A hf x).fun_mul (continuous_field A hf y)).fun_mul (continuous_mixed A hf x y)

theorem continuous_loss :
    Continuous fun σ => (conditional A hf σ).loss :=
  ((continuous_total A hf).fun_pow 2).sub (continuous_second A hf)

theorem mean_total : mean (A.action f) (fun σ => (conditional A hf σ).total) = A.total f := by
  unfold Rotor.total Frame.total
  rw [mean_sum (Probe.continuous_action A f) (fun x =>
    (continuous_field A hf x).fun_mul (continuous_moment A hf x 1))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : mean (A.action f) (fun σ => radius A.i A.j (σ x) * (conditional A hf σ).moment x 1) =
      A.m f x := by
    simpa [Frame.m] using mean_moment A hf x 1
  change mean _ (fun σ => f x * radius A.i A.j (σ x) * (conditional A hf σ).moment x 1) = _
  simp only [mul_assoc, mean_const_mul, h]

theorem mean_mixed (x y : V) :
    mean (A.action f) (fun σ =>
      (conditional A hf σ).f x * (conditional A hf σ).f y * (conditional A hf σ).mixed x y) =
        f x * f y * (A.m f x * A.m f y - A.defect f x y) := by
  have h : mean (A.action f) (fun σ =>
      radius A.i A.j (σ x) * radius A.i A.j (σ y) * (conditional A hf σ).mixed x y) =
        mean (A.action f) (Probe.charge A.i A.j [x,y]) := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Rotor.mixed] using mean_conditional A hf [x,y]
  have he (σ : V → Spin N) : Probe.charge A.i A.j [x,y] σ =
      (σ x).val A.i * (σ y).val A.i - (σ x).val A.j * (σ y).val A.j := by
    simp [Probe.charge, Complex.mul_re]
  have hc (c : Fin N) := (continuous_coord x c).fun_mul (continuous_coord y c)
  have eq (σ : V → Spin N) :
      (conditional A hf σ).f x * (conditional A hf σ).f y * (conditional A hf σ).mixed x y =
        f x * f y * (radius A.i A.j (σ x) * radius A.i A.j (σ y) * (conditional A hf σ).mixed x y) := by
    change f x * radius A.i A.j (σ x) * (f y * radius A.i A.j (σ y)) * _ = _
    ring
  simp only [eq, mean_const_mul, h, funext he, mean_sub _ (hc A.i) (hc A.j)
    (Probe.continuous_action A f), Frame.defect, Frame.T]
  ring

theorem mean_second :
    mean (A.action f) (fun σ => (conditional A hf σ).second) = A.total f ^ 2 - A.delta f := by
  have hH := Probe.continuous_action A f
  have h (x y : V) := ((continuous_field A hf x).fun_mul
    (continuous_field A hf y)).fun_mul (continuous_mixed A hf x y)
  unfold Rotor.second Frame.total Frame.delta
  rw [mean_sum hH (fun x => continuous_finsetSum Finset.univ fun y _ => h x y), sq,
    Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mean_sum hH (h x), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mean_mixed]
  ring

/-- The variance of the conditional field reading has a favorable sign. -/
theorem variance : A.delta f ≤ mean (A.action f) (fun σ => (conditional A hf σ).loss) := by
  have h := sq_mean_le (Probe.continuous_action A f) (continuous_total A hf)
  rw [mean_total] at h
  unfold Rotor.loss
  rw [mean_sub _ ((continuous_total A hf).fun_pow 2) (continuous_second A hf)
    (Probe.continuous_action A f), mean_second]
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
