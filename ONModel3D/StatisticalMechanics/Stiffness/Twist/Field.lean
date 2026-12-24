module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Real twists of one internal plane do not increase a partition function
with a nonnegative field along a coordinate axis. At second order the mean
square of a finite sum of currents is at most the mean of its contact term.
The angles in the plane are averaged at fixed values of all other coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open MeasureTheory LeeYang PhaseDiagram
open FixedCenter.Large FixedCenter.Large.Plane
open FixedCenter.Large.Spectrum (Table push flow_push cost_push continuous_latticeFlow
  continuous_latticeCost)
open QuantumFieldTheory.SpinField.Critical.Activation

section Graph

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {U : (I → Spin N) → ℝ}

theorem localCurvature_field (hab : a ≠ b) (t : E → ℝ) (σ : I → Spin N) :
    localCurvature a b u v J h t σ =
      bracket a b u v J h σ (fun x => cost u v J a b t (place hab σ x)) -
        bracket a b u v J h σ (fun x => (flow u v J a b t (place hab σ x))^2) := by
  rw [localCurvature, tableCurvature]
  refine congrArg₂ (· - ·) (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
    (congrArg (XY.angleAverage _ _ _) (funext fun x => ?_))
  · rw [cost, Fintype.sum_sum_type]
    simp only [contact_place, coupling, Sum.elim_inl, Sum.elim_inr, charge_edge, Pi.zero_apply,
      zero_pow two_ne_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun e _ => by ring
  · rw [flow, Fintype.sum_sum_type, ← neg_sq (∑ e, J e * t e * _)]
    simp only [wedge_place, coupling, Sum.elim_inl, Sum.elim_inr, charge_edge, Pi.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ => by ring)

/-- The curvature is nonnegative with a nonnegative field along the first axis of the plane. -/
theorem curvature_field_nonneg (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hU : Visible hab U) (hc : Continuous U) (t : E → ℝ) :
    0 ≤ curvature u v J a b (energy a u v J h U) t := by
  have hH : Continuous (energy a u v J h U) := continuous_energy hc
  have k1 : Continuous fun σ : I → Spin N =>
      bracket a b u v J h σ (fun x => cost u v J a b t (place hab σ x)) :=
    continuous_bracket (F := fun σ x => cost u v J a b t (place hab σ x))
      ((continuous_cost t).comp (continuous_place hab))
  have k2 : Continuous fun σ : I → Spin N =>
      bracket a b u v J h σ (fun x => (flow u v J a b t (place hab σ x))^2) :=
    continuous_bracket (F := fun σ x => (flow u v J a b t (place hab σ x))^2)
      (((continuous_flow t).comp (continuous_place hab)).pow 2)
  have h1 := mean_bracket (u := u) (v := v) (J := J) (h := h) hab hU hc
    (F := cost u v J a b t) (continuous_cost t)
  have h2 := mean_bracket (u := u) (v := v) (J := J) (h := h) hab hU hc
    (F := fun σ => (flow u v J a b t σ)^2) ((continuous_flow t).pow 2)
  rw [curvature, ← h1, ← h2, ← LayerBridge.Capacity.mean_sub _ k1 k2 hH]
  refine (LayerBridge.Capacity.mean_const hH 0).symm.trans_le
    (LayerBridge.Capacity.mean_mono hH continuous_const (k1.sub k2) fun σ => ?_)
  rw [← localCurvature_field hab t σ]
  exact localCurvature_nonneg hJ hh t σ

omit [Fintype I] in
theorem curvature_swap [Fintype I] (H : (I → Spin N) → ℝ) (t : E → ℝ) :
    curvature u v J a b H t = curvature u v J b a H t := by
  have h1 : cost (N := N) u v J a b t = cost u v J b a t := by
    funext σ
    exact Finset.sum_congr rfl fun e _ => by simp only [contact, add_comm]
  have h2 (σ : I → Spin N) : (flow u v J a b t σ)^2 = (flow u v J b a t σ)^2 := by
    rw [← neg_sq, flow, flow, ← Finset.sum_neg_distrib]
    refine congrArg (· ^ 2) (Finset.sum_congr rfl fun e _ => ?_)
    simp only [wedge]
    ring
  simp only [curvature, h1, h2]

/-- A field along any coordinate axis is allowed. -/
theorem curvature_axis_nonneg (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (e : Fin N) {s : ℝ} (hs : 0 ≤ s)
    (t : E → ℝ) : 0 ≤ curvature u v J a b
      (fun σ => LayerBridge.Capacity.exchange u v J σ + s * ∑ i, (σ i).val e) t := by
  have hp (c : Fin N) : (fun σ : I → Spin N => LayerBridge.Capacity.exchange u v J σ +
      s * ∑ i, (σ i).val c) = energy c u v J (fun _ => s) (fun _ => 0) := by
    funext σ
    simp only [Plane.energy, projection, add_zero, Finset.mul_sum]
  by_cases ha : e = a
  · subst ha
    rw [hp]
    exact curvature_field_nonneg hab hJ (fun _ => hs) (fun _ _ => rfl) continuous_const t
  by_cases hb : e = b
  · subst hb
    rw [hp, curvature_swap]
    exact curvature_field_nonneg hab.symm hJ (fun _ => hs) (fun _ _ => rfl) continuous_const t
  have hE : (fun σ : I → Spin N => LayerBridge.Capacity.exchange u v J σ + s * ∑ i, (σ i).val e) =
      energy a u v J 0 (fun σ => s * ∑ i, (σ i).val e) := by
    funext σ
    simp [Plane.energy, projection]
  rw [hE]
  refine curvature_field_nonneg hab hJ (fun _ => le_rfl) (fun σ x => ?_) ?_ t
  · simp only [place_other hab σ x _ e ha hb]
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj e).continuous.comp (continuous_subtypeVal.comp (continuous_apply i)))

end Graph

section Torus

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {β s : ℝ} {i j e : Fin N}

theorem mean_field (β : ℝ) (p : Site →+ T) (e : Fin N) (s : ℝ) (F : (T → Spin N) → ℝ) :
    mean (fun σ => action β p σ + s * total e σ) F = ∫ η, F η ∂(fieldLaw β p e s).toMeasure := by
  have hz := torusPartition_pos N β p
  have h (F : (T → Spin N) → ℝ) : (∫ η, F η * Real.exp (s * total e η) ∂(torusLaw N β p).toMeasure) =
      (∫ σ, F σ * Real.exp (action β p σ + s * total e σ) ∂prior T N) / torusPartition N β p := by
    rw [integral_torusLaw]
    refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun σ => ?_))
    simp only [torusWeight, action, Real.exp_add]
    ring
  have h1 := h fun _ => 1
  simp only [one_mul] at h1
  rw [integral_fieldLaw, h, fieldFactor, h1, div_div_div_cancel_right₀ hz.ne', mean, partition]

/-- The comparison in a finite periodic law with an aligned field. -/
theorem field_variance_le (hβ : 0 ≤ β) (hij : i ≠ j) (hs : 0 ≤ s) {a : Table}
    (ha : Set.InjOn (fun e : Site × Fin 3 => (p e.1,e.2)) (a.support : Set (Site × Fin 3))) :
    (∫ σ, (latticeFlow β i j a σ)^2 ∂(fieldState β p e s).toMeasure) ≤
      ∫ σ, latticeCost β i j a σ ∂(fieldState β p e s).toMeasure := by
  have h := curvature_axis_nonneg (N := N) (I := T) (u := Prod.fst) (v := FixedCenter.Large.target p)
    (J := fun _ => β) hij (fun _ => hβ) e hs (push p a)
  rw [← action_eq β p] at h
  change 0 ≤ curvature _ _ _ i j (fun σ => action β p σ + s * total e σ) _ at h
  rw [curvature, mean_field, mean_field] at h
  simp only [flow_push, cost_push ha] at h
  rw [fieldState, integral_periodLaw _ _
      (F := fun σ => (latticeFlow β i j a σ)^2) ((continuous_latticeFlow a).pow 2),
    integral_periodLaw _ _ (continuous_latticeCost a)]
  exact sub_nonneg.mp h

end Torus

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
