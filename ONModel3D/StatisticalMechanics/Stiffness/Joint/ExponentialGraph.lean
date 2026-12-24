module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Field
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase

/-! Exponential moments of currents on a finite graph. A phase shift across the
edges does not increase the partition function of the angles in one internal plane
at fixed coordinates outside the plane. The shifted energy contains the current with
the sine of the phase, so a finite sum of currents has the exponential moments of a
Gaussian variable, continuity/ordered-current.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open MeasureTheory LeeYang PhaseDiagram
open FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {U : (I → Spin N) → ℝ}

/-- The change of the exchange energy when the phase across each edge is shifted. -/
def shifted (a b : Fin N) (u v : E → I) (J : E → ℝ) (w : E → Circle) (σ : I → Spin N) : ℝ :=
  ∑ e, J e * ((XY.re (w e) - 1) * contact a b (σ (u e)) (σ (v e)) +
    XY.im (w e) * wedge a b (σ (u e)) (σ (v e)))

omit [Fintype I] in
theorem continuous_shifted (w : E → Circle) : Continuous (shifted (N := N) a b u v J w) := by
  have hv (i : I) (k : Fin N) : Continuous (fun σ : I → Spin N => (σ i).val k) := continuous_bias i k
  refine continuous_finsetSum _ fun e _ => continuous_const.mul ?_
  exact (continuous_const.mul (((hv _ _).mul (hv _ _)).add ((hv _ _).mul (hv _ _)))).add
    (continuous_const.mul (((hv _ _).mul (hv _ _)).sub ((hv _ _).mul (hv _ _))))

theorem exp_shifted_place (hab : a ≠ b) (w : E → Circle) (σ : I → Spin N) (x : I → Circle) :
    Real.exp (shifted a b u v J w (place hab σ x)) *
        XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x =
      XY.angleWeight (charge u v) (coupling a b u v J h σ) (Sum.elim w 1) x := by
  rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add]
  refine congrArg Real.exp ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, shifted, ← add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) rfl
  simp only [contact_place, wedge_place, coupling, Sum.elim_inl, charge_edge, Pi.one_apply, mul_one]
  have hr : XY.re (x (u e) / x (v e) * w e) = XY.re (x (u e) / x (v e)) * XY.re (w e) -
      XY.im (x (u e) / x (v e)) * XY.im (w e) := by
    simp only [XY.re, XY.im, Circle.coe_mul, Complex.mul_re]
  rw [hr]
  ring

/-- The conditional mean of the shifted weight is at most one. -/
theorem bracket_shifted_le (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (w : E → Circle) (σ : I → Spin N) :
    bracket a b u v J h σ (fun x => Real.exp (shifted a b u v J w (place hab σ x))) ≤ 1 := by
  rw [bracket, XY.angleAverage, div_le_one (XY.partition_pos _ _ _)]
  simp only [exp_shifted_place]
  exact LayerBridge.Twist.partition_le (charge u v) (coupling_nonneg u v hJ hh σ) _

theorem mean_shifted_field_le (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hU : Visible hab U) (hc : Continuous U) (w : E → Circle) :
    mean (Plane.energy a u v J h U) (fun σ => Real.exp (shifted a b u v J w σ)) ≤ 1 := by
  have hH : Continuous (Plane.energy a u v J h U) := continuous_energy hc
  have hF : Continuous fun σ : I → Spin N => Real.exp (shifted a b u v J w σ) :=
    (continuous_shifted w).rexp
  rw [← mean_bracket (u := u) (v := v) (J := J) (h := h) hab hU hc hF]
  have k : Continuous fun σ : I → Spin N => bracket a b u v J h σ
      (fun x => Real.exp (shifted a b u v J w (place hab σ x))) :=
    continuous_bracket (F := fun σ x => Real.exp (shifted a b u v J w (place hab σ x)))
      (hF.comp (continuous_place hab))
  exact LayerBridge.Capacity.mean_le hH k fun σ => bracket_shifted_le hab hJ hh w σ

omit [Fintype I] in
theorem shifted_swap (w : E → Circle) :
    shifted (N := N) a b u v J w = shifted b a u v J w⁻¹ := by
  funext σ
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : XY.re (w⁻¹ e) = XY.re (w e) := by
    simp only [Pi.inv_apply, XY.re, Circle.coe_inv_eq_conj, Complex.conj_re]
  have h2 : XY.im (w⁻¹ e) = -XY.im (w e) := by
    simp only [Pi.inv_apply, XY.im, Circle.coe_inv_eq_conj, Complex.conj_im]
  rw [h1, h2]
  simp only [contact, wedge]
  ring

/-- A field along any coordinate axis is allowed. -/
theorem mean_shifted_axis_le (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (e : Fin N) {s : ℝ} (hs : 0 ≤ s)
    (w : E → Circle) : mean (fun σ => LayerBridge.Capacity.exchange u v J σ + s * ∑ i, (σ i).val e)
      (fun σ => Real.exp (shifted a b u v J w σ)) ≤ 1 := by
  have hp (c : Fin N) : (fun σ : I → Spin N => LayerBridge.Capacity.exchange u v J σ +
      s * ∑ i, (σ i).val c) = Plane.energy c u v J (fun _ => s) (fun _ => 0) := by
    funext σ
    simp only [Plane.energy, projection, add_zero, Finset.mul_sum]
  by_cases ha : e = a
  · subst ha
    rw [hp]
    exact mean_shifted_field_le hab hJ (fun _ => hs) (fun _ _ => rfl) continuous_const w
  by_cases hb : e = b
  · subst hb
    rw [hp, shifted_swap]
    exact mean_shifted_field_le hab.symm hJ (fun _ => hs) (fun _ _ => rfl) continuous_const _
  have hE : (fun σ : I → Spin N => LayerBridge.Capacity.exchange u v J σ + s * ∑ i, (σ i).val e) =
      Plane.energy a u v J 0 (fun σ => s * ∑ i, (σ i).val e) := by
    funext σ
    simp [Plane.energy, projection]
  rw [hE]
  refine mean_shifted_field_le hab hJ (fun _ => le_rfl) (fun σ x => ?_) ?_ w
  · simp only [place_other hab σ x _ e ha hb]
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj e).continuous.comp (continuous_subtypeVal.comp (continuous_apply i)))

theorem contact_le_one (hab : a ≠ b) (s t : Spin N) : contact a b s t ≤ 1 := by
  have h (s : Spin N) : (s.val a)^2 + (s.val b)^2 ≤ 1 := by
    rw [← radius_sq hab]
    exact pow_le_one₀ (radius_nonneg s) (radius_le_one s)
  rw [contact]
  nlinarith [h s, h t, sq_nonneg (s.val a - t.val a), sq_nonneg (s.val b - t.val b)]

/-- The point of the circle with nonnegative real part and imaginary part `t`. -/
def phasePoint (t : ℝ) (ht : |t| ≤ 1) : Circle :=
  ⟨⟨Real.sqrt (1 - t^2), t⟩, by
    have h : 0 ≤ 1 - t^2 := by
      have := (sq_le_one_iff_abs_le_one t).mpr ht
      linarith
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt h]
    simp [← sq]⟩

theorem one_sub_sqrt_le (t : ℝ) (ht : |t| ≤ 1) : 1 - t^2 ≤ Real.sqrt (1 - t^2) := by
  have h1 : t^2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr ht
  have h2 : 0 ≤ 1 - t^2 := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg t]

/-- A finite sum of currents has a Gaussian exponential moment for tables bounded by one. -/
theorem mean_exp_flow_le (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (e : Fin N) {s : ℝ} (hs : 0 ≤ s)
    {t : E → ℝ} (ht : ∀ e, |t e| ≤ 1) :
    mean (fun σ => LayerBridge.Capacity.exchange u v J σ + s * ∑ i, (σ i).val e)
      (fun σ => Real.exp (flow u v J a b t σ)) ≤ Real.exp (∑ e, J e * t e ^ 2) := by
  have hH : Continuous fun σ : I → Spin N =>
      LayerBridge.Capacity.exchange u v J σ + s * ∑ i, (σ i).val e :=
    (continuous_exchange u v J).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_bias i e))
  let w (e : E) : Circle := phasePoint (t e) (ht e)
  have h := mean_shifted_axis_le (u := u) (v := v) hab hJ e hs w
  have hle (σ : I → Spin N) : Real.exp (flow u v J a b t σ) ≤
      Real.exp (∑ e, J e * t e ^ 2) * Real.exp (shifted a b u v J w σ) := by
    rw [← Real.exp_add, flow, shifted, ← Finset.sum_add_distrib]
    refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun e _ => ?_)
    have h1 : XY.re (w e) = Real.sqrt (1 - t e ^ 2) := rfl
    have h2 : XY.im (w e) = t e := rfl
    have h3 := one_sub_sqrt_le (t e) (ht e)
    have h4 : Real.sqrt (1 - t e ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [sq_nonneg (t e)])
    have h5 := contact_le_one hab (σ (u e)) (σ (v e))
    have h6 : 0 ≤ t e ^ 2 + (Real.sqrt (1 - t e ^ 2) - 1) * contact a b (σ (u e)) (σ (v e)) := by
      nlinarith
    rw [h1, h2]
    have h7 := mul_nonneg (hJ e) h6
    linarith
  refine (LayerBridge.Capacity.mean_mono hH (continuous_flow t).rexp
    (G := fun σ => Real.exp (∑ e, J e * t e ^ 2) * Real.exp (shifted a b u v J w σ))
    (continuous_const.mul (continuous_shifted w).rexp) hle).trans ?_
  rw [LayerBridge.Capacity.mean_const_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
