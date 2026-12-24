module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Table
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Neutral
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bracket
import Mathlib.Tactic.Ring

/-! Integrate the imaginary rotation of one plane at fixed coordinates outside
the plane. The conditional ratio depends only on the radii in this plane,
continuity/density-energy.md, lines 122–140 and center/angle.md, lines 54–66. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {U : (I → Spin N) → ℝ}

omit [Fintype I] [Fintype E] in
theorem contact_place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i k : I) :
    contact a b (place hab σ x i) (place hab σ x k) =
      radius a b (σ i) * radius a b (σ k) * XY.re (x i / x k) := by
  rw [contact, place_first, place_first, place_second, place_second, XY.real_div]
  ring

omit [Fintype I] [Fintype E] in
theorem wedge_place (hab : a ≠ b) (σ : I → Spin N) (x : I → Circle) (i k : I) :
    wedge a b (place hab σ x i) (place hab σ x k) =
      -(radius a b (σ i) * radius a b (σ k) * XY.im (x i / x k)) := by
  rw [wedge, place_first, place_first, place_second, place_second, div_eq_mul_inv]
  simp only [XY.re, XY.im, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

variable (a b u v J h) in
/-- The conditional ratio of the twisted and the ordinary integral over the angles. -/
def localRatio (t : E → ℝ) (σ : I → Spin N) : ℝ :=
  (tablePartition (charge u v) (coupling a b u v J h σ) (Sum.elim t 0)).re /
    XY.partition (charge u v) (coupling a b u v J h σ) 1

variable (a b u v J h) in
/-- The conditional second derivative at the zero table. -/
def localCurvature (t : E → ℝ) (σ : I → Spin N) : ℝ :=
  tableCurvature (charge u v) (coupling a b u v J h σ) (Sum.elim t 0)

theorem localRatio_congr (t : E → ℝ) {σ τ : I → Spin N}
    (hr : ∀ i, radius a b (σ i) = radius a b (τ i)) :
    localRatio a b u v J h t σ = localRatio a b u v J h t τ := by
  have hc : coupling a b u v J h σ = coupling a b u v J h τ := by
    funext k
    cases k <;> simp [coupling, hr]
  rw [localRatio, localRatio, hc]

theorem one_le_localRatio (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (t : E → ℝ) (σ : I → Spin N) :
    1 ≤ localRatio a b u v J h t σ :=
  (one_le_div (XY.partition_pos _ _ _)).mpr
    (partition_le_table _ (coupling_nonneg u v hJ hh σ) _)

theorem localRatio_neg (t : E → ℝ) (σ : I → Spin N) :
    localRatio a b u v J h (-t) σ = localRatio a b u v J h t σ := by
  have he : (Sum.elim (-t) 0 : E ⊕ I → ℝ) = -Sum.elim t 0 := by
    funext k
    cases k <;> simp
  rw [localRatio, he, tablePartition_neg, localRatio]

theorem localRatio_midpoint (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (s t : E → ℝ)
    (σ : I → Spin N) :
    localRatio a b u v J h (fun e => (s e + t e) / 2) σ ^ 2 ≤
      localRatio a b u v J h s σ * localRatio a b u v J h t σ := by
  have hc := (tablePartition_convex (charge u v)
    (coupling_nonneg (a := a) (b := b) u v hJ hh σ) (Sum.elim s 0) (Sum.elim t 0)).2.2
  have he : (fun k => ((Sum.elim s 0 : E ⊕ I → ℝ) k + (Sum.elim t 0 : E ⊕ I → ℝ) k) / 2) =
      Sum.elim (fun e => (s e + t e) / 2) 0 := by
    funext k
    cases k <;> simp
  rw [he] at hc
  have hp := XY.partition_pos (charge u v) (coupling a b u v J h σ) 1
  rw [localRatio, localRatio, localRatio, div_pow, div_mul_div_comm, ← sq (XY.partition _ _ _)]
  exact div_le_div_of_nonneg_right hc (sq_nonneg _)

theorem localRatio_double (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (t : E → ℝ) (σ : I → Spin N) :
    localRatio a b u v J h t σ ^ 4 ≤ localRatio a b u v J h (fun e => 2 * t e) σ := by
  have hc := tablePartition_double (charge u v)
    (coupling_nonneg (a := a) (b := b) u v hJ hh σ) (Sum.elim t 0)
  have he : (fun k => 2 * (Sum.elim t 0 : E ⊕ I → ℝ) k) = Sum.elim (fun e => 2 * t e) 0 := by
    funext k
    cases k <;> simp
  rw [he] at hc
  have hp := XY.partition_pos (charge u v) (coupling a b u v J h σ) 1
  rw [localRatio, localRatio, div_pow, div_le_div_iff₀ (pow_pos hp 4) hp]
  calc
    _ ≤ (XY.partition (charge u v) (coupling a b u v J h σ) 1 ^ 3 *
        (tablePartition (charge u v) (coupling a b u v J h σ)
          (Sum.elim (fun e => 2 * t e) 0)).re) *
            XY.partition (charge u v) (coupling a b u v J h σ) 1 :=
      mul_le_mul_of_nonneg_right hc hp.le
    _ = _ := by ring

theorem localCurvature_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (t : E → ℝ)
    (σ : I → Spin N) : 0 ≤ localCurvature a b u v J h t σ :=
  tableCurvature_nonneg _ (coupling_nonneg u v hJ hh σ) _

theorem exp_localCurvature_le (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (t : E → ℝ)
    (σ : I → Spin N) :
    Real.exp (localCurvature a b u v J h t σ / 2) ≤ localRatio a b u v J h t σ := by
  refine (Real.le_log_iff_exp_le (zero_lt_one.trans_le (one_le_localRatio hJ hh t σ))).mp ?_
  exact half_curvature_le _ (coupling_nonneg u v hJ hh σ) _

/-- The twisted weight on the circle. -/
theorem exp_twist_place (hab : a ≠ b) (t : E → ℝ) (σ : I → Spin N) (x : I → Circle) :
    Complex.exp (twist u v J a b t (place hab σ x)) *
        (XY.angleWeight (charge u v) (coupling a b u v J h σ) 1 x : ℂ) =
      tableWeight (charge u v) (coupling a b u v J h σ) (Sum.elim t 0) x := by
  rw [XY.angleWeight, Complex.ofReal_exp, ← Complex.exp_add, tableWeight, twist,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg Complex.exp ?_
  simp only [contact_place, wedge_place, coupling, Sum.elim_inl, Sum.elim_inr, charge_edge,
    charge_site, Pi.one_apply, mul_one, shifted, Pi.zero_apply, Real.cosh_zero, Real.sinh_zero,
    zero_mul, one_mul, Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun e _ => ?_)
  push_cast
  ring

omit [Fintype I] in
theorem continuous_twist (t : E → ℝ) : Continuous (twist (N := N) u v J a b t) := by
  have hv (i : I) (k : Fin N) : Continuous (fun σ : I → Spin N => (σ i).val k) := continuous_bias i k
  refine (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun e _ =>
    continuous_const.mul (((hv _ _).mul (hv _ _)).add ((hv _ _).mul (hv _ _))))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun e _ =>
        continuous_const.mul (((hv _ _).mul (hv _ _)).sub ((hv _ _).mul (hv _ _))))))

theorem continuous_localRatio (t : E → ℝ) : Continuous (localRatio (N := N) a b u v J h t) := by
  let G (σ : I → Spin N) (x : I → Circle) :=
    tableWeight (charge u v) (coupling a b u v J h σ) (Sum.elim t 0) x
  have hG : Continuous (Function.uncurry G) := (continuous_finsetSum _ fun k _ =>
    (Complex.continuous_ofReal.comp ((continuous_coupling a b u v J h k).comp continuous_fst)).mul
      ((continuous_shifted (charge u v k)).comp (continuous_const.prodMk continuous_snd))).cexp
  have h1 : Continuous (fun σ => ∫ x, G σ x ∂XY.product I) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product I) hG isCompact_univ
  exact (Complex.continuous_re.comp h1).div (continuous_integral continuous_weight)
    fun _ => (XY.partition_pos _ _ _).ne'

/-- Replace the twist of one plane by its conditional ratio. -/
theorem integral_twist (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i)
    (hU : Visible hab U) (hc : Continuous U) (t : E → ℝ) {F : (I → Spin N) → ℂ}
    (hF : Continuous F) (hv : ∀ σ x, F (place hab σ x) = F σ) :
    (∫ σ, Complex.exp (twist u v J a b t σ) * F σ *
        (Real.exp (energy a u v J h U σ) : ℂ) ∂prior I N) =
      ∫ σ, (localRatio a b u v J h t σ : ℂ) * F σ *
        (Real.exp (energy a u v J h U σ) : ℂ) ∂prior I N := by
  have hE : Continuous (fun σ : I → Spin N => (Real.exp (energy a u v J h U σ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_energy hc).rexp
  have k1 : Continuous (fun σ => Complex.exp (twist u v J a b t σ) * F σ *
      (Real.exp (energy a u v J h U σ) : ℂ)) := (((continuous_twist t).cexp).mul hF).mul hE
  have k2 : Continuous (fun σ => (localRatio a b u v J h t σ : ℂ) * F σ *
      (Real.exp (energy a u v J h U σ) : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_localRatio t)).mul hF).mul hE
  rw [integral_joined_complex hab k1, integral_joined_complex hab k2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  let σ := joined I hab (ω,1)
  have hj (x : I → Circle) : joined I hab (ω,x) = place hab σ x := (place_joined hab ω 1 x).symm
  let c : ℂ := (Real.exp (visibleExchange a b u v J σ + U σ) : ℂ)
  let A := coupling a b u v J h σ
  have hw (x : I → Circle) : (Real.exp (energy a u v J h U (place hab σ x)) : ℂ) =
      c * (XY.angleWeight (charge u v) A 1 x : ℂ) := by
    rw [exp_energy_place hab hU, Complex.ofReal_mul]
  have hr (x : I → Circle) : localRatio a b u v J h t (place hab σ x) =
      localRatio a b u v J h t σ := localRatio_congr t fun i => radius_place hab σ x i
  have h1 (x : I → Circle) : Complex.exp (twist u v J a b t (place hab σ x)) * F σ *
      (c * (XY.angleWeight (charge u v) A 1 x : ℂ)) =
        (F σ * c) * tableWeight (charge u v) A (Sum.elim t 0) x := by
    rw [← exp_twist_place hab t σ x]
    ring
  have h2 (x : I → Circle) : (localRatio a b u v J h t σ : ℂ) * F σ *
      (c * (XY.angleWeight (charge u v) A 1 x : ℂ)) =
        (F σ * c * (localRatio a b u v J h t σ : ℂ)) * (XY.angleWeight (charge u v) A 1 x : ℂ) := by
    ring
  simp only [hj, hv, hw, hr, h1, h2, integral_const_mul]
  have hp := XY.partition_pos (charge u v) A 1
  have hz : (∫ x, tableWeight (charge u v) A (Sum.elim t 0) x ∂XY.product I) =
      (localRatio a b u v J h t σ : ℂ) * (XY.partition (charge u v) A 1 : ℂ) := by
    rw [localRatio, ← Complex.ofReal_mul, div_mul_cancel₀ _ hp.ne']
    exact Complex.ext rfl (tablePartition_im _ (coupling_nonneg u v hJ hh σ) _)
  rw [hz, integral_complex_ofReal, ← XY.partition]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
