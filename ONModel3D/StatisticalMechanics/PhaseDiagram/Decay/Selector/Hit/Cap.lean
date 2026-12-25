module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Newton
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Shell
import Mathlib.Tactic

/-! The energy of a function times a cutoff, and the energy cost of a radial cutoff at a
large or a small radius, plateau/hit.md, (1), the lower half of the capacity formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian divField contDiff_slope)
open Chain (cap)
open Far.Capacity (norm_fderiv_sq)

variable {φ η V : Space → ℝ}

/-- Integration by parts against a test function. -/
theorem integral_slope_mul (hV : ContDiff ℝ 2 V) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x, ∑ i, Newton.slope V i x * Newton.slope φ i x = -∫ x, laplacian V x * φ x := by
  have hs (i : Fin 3) : ContDiff ℝ 1 (Newton.slope V i) := contDiff_slope hV i
  have hss (i : Fin 3) : Continuous (Newton.slope (Newton.slope V i) i) :=
    ((hs i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφs (i : Fin 3) : Continuous (Newton.slope φ i) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c1 (i : Fin 3) : Integrable fun x => Newton.slope V i x * Newton.slope φ i x :=
    ((hs i).continuous.mul (hφs i)).integrable_of_hasCompactSupport (compact_slope hc i).mul_left
  have c2 (i : Fin 3) : Integrable fun x => Newton.slope (Newton.slope V i) i x * φ x :=
    ((hss i).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have c3 (i : Fin 3) : Integrable fun x => Newton.slope V i x * φ x :=
    ((hs i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have key (i : Fin 3) : ∫ x, Newton.slope V i x * Newton.slope φ i x =
      -∫ x, Newton.slope (Newton.slope V i) i x * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := Newton.axis i)
      (f := Newton.slope V i) (g := φ) (c2 i) (c1 i) (c3 i)
      (fun x _ => (hs i).differentiable one_ne_zero x) fun x _ => hφ.differentiable one_ne_zero x
  have e1 (x : Space) : laplacian V x * φ x =
      ∑ i, Newton.slope (Newton.slope V i) i x * φ x := by
    rw [laplacian, divField, Finset.sum_mul]
  simp only [e1]
  rw [integral_finsetSum _ fun i _ => c1 i, integral_finsetSum _ fun i _ => c2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => key i

theorem slope_mul (hη : ContDiff ℝ 1 η) (hV : ContDiff ℝ 1 V) (i : Fin 3) (x : Space) :
    Newton.slope (fun x => η x * V x) i x = η x * Newton.slope V i x + V x * Newton.slope η i x := by
  have h := ((hη.differentiable one_ne_zero x).hasFDerivAt.mul
    (hV.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have h2 : Newton.slope (fun x => η x * V x) i x =
      (η x • fderiv ℝ V x + V x • fderiv ℝ η x) (Newton.axis i) := congrFun (congrArg _ h) _
  rw [h2]
  rfl

/-- The energy of a function times a cutoff. -/
theorem energy_cutoff (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (hV : ContDiff ℝ 2 V) :
    ∫ x, ‖fderiv ℝ (fun x => η x * V x) x‖ ^ 2 =
      (∫ x, V x ^ 2 * ‖fderiv ℝ η x‖ ^ 2) - ∫ x, laplacian V x * (η x ^ 2 * V x) := by
  have h1 : ContDiff ℝ 1 η := hη.of_le one_le_two
  have h2 : ContDiff ℝ 1 V := hV.of_le one_le_two
  have hηη : ContDiff ℝ 1 fun x => η x * η x := h1.mul h1
  have hφ : ContDiff ℝ 1 fun x => η x * η x * V x := hηη.mul h2
  have hφc : HasCompactSupport fun x => η x * η x * V x := (hc.mul_right (f' := η)).mul_right
  have e1 (x : Space) : ‖fderiv ℝ (fun x => η x * V x) x‖ ^ 2 =
      V x ^ 2 * ‖fderiv ℝ η x‖ ^ 2 +
        ∑ i, Newton.slope V i x * Newton.slope (fun x => η x * η x * V x) i x := by
    rw [norm_fderiv_sq, norm_fderiv_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slope_mul h1 h2, slope_mul hηη h2, slope_mul h1 h1]
    ring
  have hs (i : Fin 3) : Continuous (Newton.slope V i) :=
    (h2.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφs (i : Fin 3) : Continuous (Newton.slope (fun x => η x * η x * V x) i) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun x => V x ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by
    have hcc : HasCompactSupport fun x => ‖fderiv ℝ η x‖ ^ 2 :=
      (hc.fderiv ℝ).comp_left (g := fun L => ‖L‖ ^ 2) (by simp)
    have hct : Continuous fun x => V x ^ 2 * ‖fderiv ℝ η x‖ ^ 2 :=
      (hV.continuous.pow 2).mul ((h1.continuous_fderiv one_ne_zero).norm.pow 2)
    exact hct.integrable_of_hasCompactSupport hcc.mul_left
  have i2 : Integrable fun x => ∑ i, Newton.slope V i x *
      Newton.slope (fun x => η x * η x * V x) i x := integrable_finsetSum _ fun i _ =>
    ((hs i).mul (hφs i)).integrable_of_hasCompactSupport (compact_slope hφc i).mul_left
  simp only [e1]
  rw [integral_add i1 i2, integral_slope_mul hV hφ hφc, ← sub_eq_add_neg]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- The energy cost of a radial cutoff. -/
theorem exists_cap_cost : ∃ C : ℝ, 0 < C ∧ ∀ (V : Space → ℝ) (P r : ℝ) (c : Space), Continuous V →
    0 < r → (∀ x, r ≤ ‖x - c‖ → ‖x - c‖ ≤ 3 / 2 * r → |V x| ≤ P) →
      ∫ x, V x ^ 2 * ‖fderiv ℝ (fun x => cap r (x - c)) x‖ ^ 2 ≤ C * P ^ 2 * r := by
  obtain ⟨K, hK, hcap⟩ := Chain.exists_cap_bound
  let v := volume.real (Metric.ball (0 : Space) 1)
  have hv : 0 ≤ v := measureReal_nonneg
  refine ⟨3 * K ^ 2 * (8 * v) + 1, by positivity, fun V P r c hV hr hP => ?_⟩
  have hd : ContDiff ℝ 2 fun x : Space => cap r (x - c) := Chain.contDiff_shift (Chain.contDiff_cap r) c
  have hs (x : Space) : ‖fderiv ℝ (fun x => cap r (x - c)) x‖ ^ 2 ≤ 3 * (K / r) ^ 2 := by
    rw [norm_fderiv_sq]
    have h1 (i : Fin 3) : Newton.slope (fun x => cap r (x - c)) i x ^ 2 ≤ (K / r) ^ 2 := by
      have h2 : Newton.slope (fun x => cap r (x - c)) i x = Newton.slope (cap r) i (x - c) := by
        have h3 := ((Chain.contDiff_cap r).differentiable two_ne_zero (x - c)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const c)
        have h4 : fderiv ℝ (fun x => cap r (x - c)) x = fderiv ℝ (cap r) (x - c) := h3.fderiv
        rw [Newton.slope, Newton.slope, h4]
      rw [h2, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hcap r hr (x - c)).2 i) 2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    simp
  have hzero (x : Space) (hx : ‖x - c‖ < r ∨ 3 / 2 * r < ‖x - c‖) :
      fderiv ℝ (fun x => cap r (x - c)) x = 0 := by
    have hcn : Continuous fun x : Space => ‖x - c‖ := (continuous_id.sub continuous_const).norm
    rcases hx with hx | hx
    · have h1 : (fun x => cap r (x - c)) =ᶠ[nhds x] fun _ => 1 :=
        ((hcn.tendsto x).eventually_lt_const hx).mono fun w hw => Chain.cap_one hr hw.le
      rw [h1.fderiv_eq]
      simp
    · have h1 : (fun x => cap r (x - c)) =ᶠ[nhds x] fun _ => 0 :=
        ((hcn.tendsto x).eventually_const_lt hx).mono fun w hw => Chain.cap_zero hr hw.le
      rw [h1.fderiv_eq]
      simp
  have hbound (x : Space) : V x ^ 2 * ‖fderiv ℝ (fun x => cap r (x - c)) x‖ ^ 2 ≤
      (Metric.closedBall c (3 / 2 * r)).indicator (fun _ => P ^ 2 * (3 * (K / r) ^ 2)) x := by
    by_cases hx : ‖x - c‖ < r ∨ 3 / 2 * r < ‖x - c‖
    · rw [hzero x hx, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact indicator_nonneg (fun _ _ => by positivity) x
    · push Not at hx
      rw [indicator_of_mem (mem_closedBall_iff_norm.mpr hx.2)]
      refine mul_le_mul ?_ (hs x) (sq_nonneg _) (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hP x hx.1 hx.2) 2
  have hi : Integrable ((Metric.closedBall c (3 / 2 * r)).indicator
      fun _ : Space => P ^ 2 * (3 * (K / r) ^ 2)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi
    (ae_of_all _ hbound)).trans ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  have h1 : volume.real (Metric.closedBall c (3 / 2 * r)) = (3 / 2 * r) ^ 3 * v := by
    have h2 := Measure.addHaar_real_closedBall (μ := (volume : Measure Space)) c
      (by positivity : 0 ≤ 3 / 2 * r)
    rwa [finrank_euclideanSpace_fin] at h2
  rw [h1]
  calc (3 / 2 * r) ^ 3 * v * (P ^ 2 * (3 * (K / r) ^ 2)) = 3 * K ^ 2 * (27 / 8 * v) * P ^ 2 * r := by
        field_simp
        ring
    _ ≤ (3 * K ^ 2 * (8 * v) + 1) * P ^ 2 * r := by
        gcongr
        have h3 : 3 * K ^ 2 * (27 / 8 * v) ≤ 3 * K ^ 2 * (8 * v) := by gcongr; norm_num
        linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
