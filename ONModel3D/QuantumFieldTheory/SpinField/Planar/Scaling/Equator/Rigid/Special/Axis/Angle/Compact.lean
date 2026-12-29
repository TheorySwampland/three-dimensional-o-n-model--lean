module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Generator
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! A continuous point coefficient can be tested against a moving
compact family and its derivative in the original physical measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Filter Set QFTInfra.Foundation
open scoped Topology ContDiff

theorem differentiate {u : ℝ → Point 2 → ℝ} {d : Point 2 → ℝ}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => u p.1 p.2))
    {K : Set (Point 2)} (hK : IsCompact K)
    (hs : ∀ t ∈ Icc (-1:ℝ) 1, tsupport (u t) ⊆ K)
    (hd : ∀ x, HasDerivAt (fun t => u t x) (d x) 0)
    {k : Point 2 → ℂ} (hk : Continuous k) :
    Integrable (fun x => (d x : ℂ) * k x) ∧
      HasDerivAt (fun t => ∫ x, (u t x : ℂ) * k x) (∫ x, (d x : ℂ) * k x) 0 := by
  let U (p : ℝ × Point 2) := u p.1 p.2
  let D := fun t x => fderiv ℝ U (t,x) (1,0)
  have hU : ContDiff ℝ ∞ U := hu
  have hD : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => D p.1 p.2) :=
    (hU.fderiv_right (by simp)).clm_apply contDiff_const
  have hDu (t x) : HasDerivAt (fun s => u s x) (D t x) t := by
    change HasDerivAt (fun s => U (s,x)) (fderiv ℝ U (t,x) (1,0)) t
    exact (hU.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have he : d = D 0 := funext fun x => (hd x).unique (hDu 0 x)
  let F := fun t x => (u t x : ℂ) * k x
  let G := fun t x => (D t x : ℂ) * k x
  have hF (t : ℝ) : Continuous (F t) :=
    (Complex.continuous_ofReal.comp (hu.continuous.comp
      (continuous_const.prodMk continuous_id))).mul hk
  have hG : Continuous (Function.uncurry G) :=
    (Complex.continuous_ofReal.comp hD.continuous).mul (hk.comp continuous_snd)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    hG.continuousOn
  have h0 : HasCompactSupport (u 0) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs 0 (by simp))
  have hi : Integrable (F 0) :=
    (hF 0).integrable_of_hasCompactSupport
      (h0.comp_left (g := Complex.ofReal) rfl).mul_right
  have hD0 : Continuous (G 0) := hG.comp (continuous_const.prodMk continuous_id)
  rw [he]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := K.indicator (fun _ => C)) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
    (.of_forall fun t => (hF t).aestronglyMeasurable) hi hD0.aestronglyMeasurable
    (.of_forall fun x t ht => ?_)
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
    (.of_forall fun x t _ => ?_)
  · by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hC (t,x) ⟨Ioo_subset_Icc_self ht,hx⟩
    have hz : HasDerivAt (fun s => u s x) 0 t := by
      refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs'
      exact image_eq_zero_of_notMem_tsupport fun hx' => hx (hs s (Ioo_subset_Icc_self hs') hx')
    simp only [G,(hDu t x).unique hz,Complex.ofReal_zero,zero_mul,norm_zero,
      indicator_of_notMem hx,le_refl]
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hDu t x)).mul_const (k x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
