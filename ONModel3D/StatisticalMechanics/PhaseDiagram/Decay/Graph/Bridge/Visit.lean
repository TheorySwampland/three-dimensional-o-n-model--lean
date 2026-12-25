module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Dirichlet

/-! The law of the times of all bridges at a common site, reconnect/pin.md (3), (4),
from its mixed moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {k : ℕ} {f h : Fin k → I → ℝ}

/-- The law of the times at `o`, weighted by the product of all times. -/
theorem visit_weighted (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l)
    (o : I) :
    ((bridges (graph u v J hJ) i j f h).map (reads o)).withDensity product =
      (volume : Measure (Fin k → ℝ)).withDensity fun t =>
        ENNReal.ofReal (strength u v J i j f h o) * (product t * rest N t) := by
  let c := ENNReal.ofReal (strength u v J i j f h o)
  have hr := measurable_reads (k := k) o
  have hp := measurable_product (k := k)
  have hw : Measurable fun t : Fin k → ℝ => c * (product t * rest N t) :=
    (hp.mul (measurable_rest N)).const_mul c
  have hA (p : Fin k → ℕ) : Measurable fun t : Fin k → ℝ => ∏ l, ENNReal.ofReal (t l) ^ p l :=
    Finset.measurable_fun_prod _ fun l _ => (measurable_pi_apply l).ennreal_ofReal.pow_const _
  have hs (p : Fin k → ℕ) (t : Fin k → ℝ) : product t * ∏ l, ENNReal.ofReal (t l) ^ p l =
      ∏ l, ENNReal.ofReal (t l) ^ (p l + 1) := by
    rw [product, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => (pow_succ' _ _).symm
  have hl (p : Fin k → ℕ) : ∫⁻ t, ∏ l, ENNReal.ofReal (t l) ^ p l
      ∂((bridges (graph u v J hJ) i j f h).map (reads o)).withDensity product =
        ∫⁻ T, ∏ l, ENNReal.ofReal (T l o) ^ (p l + 1) ∂bridges (graph u v J hJ) i j f h := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hp (hA p)]
    refine (lintegral_map (hp.mul (hA p)) hr).trans (lintegral_congr fun T => hs p _)
  have hm (p : Fin k → ℕ) : ∫⁻ t, ∏ l, ENNReal.ofReal (t l) ^ p l
      ∂(volume : Measure (Fin k → ℝ)).withDensity (fun t => c * (product t * rest N t)) =
        ∫⁻ T, ∏ l, ENNReal.ofReal (T l o) ^ (p l + 1) ∂bridges (graph u v J hJ) i j f h := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (hA p), time_moment hij hJ hf hh,
      ENNReal.ofReal_mul (strength_nonneg hij hJ hf hh o)]
    have he (t : Fin k → ℝ) : (fun t => c * (product t * rest N t)) t *
        ∏ l, ENNReal.ofReal (t l) ^ p l = c * ((∏ l, ENNReal.ofReal (t l) ^
          (((p l + 2 : ℕ) : ℝ) - 1)) * rest N t) := by
      have hx : (∏ l, ENNReal.ofReal (t l) ^ (((p l + 2 : ℕ) : ℝ) - 1)) =
          ∏ l, ENNReal.ofReal (t l) ^ (p l + 1) := Finset.prod_congr rfl fun l _ => by
        rw [show ((p l + 2 : ℕ) : ℝ) - 1 = ((p l + 1 : ℕ) : ℝ) by push_cast; ring,
          ENNReal.rpow_natCast]
      rw [hx, ← hs]
      ring
    have hq : Measurable fun t : Fin k → ℝ => (∏ l, ENNReal.ofReal (t l) ^
        (((p l + 2 : ℕ) : ℝ) - 1)) * rest N t :=
      (Finset.measurable_fun_prod _ fun l _ =>
        (measurable_pi_apply l).ennreal_ofReal.pow_const _).mul (measurable_rest N)
    refine (lintegral_congr he).trans ?_
    rw [lintegral_const_mul _ hq, rest_integral N fun l => by positivity]
    have hg : ∏ l, Real.Gamma ((p l + 2 : ℕ) : ℝ) = ∏ l, ((p l + 1).factorial : ℝ) :=
      Finset.prod_congr rfl fun l _ => by
        rw [← Real.Gamma_nat_eq_factorial]
        congr 1
        push_cast
        ring
    have hn : ∑ l, ((p l + 2 : ℕ) : ℝ) = ((2 * k + ∑ l, p l : ℕ) : ℝ) := by
      push_cast
      rw [Finset.sum_add_distrib]
      simp
      ring
    rw [hg, hn]
  have h₀ (p : Fin k → ℕ) : ∫⁻ T, ∏ l, ENNReal.ofReal (T l o) ^ (p l + 1)
      ∂bridges (graph u v J hJ) i j f h < ⊤ := by
    rw [time_moment hij hJ hf hh]
    exact ENNReal.ofReal_lt_top
  have f₁ : IsFiniteMeasure (((bridges (graph u v J hJ) i j f h).map (reads o)).withDensity
      product) := ⟨by simpa using (hl 0).trans_lt (h₀ 0)⟩
  have f₂ : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).withDensity
      fun t => c * (product t * rest N t)) := ⟨by simpa using (hm 0).trans_lt (h₀ 0)⟩
  have hS : MeasurableSet {t : Fin k → ℝ | ∀ l, t l ∈ Icc (0 : ℝ) 1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l => measurable_pi_apply l measurableSet_Icc
  refine moment_ext ?_ ?_ fun p => (hl p).trans (hm p).symm
  · refine (withDensity_absolutelyContinuous _ _).ae_le ((ae_map_iff hr.aemeasurable hS).mpr ?_)
    filter_upwards [bridges_support (i := i) (j := j) (graph u v J hJ) f h] with T hT l
    refine ⟨hT.1 l o, le_trans ?_ (hT.2 o).le⟩
    rw [total, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun m => T m o) (fun m _ => hT.1 m o) (Finset.mem_univ l)
  · refine (ae_withDensity_iff hw).mpr (.of_forall fun t ht l => ?_)
    have hs : t ∈ simplex k 1 := by
      by_contra hn
      exact ht (by rw [rest, indicator_of_notMem hn, mul_zero, mul_zero])
    exact ⟨(hs.1 l).le, (Finset.single_le_sum (fun m _ => (hs.1 m).le)
      (Finset.mem_univ l)).trans hs.2.le⟩

/-- The Dirichlet law of the times at `o` when all bridges visit `o`. -/
theorem visit_law (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l)
    (o : I) {A : (Fin k → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, {T : Fin k → I → ℝ | ∀ l, 0 < T l o}.indicator (fun T => A fun l => T l o) T
        ∂bridges (graph u v J hJ) i j f h =
      ENNReal.ofReal (strength u v J i j f h o) * ∫⁻ t, A t * rest N t := by
  let c := ENNReal.ofReal (strength u v J i j f h o)
  have hr := measurable_reads (k := k) o
  have hp := measurable_product (k := k)
  have hS : MeasurableSet {t : Fin k → ℝ | ∀ l, 0 < t l} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (measurable_pi_apply l)
  let B : (Fin k → ℝ) → ℝ≥0∞ :=
    {t : Fin k → ℝ | ∀ l, 0 < t l}.indicator fun t => A t * (product t)⁻¹
  have hB : Measurable B := (hA.mul hp.inv).indicator hS
  have hw : Measurable fun t : Fin k → ℝ => c * (product t * rest N t) :=
    (hp.mul (measurable_rest N)).const_mul c
  have hc (t : Fin k → ℝ) (ht : ∀ l, 0 < t l) : product t * (A t * (product t)⁻¹) = A t := by
    have h₀ : product t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ =>
      (ENNReal.ofReal_pos.mpr (ht l)).ne'
    have h₁ : product t ≠ ⊤ := ENNReal.prod_ne_top fun l _ => ENNReal.ofReal_ne_top
    rw [mul_left_comm, ENNReal.mul_inv_cancel h₀ h₁, mul_one]
  have he := congrArg (fun μ : Measure (Fin k → ℝ) => ∫⁻ t, B t ∂μ)
    (visit_weighted (u := u) (v := v) hij hJ hf hh o)
  rw [lintegral_withDensity_eq_lintegral_mul _ hp hB, lintegral_map (hp.mul hB) hr,
    lintegral_withDensity_eq_lintegral_mul _ hw hB] at he
  have hq : Measurable fun t : Fin k → ℝ => A t * rest N t := hA.mul (measurable_rest N)
  rw [← lintegral_const_mul _ hq]
  refine Eq.trans (lintegral_congr fun T => ?_) (he.trans (lintegral_congr fun t => ?_))
  · change _ = product (reads o T) * B (reads o T)
    by_cases hT : ∀ l, 0 < T l o
    · rw [indicator_of_mem (show T ∈ {T : Fin k → I → ℝ | ∀ l, 0 < T l o} from hT)]
      change _ = _ * {t : Fin k → ℝ | ∀ l, 0 < t l}.indicator _ (reads o T)
      rw [indicator_of_mem (show reads o T ∈ {t : Fin k → ℝ | ∀ l, 0 < t l} from hT), hc (reads o T) hT]
      rfl
    · rw [indicator_of_notMem (show T ∉ {T : Fin k → I → ℝ | ∀ l, 0 < T l o} from hT)]
      change _ = _ * {t : Fin k → ℝ | ∀ l, 0 < t l}.indicator _ (reads o T)
      rw [indicator_of_notMem (show reads o T ∉ {t : Fin k → ℝ | ∀ l, 0 < t l} from hT), mul_zero]
  · change c * (product t * rest N t) * B t = c * (A t * rest N t)
    by_cases ht : t ∈ simplex k 1
    · change _ * {t : Fin k → ℝ | ∀ l, 0 < t l}.indicator _ t = _
      rw [indicator_of_mem (show t ∈ {t : Fin k → ℝ | ∀ l, 0 < t l} from ht.1)]
      calc
        _ = c * (product t * (A t * (product t)⁻¹) * rest N t) := by ring
        _ = _ := by rw [hc t ht.1]
    · rw [show rest N t = 0 from indicator_of_notMem ht _]
      simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
