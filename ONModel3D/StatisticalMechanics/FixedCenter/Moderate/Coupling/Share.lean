module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PlaneVolume
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two planes with Lebesgue measure. When the sum of the two squared radii is kept,
the share of the first plane is uniform on the unit interval and the two phases are
independent and uniform, critical-state/work/moderate.md, section seven, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open MeasureTheory Set
open QuantumFieldTheory.SpinField.Critical.Charge
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal unitInterval

theorem lintegral_unit (f : ℝ → ℝ≥0∞) :
    ∫⁻ s : I, f s.val = ∫⁻ s in Ioo (0:ℝ) 1, f s := by
  rw [setLIntegral_congr Ioo_ae_eq_Icc]
  exact lintegral_subtype_comap measurableSet_Icc f

theorem lintegral_scale {e : ℝ} (he : 0 < e) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p = ENNReal.ofReal e * ∫⁻ s, f (e * s) := by
  have h := Real.map_volume_mul_left he.ne'
  rw [← lintegral_map hf (measurable_const_mul e), h, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul he.le, abs_of_pos (inv_pos.mpr he), mul_inv_cancel₀ he.ne',
    ENNReal.ofReal_one, one_mul]

/-- Integrate a function of two positive numbers over their sum and the share of the first. -/
theorem lintegral_share {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p in Ioi (0:ℝ), ∫⁻ q in Ioi (0:ℝ), h (p,q) =
      ∫⁻ e in Ioi (0:ℝ), ENNReal.ofReal e * ∫⁻ s : I, h (e * s.val, e * (1 - s.val)) := by
  let g (z : ℝ × ℝ) : ℝ≥0∞ := (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)).indicator h z
  have hg : Measurable g := hh.indicator (measurableSet_Ioi.prod measurableSet_Ioi)
  have h1 (p : ℝ) : (Ioi (0:ℝ)).indicator (fun p => ∫⁻ q in Ioi (0:ℝ), h (p,q)) p =
      ∫⁻ e, g (p, e - p) := by
    rw [lintegral_sub_right_eq_self (fun q => g (p,q)) p]
    by_cases hp : p ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hp, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun q => ?_
      by_cases hq : q ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hq, show g (p,q) = h (p,q) from indicator_of_mem (mk_mem_prod hp hq) h]
      · rw [indicator_of_notMem hq]
        exact (indicator_of_notMem (show (p,q) ∉ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from fun hz => hq hz.2) h).symm
    · rw [indicator_of_notMem hp]
      refine ((lintegral_congr fun q => ?_).trans lintegral_zero).symm
      exact indicator_of_notMem (show (p,q) ∉ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from fun hz => hp hz.1) h
  have hm : Measurable (Function.uncurry fun p e : ℝ => g (p, e - p)) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  simp only [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun e => ?_
  by_cases he : 0 < e
  · rw [indicator_of_mem (mem_Ioi.mpr he), lintegral_scale he (fun p => g (p, e - p))
      (hg.comp (measurable_id.prodMk (measurable_const.sub measurable_id))), lintegral_unit fun s => h (e * s, e * (1 - s)),
      ← lintegral_indicator measurableSet_Ioo]
    refine congrArg (ENNReal.ofReal e * ·) (lintegral_congr fun s => ?_)
    by_cases hs : s ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hs, mul_one_sub]
      refine indicator_of_mem (mk_mem_prod (mem_Ioi.mpr (mul_pos he hs.1)) (mem_Ioi.mpr ?_)) h
      nlinarith [hs.2]
    · rw [indicator_of_notMem hs]
      refine indicator_of_notMem (show (e * s, e - e * s) ∉ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from fun hz => hs ?_) h
      have h2 : 0 < e * s := hz.1
      have h3 : 0 < e - e * s := hz.2
      exact ⟨pos_of_mul_pos_right h2 he.le, by nlinarith⟩
  · rw [indicator_of_notMem (by simpa using he)]
    refine (lintegral_congr fun p => indicator_of_notMem
      (show (p, e - p) ∉ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) from fun hz => he ?_) h).trans lintegral_zero
    have h2 : 0 < p := hz.1
    have h3 : 0 < e - p := hz.2
    linarith

/-- The mean over the share of the first number at a fixed sum. -/
def spread (h : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ s : I, h ((z.1 + z.2) * s.val, (z.1 + z.2) * (1 - s.val))

theorem measurable_spread {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) : Measurable (spread h) := by
  refine Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × I =>
    h ((p.1.1 + p.1.2) * p.2.val, (p.1.1 + p.1.2) * (1 - p.2.val))) (hh.comp ?_)
  fun_prop

theorem lintegral_spread {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p in Ioi (0:ℝ), ∫⁻ q in Ioi (0:ℝ), spread h (p,q) =
      ∫⁻ p in Ioi (0:ℝ), ∫⁻ q in Ioi (0:ℝ), h (p,q) := by
  rw [lintegral_share hh, lintegral_share (measurable_spread hh)]
  refine lintegral_congr fun e => congrArg (ENNReal.ofReal e * ·) ?_
  have hs (s : I) : spread h (e * s.val, e * (1 - s.val)) =
      ∫⁻ r : I, h (e * r.val, e * (1 - r.val)) := by
    simp only [spread, ← mul_add, add_sub_cancel, mul_one]
  simp only [hs, lintegral_const, measure_univ, mul_one]

theorem lintegral_plane {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = planeScale * ∫⁻ p in Ioi (0:ℝ), ∫⁻ x, f (planePolar (x,p)) ∂XY.uniform := by
  have hm : Measurable fun q : Circle × ℝ => f (planePolar q) :=
    hf.comp continuous_planePolar.measurable
  rw [planeVolume, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf continuous_planePolar.measurable, lintegral_prod_symm' _ hm]

theorem norm_planePolar (x : Circle) {p : ℝ} (hp : 0 ≤ p) : ‖planePolar (x,p)‖ ^ 2 = p := by
  rw [planePolar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hp]

/-- The average over the share of the first plane and over both phases. -/
def stir (g : ℂ × ℂ → ℝ≥0∞) (p : ℂ × ℂ) : ℝ≥0∞ :=
  ∫⁻ s : I, ∫⁻ x, ∫⁻ y, g (planePolar (x, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * s.val),
    planePolar (y, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * (1 - s.val))) ∂XY.uniform ∂XY.uniform

/-- The Lebesgue integral over two planes does not change under this average. -/
theorem lintegral_stir {g : ℂ × ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, ∫⁻ w, stir g (z,w) = ∫⁻ z, ∫⁻ w, g (z,w) := by
  let h (z : ℝ × ℝ) : ℝ≥0∞ :=
    ∫⁻ x, ∫⁻ y, g (planePolar (x,z.1), planePolar (y,z.2)) ∂XY.uniform ∂XY.uniform
  have hc := continuous_planePolar.measurable
  have h0 : Measurable fun p : ((ℝ × ℝ) × Circle) × Circle =>
      g (planePolar (p.1.2,p.1.1.1), planePolar (p.2,p.1.1.2)) :=
    hg.comp ((hc.comp (by fun_prop)).prodMk (hc.comp (by fun_prop)))
  have hh : Measurable h := Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' h0)
  have hs (p : ℂ × ℂ) : stir g p = spread h (‖p.1‖ ^ 2, ‖p.2‖ ^ 2) := rfl
  have hS := measurable_spread hh
  have key {k : ℂ × ℂ → ℝ≥0∞} (hk : Measurable k) {l : ℝ × ℝ → ℝ≥0∞} (hl : Measurable l)
      (he : ∀ p q : ℝ, 0 < p → 0 < q → ∫⁻ x, ∫⁻ y, k (planePolar (x,p), planePolar (y,q))
        ∂XY.uniform ∂XY.uniform = l (p,q)) :
      ∫⁻ z, ∫⁻ w, k (z,w) = planeScale * (planeScale *
        ∫⁻ p in Ioi (0:ℝ), ∫⁻ q in Ioi (0:ℝ), l (p,q)) := by
    rw [lintegral_plane hk.lintegral_prod_right']
    refine congrArg (planeScale * ·) ?_
    have hp (z : ℂ) : ∫⁻ w, k (z,w) = planeScale * ∫⁻ q in Ioi (0:ℝ),
        ∫⁻ y, k (z, planePolar (y,q)) ∂XY.uniform :=
      lintegral_plane (hk.comp (measurable_const.prodMk measurable_id))
    simp only [hp]
    have h1 (p : ℝ) : Measurable fun x : Circle => ∫⁻ q in Ioi (0:ℝ),
        ∫⁻ y, k (planePolar (x,p), planePolar (y,q)) ∂XY.uniform := by
      refine Measurable.lintegral_prod_right' (f := fun r : Circle × ℝ =>
        ∫⁻ y, k (planePolar (r.1,p), planePolar (y,r.2)) ∂XY.uniform)
        (Measurable.lintegral_prod_right' (f := fun r : (Circle × ℝ) × Circle =>
          k (planePolar (r.1.1,p), planePolar (r.2,r.1.2))) (hk.comp
            ((hc.comp (by fun_prop)).prodMk (hc.comp (by fun_prop)))))
    simp only [lintegral_const_mul _ (h1 _)]
    rw [lintegral_const_mul]
    · refine congrArg (planeScale * ·) (setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_)
      have h2 : Measurable fun r : Circle × ℝ =>
          ∫⁻ y, k (planePolar (r.1,p), planePolar (y,r.2)) ∂XY.uniform :=
        Measurable.lintegral_prod_right' (f := fun r : (Circle × ℝ) × Circle =>
          k (planePolar (r.1.1,p), planePolar (r.2,r.1.2))) (hk.comp
            ((hc.comp (by fun_prop)).prodMk (hc.comp (by fun_prop))))
      rw [lintegral_lintegral_swap h2.aemeasurable]
      exact setLIntegral_congr_fun measurableSet_Ioi fun q hq => he p q hp hq
    · exact Measurable.lintegral_prod_right' (f := fun r : ℝ × Circle => ∫⁻ q in Ioi (0:ℝ),
        ∫⁻ y, k (planePolar (r.2,r.1), planePolar (y,q)) ∂XY.uniform)
        (Measurable.lintegral_prod_right' (f := fun r : (ℝ × Circle) × ℝ =>
          ∫⁻ y, k (planePolar (r.1.2,r.1.1), planePolar (y,r.2)) ∂XY.uniform)
          (Measurable.lintegral_prod_right' (f := fun r : ((ℝ × Circle) × ℝ) × Circle =>
            k (planePolar (r.1.1.2,r.1.1.1), planePolar (r.2,r.1.2))) (hk.comp
              ((hc.comp (by fun_prop)).prodMk (hc.comp (by fun_prop))))))
  have hsm : Measurable (stir g) := by
    have : stir g = fun p : ℂ × ℂ => spread h (‖p.1‖ ^ 2, ‖p.2‖ ^ 2) := funext hs
    rw [this]
    exact hS.comp (by fun_prop)
  rw [key hg hh fun _ _ _ _ => rfl, key hsm hS fun p q hp hq => ?_, lintegral_spread hh]
  simp only [hs, norm_planePolar _ hp.le, norm_planePolar _ hq.le, lintegral_const, measure_univ,
    mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
