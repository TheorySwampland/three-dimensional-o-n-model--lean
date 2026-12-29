module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Definition
public import UniqueCFT.Entropy.Inner.Polygon.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-! On each compact time interval the single-site estimate bounds both arc costs
uniformly over the labels, even before imposing a lower side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Front (mask mask_valid)

variable {S : Finset Sweep.Site → ℝ} {M : ℝ} {n : ℕ}

open UniqueCFT.Geometry.Crown (cut)

private def ceiling (M : ℝ) (n : ℕ) (t : ℝ) :=
  (exp t ^ 2 * (2*M)) * volume.real (Ioo 0 (cut n))

private theorem cost_bound (hs : StripEntropy S M) (n : ℕ) (w t x : ℝ) :
    ‖edge S n w t x‖ ≤ ceiling M n t ∧ ‖seam S n w t x‖ ≤ ceiling M n t := by
  have h (A B : Set ℂ) (θ : ℝ) :
      |rootCost S A (capPoint (exp t) 0 θ) - rootCost S B (capPoint (exp t) 0 θ)| ≤ 2*M := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (rootCost_bound hs.site _ _) (rootCost_bound hs.site _ _))
  constructor
  · unfold ceiling
    refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun θ _ => ?_
    rw [Real.norm_eq_abs,edgeDensity,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one θ)) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (h _ _ _) (sq_nonneg _))
  · unfold ceiling
    refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun θ _ => ?_
    rw [Real.norm_eq_abs,seamDensity,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _ _ _) (sq_nonneg _)

theorem continuous_extent (n : ℕ) (w : ℝ) :
    Continuous (fun p : ℝ × ℝ => extent n w p.1 p.2) := by
  unfold extent side UniqueCFT.Geometry.Polygon.radius
  fun_prop

theorem measurable_edge (S : Finset Sweep.Site → ℝ) (hn : 0 < n) (w : ℝ) :
    Measurable (fun p : ℝ × ℝ => edge S n w p.1 p.2) :=
  measurable_edgeCost S hn (continuous_extent n w) (continuous_exp.comp continuous_fst) _

theorem measurable_seam (S : Finset Sweep.Site → ℝ) (hn : 0 < n) (w : ℝ) :
    Measurable (fun p : ℝ × ℝ => seam S n w p.1 p.2) :=
  measurable_seamCost S hn (continuous_extent n w) (continuous_exp.comp continuous_fst) _

theorem integrable_edge_label (hs : StripEntropy S M) (hn : 0 < n) (w t : ℝ) :
    IntegrableOn (edge S n w t) labels := by
  unfold labels
  exact Integrable.of_bound ((measurable_edge S hn w).comp
    (measurable_const.prodMk measurable_id')).aestronglyMeasurable (ceiling M n t)
    (.of_forall fun x => (cost_bound hs n w t x).1)

theorem integrable_seam_label (hs : StripEntropy S M) (hn : 0 < n) (w t : ℝ) :
    IntegrableOn (seam S n w t) labels := by
  unfold labels
  exact Integrable.of_bound ((measurable_seam S hn w).comp
    (measurable_const.prodMk measurable_id')).aestronglyMeasurable (ceiling M n t)
    (.of_forall fun x => (cost_bound hs n w t x).2)

private theorem band_integrable {f : ℝ → ℝ → ℝ}
    (hm : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (hb : ∀ t x, ‖f t x‖ ≤ ceiling M n t) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => ∫ x in labels, f (t+s) x) (Potential.band k) := by
  have hi : Continuous (fun s : ℝ => ceiling M n (t+s) * volume.real labels) := by
    unfold ceiling
    fun_prop
  have hg : Measurable (fun u => ∫ x in labels, f u x) :=
    hm.stronglyMeasurable.integral_prod_right.measurable
  refine (hi.continuousOn.integrableOn_compact isCompact_Icc).mono'
    (hg.comp (measurable_const.add measurable_id')).aestronglyMeasurable ?_
  exact .of_forall fun s => norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun x _ => hb (t+s) x)

theorem integrable_edge (hs : StripEntropy S M) (hn : 0 < n) (w t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => ∫ x in labels, edge S n w (t+s) x) (Potential.band k) :=
  band_integrable (f := edge S n w) (measurable_edge S hn w)
    (fun u x => (cost_bound hs n w u x).1) t k

theorem integrable_seam (hs : StripEntropy S M) (hn : 0 < n) (w t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => ∫ x in labels, seam S n w (t+s) x) (Potential.band k) :=
  band_integrable (f := seam S n w) (measurable_seam S hn w)
    (fun u x => (cost_bound hs n w u x).2) t k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Leakage
end
