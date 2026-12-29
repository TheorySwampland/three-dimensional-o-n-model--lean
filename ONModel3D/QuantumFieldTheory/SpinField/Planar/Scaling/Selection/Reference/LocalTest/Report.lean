module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Marginal
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Moment of a finite report and Jensen's inequality for the reverse block matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

omit [Nonempty A] in
theorem table_moment (q : Letters A) (S : Finset Site) (a : (↥S → A) → ℝ)
    (p : ℕ) (hp : 1 ≤ p) :
    eLpNorm ((Hilbert.tests q).expand S a) p q.toMeasure =
      ENNReal.ofReal ((∑ x, entries q S x * ‖a x‖^p) ^ ((p:ℝ)⁻¹)) := by
  let f := (Hilbert.tests q).expand S a
  have ha := Meet.Terminal.evaluate_word q S a
  have hm : MemLp f p q.toMeasure := by
    refine MemLp.of_bound (Lp.memLp f).aestronglyMeasurable (∑ x, ‖a x‖) ?_
    filter_upwards [ha] with z hz
    rw [show f z = _ from hz]
    exact single_le_sum (f := fun x => ‖a x‖) (fun _ _ => norm_nonneg _) (mem_univ _)
  have hp' : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hm.eLpNorm_eq_integral_rpow_norm hp' (by simp),ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast]
  congr 2
  let F := fun x => ‖a x‖^p
  have hfin : Measurable F := measurable_of_finite _
  rw [integral_congr_ae (show (fun z => ‖f z‖^p) =ᵐ[q.toMeasure]
    F ∘ S.restrict from ha.fun_comp (fun t => ‖t‖^p))]
  have hs := S.measurable_restrict (X := fun _ : Site => A)
  simp only [Function.comp_apply]
  rw [← integral_map hs.aemeasurable hfin.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hs (measurableSet_singleton _)]
  rfl

theorem reverse_bound (hk : K.push q = q) (S : Finset Site) (f : Hilbert q) (p : ℕ) :
    ∑ y, entries q S y * ‖Reverse.average K q S (source hk) y f‖^p ≤
      ∑ x, entries q (K.support S) x * ‖(source hk).average (K.support S) x f‖^p := by
  let Z := fun x => (source hk).average (K.support S) x f
  let W := Reverse.joint K q S
  have hv : ConvexOn ℝ Set.univ (fun u : ℝ => ‖u‖ ^ p) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) p
  refine le_trans (b := ∑ y, ∑ x, W x y * ‖Z x‖^p) (sum_le_sum fun y _ => ?_) ?_
  · have he : ∑ x, W x y = entries q S y := by rw [Reverse.coarse,hk]
    have hz := (source hk).positive S y
    have hj := hv.map_centerMass_le (p := Z) (w := fun x => W x y)
      (t := univ) (fun x _ => Reverse.joint_nonneg K q S x y) (he.symm ▸ hz)
      (fun _ _ => Set.mem_univ _)
    simp only [centerMass,Function.comp_apply,smul_eq_mul,he] at hj
    have hc : ∑ x, W x y * Z x = entries q S y * Reverse.average K q S (source hk) y f :=
      (Reverse.pair S (source hk) hk (source hk) y f).symm
    rw [hc,inv_mul_cancel_left₀ hz.ne'] at hj
    exact (mul_le_mul_of_nonneg_left hj hz.le).trans_eq (mul_inv_cancel_left₀ hz.ne' _)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,W,Reverse.fine,Z,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
