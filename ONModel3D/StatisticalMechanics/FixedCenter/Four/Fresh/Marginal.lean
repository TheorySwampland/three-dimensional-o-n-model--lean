module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Projection
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Resample.Law
import Mathlib.Tactic

/-! Every uniform comparison on the fresh draw survives summing over
the marked set. No bound on the number of marked edges is needed for
a one-coordinate marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C K R : ℝ} {t : E → ℝ}

theorem marginal_le (h : Resample.Valid G t m Δ C R) (K : ℝ) {A : Type}
    [MeasurableSpace A] {g : World N V E m → A} (hg : Measurable g) {ν : Measure A}
    (hle : ∀ I, (Fill.refill G m Δ C R I).map g ≤ ν) :
    (Resample.joint G t m Δ C K R).map (fun z => g z.2.2) ≤ ν := by
  have := h.joint_probability K
  have hm : Measurable fun z : Reload.Sample N V E m => g z.2.2 :=
    hg.comp measurable_snd.snd
  have hp := Resample.plan G t C K R h.size m
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [← lintegral_indicator_one hS, lintegral_map (measurable_one.indicator hS) hm]
  have hf : Measurable fun z : Reload.Sample N V E m => S.indicator (1 : A → ℝ≥0∞) (g z.2.2) :=
    (measurable_one.indicator hS).comp hm
  have hu : (∫⁻ _z, ν S ∂Resample.joint G t m Δ C K R) = ν S := by
    rw [lintegral_const, measure_univ, mul_one]
  refine le_trans ?_ hu.le
  rw [Resample.joint, Reload.lintegral_joint h.center h.cutoff hp h.tilt hf,
    Reload.lintegral_joint h.center h.cutoff hp h.tilt (measurable_const (a := ν S))]
  refine Finset.sum_le_sum fun I _ => lintegral_mono fun x => mul_le_mul_right ?_ _
  have := Fill.refill_probability G (zero_lt_one.trans_le h.center)
    (lt_of_lt_of_le (by norm_num) h.cutoff) I
  rw [← lintegral_map (measurable_one.indicator hS) hg, lintegral_indicator_one hS,
    lintegral_const, measure_univ, mul_one]
  exact hle I S

theorem spin_map (h : Resample.Valid G t m Δ C R) (K : ℝ) (i : V) :
    (Resample.joint G t m Δ C K R).map (fun z => z.2.2.1.1 i) ≤ sphereLaw N :=
  marginal_le h K (g := fun y => y.1.1 i)
    ((measurable_pi_apply i).comp measurable_fst.fst) fun I =>
      (spin_preserving G h.center h.cutoff I i).map_eq.le

theorem center_map (h : Resample.Valid G t m Δ C R) (K : ℝ) (e : E) :
    (Resample.joint G t m Δ C K R).map (fun z => z.2.2.1.2 (e,true)) ≤
      ENNReal.ofReal (scale G.β) • Normal.gauss G.β 0 :=
  marginal_le h K (g := fun y => y.1.2 (e,true))
    ((measurable_pi_apply _).comp measurable_fst.snd) fun I => center_le G h.center h.cutoff I e

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
