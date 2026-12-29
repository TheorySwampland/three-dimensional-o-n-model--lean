module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Moment
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Angular quarter moments have a uniform price on each translated band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

theorem moment_window (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hb : Leakage.SlopeBudget S) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, (∫ s in Potential.band k, moment S (t+s)) ≤ B := by
  obtain ⟨D,hD,hd⟩ := hb k
  let g (x : ℝ) := D * (1 + 4 * |log x|)
  have hg : IntegrableOn g (Ioo 0 1) := by
    have hlog : IntegrableOn log (Ioo (0:ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp intervalIntegral.intervalIntegrable_log'
    have hu : IntegrableOn (fun _ => (1:ℝ)) (Ioo (0:ℝ) 1) := integrableOn_const measure_Ioo_lt_top.ne
    exact (hu.add
      (hlog.abs.const_mul (4:ℝ))).const_mul _
  refine ⟨∫ x in Ioo 0 1, g x, setIntegral_nonneg measurableSet_Ioo
    (fun x _ => by unfold g; positivity), fun t => ?_⟩
  let f (s x : ℝ) := slope S (x^4) (t+s)
  have hp : Measurable (fun p : ℝ × ℝ => (p.2,t+p.1)) :=
    measurable_snd.prodMk (measurable_const.add measurable_fst)
  have hm : Measurable (Function.uncurry f) := by
    change Measurable ((fun p : ℝ × ℝ => slope S (p.1^4) p.2) ∘ fun p : ℝ × ℝ => (p.2,t+p.1))
    exact (slope_pow_measurable hs hf).comp hp
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Potential.band k)).prod
      (volume.restrict (Ioo 0 1))) := by
    have hu := ((ceiling_continuous hs).comp
      (continuous_const.add continuous_id : Continuous (fun s => t+s))).continuousOn
        (s := Potential.band k)
    have hv : IntegrableOn (fun _ => (1:ℝ)) (Ioo (0:ℝ) 1) :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hc : IntegrableOn (fun s => exp (t+s) * contactRate S (exp (t+s))) (Potential.band k) :=
      hu.integrableOn_compact isCompact_Icc
    refine (hc.mul_prod hv).mono' hm.aestronglyMeasurable
      (.of_forall fun ⟨s,x⟩ => ?_)
    change ‖slope S (x^4) (t+s)‖ ≤ exp (t+s) * contactRate S (exp (t+s)) * 1
    rw [mul_one, Real.norm_of_nonneg (slope_pow_bound hs x (t+s)).1]
    exact (slope_pow_bound hs x (t+s)).2
  simp_rw [moment_eq hs hf]
  change (∫ s in Potential.band k, ∫ x in Ioo 0 1, f s x) ≤ _
  rw [integral_integral_swap hi]
  refine setIntegral_mono_on hi.integral_prod_right hg measurableSet_Ioo fun x hx => ?_
  have hu : x^4 ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos hx.1 _,pow_le_one₀ hx.1.le hx.2.le⟩
  simpa only [g,log_pow,Nat.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    using hd (x^4) hu t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
