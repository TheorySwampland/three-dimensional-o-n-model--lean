module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Journal.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Window
import UniqueCFT.Entropy.Inner.Polygon.Quotient
import Mathlib.Tactic.Linarith

/-! The absolute change is bounded by integrating the two signed
variations against the same translated time band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse
open Probe.Straight

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

theorem measurable_J (hs : StripEntropy S M) (hn : 2 ≤ n) : Measurable (J S n) := by
  have hd : Continuous (diskLog S) := continuous_iff_continuousAt.mpr fun s =>
    ((hs.diskRemainder_deriv (exp_pos s)).comp s (hasDerivAt_exp s)).continuousAt
  exact (measurable_polygonCost S (by omega : 0 < n) continuous_exp
    (continuous_exp.comp (continuous_id.add continuous_const))).sub
      (hd.measurable.comp (measurable_id.add_const _))

private theorem value (hs : StripEntropy S M) (hn : 2 ≤ n) (hL : 0 < L)
    (he : -log (1-turn n) = L) {U : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hU : ∀ z s, 0 ≤ U z s) (hV : ∀ s, 0 ≤ V s)
    (hl : ∀ z ∈ Ioo 0 L, -Edge.flow S n (exp (t+L)) (t+z) ≤ U z (t+z))
    (hu : ∀ q s : ℝ, exp s < q → Edge.flow S n q s ≤ V s)
    (hi : IntegrableOn (fun z => U z (t+z)) (Ioo 0 L))
    (hj : IntegrableOn (fun z => V (t+z)) (Ioo 0 L)) :
    |J S n (t+L)| ≤ (∫ z in Ioo 0 L, U z (t+z)) + ∫ z in Ioo 0 L, V (t+z) := by
  obtain ⟨ha,hg⟩ := Edge.variation hs hn hL t
  have hl' := setIntegral_mono_on ha.neg hi measurableSet_Ioo hl
  have hu' := setIntegral_mono_on ha hj measurableSet_Ioo (fun z hz =>
    hu _ _ (exp_lt_exp.mpr (add_lt_add_right hz.2 t)))
  rw [integral_neg',hg] at hl'
  rw [hg] at hu'
  rw [J,show t+L+log (1-turn n) = t by linarith only [he]]
  have h₁ : 0 ≤ ∫ z in Ioo 0 L, U z (t+z) := integral_nonneg fun _ => hU ..
  have h₂ : 0 ≤ ∫ z in Ioo 0 L, V (t+z) := integral_nonneg fun _ => hV ..
  exact abs_le.mpr ⟨by linarith only [hu',h₁],by linarith only [hl',h₂]⟩

theorem journal_path (hs : StripEntropy S M) (hn : 2 ≤ n) (hL : 0 < L)
    (he : -log (1-turn n) = L) {U : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hU : ∀ z s, 0 ≤ U z s) (hV : ∀ s, 0 ≤ V s)
    (hl : ∀ u, ∀ z ∈ Ioo 0 L, -Edge.flow S n (exp (u+L)) (u+z) ≤ U z (u+z))
    (hu : ∀ q s : ℝ, exp s < q → Edge.flow S n q s ≤ V s)
    (hi : IntegrableOn (fun p : ℝ × ℝ => U p.1 (t+p.1+p.2)) (Ioo 0 L ×ˢ Potential.band k))
    (hj : IntegrableOn (fun p : ℝ × ℝ => V (t+p.1+p.2)) (Ioo 0 L ×ˢ Potential.band k)) :
    IntegrableOn (fun s => J S n (t+L+s)) (Potential.band k) ∧
      (∫ s in Potential.band k, |J S n (t+L+s)|) ≤
        (∫ z in Ioo 0 L, ∫ s in Potential.band k, U z (t+z+s)) +
        (∫ z in Ioo 0 L, ∫ s in Potential.band k, V (t+z+s)) := by
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi hj
  let F (s : ℝ) := (∫ z in Ioo 0 L, U z (t+z+s)) + ∫ z in Ioo 0 L, V (t+z+s)
  have hF : IntegrableOn F (Potential.band k) :=
    hi.integral_prod_right.add hj.integral_prod_right
  have hh : ∀ᵐ s ∂volume.restrict (Potential.band k), |J S n (t+L+s)| ≤ F s := by
    filter_upwards [hi.prod_left_ae,hj.prod_left_ae] with s hi' hj'
    have ha : IntegrableOn (fun z => U z (t+s+z)) (Ioo 0 L) := by
      simp only [add_right_comm t s]
      exact hi'
    have hb : IntegrableOn (fun z => V (t+s+z)) (Ioo 0 L) := by
      simp only [add_right_comm t s]
      exact hj'
    have hm := value hs hn hL he hU hV (hl (t+s)) hu ha hb
    simp only [add_right_comm t s] at hm
    exact hm
  have hm : Measurable (fun s => J S n (t+L+s)) :=
    (measurable_J hs hn).comp (measurable_const.add measurable_id)
  have hd : IntegrableOn (fun s => J S n (t+L+s)) (Potential.band k) :=
    hF.mono' hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hh)
  refine ⟨hd,(integral_mono_ae hd.abs hF hh).trans_eq ?_⟩
  unfold F
  rw [integral_add hi.integral_prod_right hj.integral_prod_right,
    integral_integral_swap (f := fun s z => U z (t+z+s)) hi.swap,
    integral_integral_swap (f := fun s z => V (t+z+s)) hj.swap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
