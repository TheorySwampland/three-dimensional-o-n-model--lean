module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-! Finiteness and decay of physical charges from the three finite margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped Pointwise

open MeasureTheory Metric PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Isolated (ExteriorFinite)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D w h K : ℝ} {X Y B C : Set ℂ}


open scoped Topology

variable [TopologicalSpace.SeparableSpace H] (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hr : PlanarRigid Ω (planeNet N))
    (hc : CircleCover (planeNet N) 1) (ho : Notch.Outer (planeNet N))
    (hp : Pairs Ω (planeNet N) t V) (he : Enlargement Ω (planeNet N) t V)

include hν ht hV hΩ hm hr hc ho hp he

theorem large (hw : 0 < w) (hh : 0 < h) (hW : w < W) (hD : h < D) :
    chargeAt Ω (planeNet N (above 0)).commutant (planeNet N (rectangle (-W) W D)).commutant
      (planeNet N (rectangle (-w) w h)) ≠ ⊤ := by
  obtain ⟨w',hw₀,hw₁⟩ := exists_between hW
  obtain ⟨h',hh₀,hh₁⟩ := exists_between hD
  obtain ⟨K,_,hk⟩ := Light.one_large hν hw hh hw₀ hh₀
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (charge hν ht hV hΩ hm hr hc ho hp he hw₀.le hh₀.le (hw.trans hw₀) (hh.trans hh₀)
      hw₁ hh₁ hk)

theorem thin (hw : 0 < w) (hW : w < W) {d e : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (h₀ : ∀ n, 0 < e n) (h₁ : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => chargeAt Ω (planeNet N (above 0)).commutant
      (planeNet N (rectangle (-W) W (d n))).commutant
      (planeNet N (rectangle (-w) w (e n)))) atTop (𝓝 0) := by
  obtain ⟨w',hw₀,hw₁⟩ := exists_between hW
  have hw' := hw.trans hw₀
  obtain ⟨δ,K,hδ,_,hk⟩ := Light.one_thin hν hw hw₀ (show (1/2:ℝ) < 1 by norm_num)
  have hv : Tendsto (fun n => e n / w') atTop (𝓝 0) := by
    simpa only [zero_div] using h₁.div_const w'
  have hv' := ENNReal.tendsto_ofReal
    ((hv.rpow_const_nhds_zero (show (0:ℝ) < 1/2 by norm_num)).const_mul K)
  rw [mul_zero,ENNReal.ofReal_zero] at hv'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hd.eventually (eventually_gt_atTop w'),h₁.eventually_lt_const hw',
    h₁.eventually_lt_const (mul_pos hδ hw')] with n hdn hen hδn
  apply charge hν ht hV hΩ hm hr hc ho hp he hw₀.le hen.le hw' hw' hw₁ hdn
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr'
  exact hk _ _ (h₀ n) hδn.le hr'

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
