module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! On the original mesh, any vanishing dose has vanishing effect
at every interior nonzero displacement. A common modulus on the two
temperature rows transports an averaged estimate to the given site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Dose (OneArm Forest)
open QFTInfra.Foundation (Point)
open Reheat (row)
open Stress (position)
open Equator.Rigid (factor calibration)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {u : ℕ → ℕ} {s : ℕ → ℝ} {x : ℕ → Site} {X : Point 2}

theorem small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto T atTop atTop) (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν T M)
    (hu : Tendsto u atTop atTop) (hu' : ∀ i, 0 < u i) (hs : Tendsto s atTop (𝓝[≥] 0))
    (hX : X ≠ 0) (hn : ‖X‖ < 1)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu' i)) (x i)) atTop (𝓝 X)) :
    Tendsto (fun i => factor ν S p (u i) (hu' i) *
      (twoPoint ν (x i) - twoPoint (row T (s i) (u i)) (x i))) atTop (𝓝 0) := by
  let a (i) := reciprocal (u i) (hu' i)
  let β (i) := temperature betaChi T (u i) (s i)
  have hl : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hu)
  have hβ : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi := by
    obtain ⟨hs',hpos⟩ := tendsto_nhdsWithin_iff.mp hs
    filter_upwards [Ring.eventually_band (u := u) NonGaussian.Threshold.betaChi_pos (hT.comp hu) 1,
      hpos,hs'.eventually_le_const zero_lt_one] with i hi hi' hj
    have hh := hi (s i) ⟨hi',hj⟩
    exact ⟨(half_pos NonGaussian.Threshold.betaChi_pos).trans_le (hh.1.trans hh.2.1),hh.2.2⟩
  have hb : ∀ᶠ _i : ℕ in atTop, betaChi ∈ Set.Ioc 0 betaChi :=
    Eventually.of_forall fun _ => ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  obtain ⟨_,U,_,hU,hc⟩ := calibration hν hS hp
  have hw := Dose.whole_zero hν hT ha hf hu hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/4 := by positivity
  obtain ⟨d₁,hd₁,h₁⟩ := Reheat.near hν hS hp hl (β := fun _ => betaChi) hb hX hx he
  obtain ⟨d₂,hd₂,h₂⟩ := Reheat.near hν hS hp hl hβ hX hx he
  let ρ := min (1-‖X‖) (min d₁ d₂) / 2
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.mpr hn) (lt_min hd₁ hd₂))
  have hr : 2*ρ ≤ min (1-‖X‖) (min d₁ d₂) := (mul_div_cancel₀ _ two_ne_zero).le
  have hh : ‖X‖ + 2*ρ ≤ 1 := by linarith only [hr.trans (min_le_left _ _)]
  have hw' := hw.abs
  rw [abs_zero] at hw'
  filter_upwards [hc u hu' hu,hβ,h₁,h₂,
    (tendsto_iff_dist_tendsto_zero.mp hx).eventually_le_const hρ,
    hw'.eventually_le_const (show 0 < ρ^3 * (ε/4) / U by positivity)]
    with i hi hiβ hi₁ hi₂ hxi hwi
  obtain ⟨y,hy,hy'⟩ := find hν hiβ (hu' i) hρ hh hxi he hU hi.2 hwi
  have hc₁ := hi₁ y (hy.trans ((hr.trans (min_le_right _ _)).trans (min_le_left _ _)))
  have hc₂ := hi₂ y (hy.trans ((hr.trans (min_le_right _ _)).trans (min_le_right _ _)))
  rw [← free_unique hν NonGaussian.Threshold.free_at_chi] at hc₁
  have hm (d : Site) : spinTwoPoint (XY.freeState (β i)) d ≤ spinTwoPoint ν d := by
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact PhaseDiagram.Threshold.free_twoPoint_mono hiβ.1.le hiβ.2 d
  change dist ((probeUnit ν S p (a i)).val ^ 2 *
    (spinTwoPoint ν (x i) - spinTwoPoint (XY.freeState (β i)) (x i))) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hm (x i))))]
  change (probeUnit ν S p (a i)).val ^ 2 *
    (spinTwoPoint ν y - spinTwoPoint (XY.freeState (β i)) y) ≤ ε/4 at hy'
  linarith only [hy',(abs_le.mp hc₁).1,(abs_le.mp hc₂).2,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
