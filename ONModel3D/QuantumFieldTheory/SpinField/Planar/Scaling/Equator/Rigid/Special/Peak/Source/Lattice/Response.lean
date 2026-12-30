module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Direction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! The directional derivative is measurable in an entire family of
probes. The directional tests need to be continuous only where the
outer integrating weight is nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open NonGaussian Stress.Fixed
open Insertion (pair_derivative response_eq)

variable {X : Type*} [MeasurableSpace X] {F : Frame} {L V : X → Point 2 → ℝ}
    {G : X → ℝ} {W : Point 2 → ℝ}

theorem joint_response (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hW : Continuous W) (hK : HasCompactSupport W)
    (hG : Measurable G) (hL : Measurable (Function.uncurry L))
    (hV : Measurable (Function.uncurry V))
    (hc : ∀ x, G x ≠ 0 → Continuous (L x) ∧ Continuous (V x)) (u v : ℝ) (z : Site) :
    Measurable (fun x => G x * F.response u v z W (L x) (V x)) := by
  let A (r : ℝ) (x : X) := L x + r • V x
  let Y (r : ℝ) (x : X) := F.pair u v z (F.source W (A r x)) (A r x)
  have hm (r : ℝ) : Measurable (Y r) := by
    have ha : Measurable (Function.uncurry (A r)) := hL.add (hV.const_mul r)
    have hs : Measurable (Function.uncurry (fun x => F.source W (A r x))) :=
      joint_source hν ha hW.measurable
    exact joint_pair hν hρ hA hs ha u v z
  refine measurable_of_tendsto_metrizable'
    (f := fun r x => G x * (r⁻¹ * (Y r x - Y 0 x))) (𝓝[>] (0 : ℝ))
    (fun r => hG.mul (measurable_const.mul ((hm r).sub (hm 0)))) (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hg : G x = 0
  · simp only [hg, zero_mul, tendsto_const_nhds]
  obtain ⟨hl, hv⟩ := hc x hg
  have hd : HasDerivAt (fun r => Y r x) (F.response u v z W (L x) (V x)) 0 := by
    rw [response_eq hν hρ hA hW hK hl hv]
    exact pair_derivative hν hρ hA hW hK hl hv u v z
  simpa only [zero_add, smul_eq_mul] using hd.tendsto_slope_zero_right.const_mul (G x)

abbrev Angles := ℝ × Point 2
abbrev Coordinates := Angles × Point 2

theorem length_measurable (t s : ℝ) :
    Measurable (fun v : Coordinates => lengthLog t s v.1.2 v.1.1 v.2) := by
  simp only [lengthLog, U, D, Q, quadratic_dot, dotProduct]
  fun_prop

theorem direction_measurable (t s h : ℝ) :
    Measurable (fun v : Coordinates => direction t s h v.1.2 v.1.1 v.2) := by
  refine (Insertion.kernel_measurable h).comp (f := fun v : Coordinates =>
    path (atPoint s v.1.2) ((chartScale t s v.1.2)⁻¹ • v.2) (-v.1.1) - atPoint s v.1.2) ?_
  simp only [path, atPoint, chartScale, shiftTime, Motion.denominator, D, Q, quadratic_dot, dotProduct]
  fun_prop


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
