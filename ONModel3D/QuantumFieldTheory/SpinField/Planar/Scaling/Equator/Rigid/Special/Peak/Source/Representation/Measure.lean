module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Recover
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Working off the collision set makes each secant measurable, including the extension by the fixed cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

variable {P : LengthPair} {d T ε : ℝ}

theorem slope_derivative (hp : DifferentiablePair P) (hd : d ≠ 0) (hT : 0 < T)
    {z : Point 2} (hz : z ≠ 0) {f : Point 2 → ℝ} (hf : SmoothTest f) :
    HasDerivAt (Cap.profile (unitField P d) d T z f)
      (Cap.slope (unitField P d) d T z f) 0 := by
  have hs : DifferentiableAt ℝ (Cap.surface (unitField P d) d T z f f) ((0:ℝ),0) := by
    rw [surface_eq P hd hT]
    exact hp z hz _ _ _ hf hf
  have he := DifferentiableAt.comp (g := Cap.surface (unitField P d) d T z f f) (f := fun x : ℝ => (x, (0:ℝ))) 0 hs (differentiableAt_id.prodMk (differentiableAt_const _))
  have hj : Cap.surface (unitField P d) d T z f f ∘ (fun x : ℝ => (x,(0:ℝ))) =
      Cap.profile (unitField P d) d T z f := by
    funext t
    simp only [Function.comp_apply,Cap.surface,zero_mul,add_zero,Cap.profile]
  rw [hj] at he
  exact he.hasDerivAt

theorem measurable_reading {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {V : X → Point 2 → ℝ} {y : X → Point 2}
    (hp : DifferentiablePair P) (hd : d ≠ 0) (hT : 0 < T) (hε : 0 < ε)
    (hy : Continuous y) (hv : ∀ p, SmoothTest (V p))
    (hc : ∀ s, ContinuousOn (fun p => Cap.profile (unitField P d) d T (y p) (V p) s)
      {p | y p ≠ 0}) :
    Measurable (fun p => reading P d T ε (y p) (V p)) := by
  classical
  let S := {p | y p ≠ 0}
  let R (s : ℝ) := S.piecewise (fun p => Cap.profile (unitField P d) d T (y p) (V p) s) 0
  have hm (s : ℝ) : Measurable (R s) :=
    (hc s).measurable_piecewise continuous_zero.continuousOn
      (hy.isOpen_preimage _ isClosed_singleton.isOpen_compl).measurableSet
  refine measurable_of_tendsto_metrizable'
    (f := fun s p => Cap.outside ε (y p) * (s⁻¹ * (R s p - R 0 p))) (𝓝[>] (0:ℝ))
    (fun s => ((Cap.outside_measurable ε).comp hy.measurable).mul
      (measurable_const.mul ((hm s).sub (hm 0)))) (tendsto_pi_nhds.mpr fun p => ?_)
  by_cases h : y p = 0
  · have he := Cap.outside_zero (z := 0) hε (by rw [Cap.chord_self]; exact hε.le)
    simp only [reading,h,he,zero_mul,tendsto_const_nhds]
  have hn : p ∈ S := h
  simpa only [R,Set.piecewise,ite_eq_left hn,reading,zero_add,smul_eq_mul] using
    (slope_derivative hp hd hT h (hv p)).tendsto_slope_zero_right.const_mul (Cap.outside ε (y p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
