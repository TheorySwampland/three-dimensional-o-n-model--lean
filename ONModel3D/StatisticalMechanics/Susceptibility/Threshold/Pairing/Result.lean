module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Estimate
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Scale
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Result

/-! Two high-moment cancellations give three continuum limits. The same
central difference is tested against both the ordinary mean and the
remote linear functional. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction Determinant PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Detect (Row)
open Synchronous (Reading)
open Decay.Chain (node node_limit)
open scoped Topology

variable {β b c : ℝ} {F : ℕ → Frame} {N t : ℕ → ℕ} {X : ℕ → Reading}
    {x z : Point} {d : Fin 3} {r A : ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    {m l : Pair} {f h : Triple}

theorem legBound (hμ : Row β (XY.freeState β)) (hp : AxialPower β) (hs : Scale β F N) :
    LegBound β F N := by
  filter_upwards [eventually_ge_atTop 1] with J hJ p hp'
  obtain ⟨C,_,hC⟩ := Moment.Leg.scale_at hμ hp hs J hJ p (by omega) 0
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi k
  have h := hi k [] le_rfl
  rw [Planar.Stress.Fixed.Construction.Displacement.differences, List.length_nil,
    pow_zero, div_one] at h
  exact h

theorem fixed [NonGaussian.IsBoundaryPhase β] (hμ : Row β (XY.freeState β))
    (hp : AxialPower β) (hs : Scale β F N) (hf : Shifted F N t X)
    (hy : Remote β F N) (hk : Limits β F m l f h)
    (hxz : x ≠ z) (hm : DifferentiableAt ℝ (fun u => m u z) x)
    (hl : DifferentiableAt ℝ (fun u => l u z) x)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (ha : ∀ᶠ j in atTop, 0 < A j ∧ Tendsto (a j) atTop (𝓝 (A j))) (hb : b ≠ c)
    (h₀ : Small β N X d r a false c) (h₁ : Small β N X d r a true b) :
    Fixed m l f h x z (axis d) := by
  have hv : ∀ᶠ j in atTop,
      Tendsto (fun i => node (N i) (r j • axis d)) atTop (𝓝 (r j • axis d)) :=
    .of_forall fun _ => (node_limit _).comp hs.grow
  have hz := legBound hμ hp hs
  have he := axis_ne_zero d
  have hval := (ordinary β N).cancel hμ hp hs hf hxz hr ht hz h₀
  have hdiff := (ordinary β N).cancel hμ hp hs hf hxz hr ht hz h₁
  have hfar := (remote hy).cancel hμ hp hs hf hxz hr ht hz h₁
  exact Fixed.of_pairings hm hl hr ht ha hb
    (hval.value hk.ordinary hk.inserted hxz he hm hr ht ha hv)
    (hdiff.slope hk.ordinary hk.inserted hxz he hr ht hv)
    (hfar.slope hk.remote hk.mixed hxz he hr ht hv)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
