module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series.Reading

/-! Two independent expansions for the physical word. Multiplicities in
the second layer use the conjugate order. Neither field is required to
be positive and their supports need not be disjoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge Sector
open Collision.Group (mix)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem mass_counted (v : I → ℝ) : mass g v = counted g v 0 0 0 0 := by
  simp [mass_mean,counted,pairPhase,StatisticalMechanics.PhaseDiagram.XY.re]

theorem mass_mix (v : I → ℝ) :
    mass g v = mix v (fun a b => residual g 1 a b ^ 2) := by
  rw [mass_counted,counted_mix]
  refine congrArg (mix v) (funext fun a => funext fun b => ?_)
  simp only [Group.Pair.joint,zero_add,sq]

theorem mass_add_mix (v w : I → ℝ) :
    mass g (v+w) = mix v (fun c d => mix w (Group.Pair.joint g c d c d)) := by
  rw [mass_counted,counted_two_mix]
  simp only [zero_add]

variable [DecidableEq I]

theorem physical_mix (v : I → ℝ) (P N : List (Bool × I)) :
    physical g v P N = mix v (Group.Pair.joint g
      (fun i => (tags true P).count i) (fun i => (tags true N).count i)
      (fun i => (tags false N).count i) (fun i => (tags false P).count i)) := by
  rw [physical_counted,counted_mix]

theorem physical_add_mix (v w : I → ℝ) (P N : List (Bool × I)) :
    physical g (v+w) P N = mix v (fun c d => mix w (Group.Pair.joint g
      ((fun i => (tags true P).count i) + c) ((fun i => (tags true N).count i) + d)
      ((fun i => (tags false N).count i) + c) ((fun i => (tags false P).count i) + d))) := by
  rw [physical_counted,counted_two_mix]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
