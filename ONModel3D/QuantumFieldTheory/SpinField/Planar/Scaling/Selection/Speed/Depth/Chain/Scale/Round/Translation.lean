module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical MeasureTheory Observation
open Stress.Fixed.Construction.Mesh.Root (embed)
open LineDeriv (lineDerivOp)

/-- Translating a test adds a directional term to its logarithmic derivative. -/
theorem generator_shifted (i : Site) (ψ : RealTest) :
    generator (Seed.shifted i ψ) = Seed.shifted i (generator ψ - lineDerivOp (embed i) ψ) := by
  have hshift (f : RealTest) : ⇑(Seed.shifted i f) = fun u => f (u - embed i) := by
    funext u
    rw [Seed.shifted, SchwartzMap.compSubConstCLM_apply]
    rfl
  apply SchwartzMap.ext
  intro u
  calc
    _ = -3 * ψ (u - embed i) - fderiv ℝ ψ (u - embed i) u := by
      rw [generator_apply, hshift, fderiv_comp_sub]
    _ = _ := by
      rw [hshift]
      dsimp only
      rw [sub_apply, generator_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        (fderiv ℝ ψ (u - embed i)).map_sub]
      ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem velocity_shifted (d : Spacing) (i : Site) (j : Fin 2) (ψ : RealTest)
    (x : ℝ) (σ : SpinConfiguration 2) :
    Seed.velocity ν S p d j (Seed.shifted i ψ) x σ =
      Seed.input ν S p d j (Seed.shifted i (generator ψ)) x σ -
        rate (law ν S (probeUnit ν S p) (Speed.spacing x)) p *
          Seed.input ν S p d j (Seed.shifted i ψ) x σ -
        Seed.input ν S p d j (Seed.shifted i (lineDerivOp (embed i) ψ)) x σ := by
  have hsub (f g : RealTest) :
      Seed.input ν S p d j (Seed.shifted i (f - g)) x σ =
        Seed.input ν S p d j (Seed.shifted i f) x σ -
          Seed.input ν S p d j (Seed.shifted i g) x σ := by
    simp only [Seed.input, Observation.sample, Seed.shifted, componentTest, map_sub, mul_sub]
  rw [Seed.velocity, generator_shifted, hsub]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
