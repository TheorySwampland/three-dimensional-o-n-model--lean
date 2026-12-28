module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
public import ONModel3D.StatisticalMechanics.Translation

/-!
# Two angular fields on finite sets

The first field points along the first coordinate, and the orientation
of the second is allowed to vary over the circle. Integrating its first
harmonic measures the angular correlation of two free ghost spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

/-- Projection sum along the specified angular direction. -/
def source (B : Finset Site) (u : Circle) : Observable :=
  fun σ => ∑ a ∈ B, XY.re (XY.point (σ a) / u)

/-- A finite positive field of constant strength on a block. -/
def soft (t : ℝ) (B : Finset Site) (u : Circle) : Observable :=
  fun σ => Real.exp (t * source B u σ)

/-- The unnormalized partition for the two fields. -/
def joint (t : ℝ) (D B A : Finset Site) (u : Circle) : ℝ :=
  ∫ η, ONModel3D.weight betaChi D 0 η *
    (soft t B 1 (fillRegion D XY.aligned η) * soft t A u (fillRegion D XY.aligned η))
      ∂reference 2 D

/-- The same two fields in a probability law. -/
def moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (B A : Finset Site) (u : Circle) : ℝ :=
  ∫ σ, soft t B 1 σ * soft t A u σ ∂ν.toMeasure

theorem source_continuous (B : Finset Site) (u : Circle) : Continuous (source B u) :=
  continuous_finsetSum _ fun a _ =>
    XY.continuous_re.comp ((XY.point.continuous.comp (continuous_apply a)).div' continuous_const)

theorem soft_continuous (t : ℝ) (B : Finset Site) (u : Circle) : Continuous (soft t B u) :=
  ((source_continuous B u).const_mul t).rexp

theorem soft_bounded (t : ℝ) (B : Finset Site) (u : Circle) :
    IsBoundedObservable (soft t B u) := .of_continuous (soft_continuous t B u)

theorem soft_dependsOn (t : ℝ) (B : Finset Site) (u : Circle) :
    DependsOn (soft t B u) (B : Set Site) := by
  intro σ τ h
  refine congrArg (fun w => Real.exp (t*w)) (Finset.sum_congr rfl fun a ha => ?_)
  rw [h _ ha]

theorem soft_move (t : ℝ) (B : Finset Site) (u : Circle) (x : Site) (σ : SpinConfiguration 2) :
    soft t (move x B) u σ = soft t B u (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
  rw [soft, source, move, Finset.sum_map]
  rfl

theorem soft_pos (t : ℝ) (B : Finset Site) (u : Circle) (σ : SpinConfiguration 2) :
    0 < soft t B u σ := Real.exp_pos _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
