module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Sum

/-! An exact finite expansion on every original lattice, allowing
signed weights with bounds depending on the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward

open Filter MeasureTheory Critical QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial raw)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open Current.Lattice.Unique (Within outerSpace)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing}
    {O : Set (Point 2)} {a : Block}

open Recovery.Block (Inside)
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Stress.Fixed (IsBoundedObservable)
open Separation.Window (normalized)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ} {Z : ι → Reading}
    {f : SpinTest 2} {n : ℕ}

def mixed (h : Realizes ν S p u Q) (j : ι → ℕ) (Z : ι → Reading)
    (a : Block) (w : ι) :=
  ∫ σ, Z w σ * word a (normalized h (j w) σ) ∂vacuum

theorem integrable_word (h : Realizes ν S p u Q) (hS : IsRawField S)
    {X : Reading} (hx : IsBoundedObservable X) (a : Block) (m : ℕ) :
    Integrable (fun σ => X σ * word a (normalized h m σ)) vacuum := by
  have hy : Continuous (normalized h m) :=
    (lattice_scaled hS (probeUnit ν S p)).continuous _
  have hw : Continuous (fun σ => word a (normalized h m σ)) :=
    continuous_finsetProd _ fun i _ => (continuous_eval_const _).comp hy
  exact (hx.mul (.of_continuous hw)).integrable
    (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi)

theorem powers_eq (h : Realizes ν S p u Q) (hS : IsRawField S)
    (hz : ∀ w, IsBoundedObservable (Z w)) (j : ι → ℕ)
    (f : SpinTest 2) (n : ℕ) (w : ι) :
    powers h j Z f n w = ∑ v : Fin n → Fin 2, mixed h j Z (leg f v) w := by
  unfold powers mixed
  simp_rw [expand,Finset.mul_sum]
  exact integral_finsetSum _ fun _ _ => integrable_word h hS (hz w) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge.Outward
end
