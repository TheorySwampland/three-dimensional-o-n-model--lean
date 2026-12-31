module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement

/-! At a fixed physical radius, exterior magnetic words test a lattice
observable against a proposed radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Planar Planar.Scaling Thermal
open Uniqueness.Rank.Radial.Wall
open Equator.Rigid (normalizedKernel)
open Stress.Shear.Net.Window (radial)
open Stress.Multiple.Expansion.Window (Word)
open scoped InnerProductSpace Topology

def Observed (ν : Bond.State) {S : LatticeFamily} (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) {u : ℕ → ℕ}
    (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (t : Spacing)
    (Y : ℕ → Bond.Observable) (x : Read.space Q Δ) : Prop :=
  ∀ w : Word, let a := Read.atom w
    Tendsto (fun i => ∫ σ, Y i σ *
    Read.observation ν hS f Q Δ t a (hu i) σ ∂ν.toMeasure) (p : Filter ℕ)
      (𝓝 ⟪x,radial (normalizedKernel Q) Δ a.val⟫_ℝ)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
end
