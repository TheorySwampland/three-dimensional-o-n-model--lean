module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Sequence

/-! A finite-depth marker as a fixed continuous function of
the magnetic field. The representation is required at each fixed
integer translate and is independent of the comparison depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Filter Critical Scaling StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Letter
open scoped Topology
local notation "Ω" => SpinConfiguration 2

def Row.localCell (X : Row) : Prop :=
  X.compact ∧ ∀ j x, 1/2 < ‖x‖ → X.test j x = 0

def Row.bounded (X : Row) : Prop := ∀ ω, |X.apply ω| ≤ 1

def Row.shifted (X : Row) (i : Site) :=
  X.map (SchwartzMap.compSubConstCLM ℝ (embed i))

def sample (ν : State) (S : LatticeFamily) (l : ℕ) (σ : Ω) : Field 2 :=
  Bump.scale ν l • S (Bump.mesh l) σ

structure Visit (ν : State) (S : LatticeFamily) (l : Filter ℕ) (L : ℕ → ℕ)
    (F : ℕ → Ω → ℝ) (X : Row) : Prop where
  localCell : X.localCell
  bounded : X.bounded
  translated : ∀ i : Site, Tendsto (fun k =>
    ∫ σ, (F k (shift (center 0 (L k) i) σ) -
      (X.shifted i).apply (sample ν S (L k) σ))^2 ∂ν.toMeasure) l (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
