module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Uniform

/-! The finite-ratio alternative at a primary maximum. All bounds
are stated in units of the original thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

structure Sequence (ν : Collision.State) where
  n : ℕ → ℕ
  a : ℕ → Site
  b : ℕ → Site
  N : ℕ → ℝ
  pos : ∀ i, 0 < n i
  late : Tendsto n atTop atTop
  norm : ∀ i, 0 < N i

namespace Sequence

variable (s : Sequence ν)

def β (i : ℕ) := temperature betaChi (Unit.T ν) (s.n i) 1

def law (i : ℕ) := Reheat.row (Unit.T ν) 1 (s.n i)

def l (i : ℕ) := Truncate.IR.response (s.law i) (s.a i) (s.b i) (s.N i)

structure Bounds : Prop where
  mass : Tendsto (fun i => (s.n i:ℝ) * m (s.β i)) atTop (𝓝 0)
  positive : ∀ i, 0 < readCharge (s.law i) (dipole (s.a i) (s.b i))
  reader : ∀ k : ℕ, 1 ≤ k → ∀ᶠ i in atTop, Reader (s.β i) (k*s.n i) (s.l i)
  bound : ∀ k : ℕ, 1 ≤ k → ∃ C > (0:ℝ), ∀ᶠ i in atTop,
    Strong (s.β i) 128 (s.l i) (k*s.n i) C
  bond : ∀ k : ℕ, 1 ≤ k → ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    ∀ z ∈ box (k*s.n i), ∀ j : Fin 3,
      |s.l i (bondValue 2 (z,j))| ≤ ε * Unit.p ν (s.n i)

end Sequence

def Vanish (ν : Collision.State) (P : Sequence ν → Prop) : Prop :=
  ∀ s : Sequence ν, s.Bounds → P s → ∀ K : ℕ, 1 ≤ K → ∀ δ > (0:ℝ), ∀ x y : ℕ → Site,
    (∀ᶠ i in atTop, x i ∈ box (K*s.n i) ∧ y i ∈ box (K*s.n i) ∧
      δ * s.n i ≤ ‖x i-y i‖) →
    Tendsto (fun i => s.l i (cosine (dipole (x i) (y i))) / level (s.β i) (s.n i)^2)
      atTop (𝓝 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
