module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Invariance
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Operator
public import Mathlib.LinearAlgebra.Trace

/-! Ordinary and twisted heat traces, with continuous eigenspaces
indexed by the physical energy and the common vacuum normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

/-- Continuous eigenspace at energy E in the vacuum normalization b. -/
abbrev level (N L : ℕ+) (β b E : ℝ) :=
  Module.End.eigenspace (B N L β) ((b * Real.exp (-E) : ℝ) : ℂ)

theorem finite_level (N L : ℕ+) (β : ℝ) (hb : 0 < b) (E : ℝ) :
    Module.Finite ℂ (level N L β b E) :=
  Vacuum.finite_eigenspace N L β (Complex.ofReal_ne_zero.mpr (by positivity))

def block (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t)
    (b E : ℝ) : Module.End ℂ (level N L β b E) :=
  (Vacuum.pullMap u).restrict (fun _ hf => Vacuum.pullMap_mem u hu hk hf)

theorem block_apply (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t)
    (b E : ℝ) (f : level N L β b E) (s : Layer N L) :
    (block u hu hk b E f).val s = f.val (u s) := rfl

/-- Periodic partition at time m, used for m at least two. -/
def partition (N L : ℕ+) (β : ℝ) (m : ℕ) :=
  Large.Charge.cycle (law N L) (K N L β) (m-2)

/-- Ordinary heat trace with the vacuum normalization. -/
def theta (N L : ℕ+) (β b : ℝ) (m : ℕ) := partition N L β m / b^m

/-- Kernel of a positive number m of transfer steps. -/
def power (N L : ℕ+) (β : ℝ) (m : ℕ) :=
  Large.Cylinder.power (law N L) (K N L β) (m-1)

/-- Paired columns with one layer transformed, at total time 2m. -/
def twist (β b : ℝ) (m : ℕ) (u : Layer N L ≃ₜ Layer N L) : ℂ :=
  (∫ s, ∫ v, power N L β m (s, v) * power N L β m (s, u v) ∂law N L ∂law N L) /
    (b : ℂ) ^ (2*m)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
