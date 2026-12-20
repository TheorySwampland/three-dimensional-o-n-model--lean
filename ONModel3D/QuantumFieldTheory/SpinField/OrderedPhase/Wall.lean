module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant

/-! Reflections for constant boundary conditions. A bond is contained
in a closed half-space or has endpoints exchanged by the reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wall

def MapsBonds (θ : Site → Site) : Prop :=
  ∀ e : LatticeBond, ∃ d : LatticeBond,
    (θ e.1 = d.1 ∧ θ (target e) = target d) ∨
    (θ e.1 = target d ∧ θ (target e) = d.1)

def Stable (θ : Site → Site) (Λ : Finset Site) : Prop := ∀ x, θ x ∈ Λ ↔ x ∈ Λ

structure Plane extends Critical.Mirror Site where
  bonds : MapsBonds flip
  separates : ∀ e : LatticeBond, toMirror.SameHalf e.1 (target e) ∨ flip e.1 = target e

def Plane.closedSide (p : Plane) : Set Site := {x | p.flip x ∉ p.side}

variable {N : ℕ+}

def fill (s : Spin N) (Λ : Finset Site) (ω : Pattern N Λ) : SpinConfiguration N :=
  fillRegion Λ (fun _ => s) ω

def energy (s : Spin N) (Λ : Finset Site) (ω : Pattern N Λ) : ℝ :=
  Pressure.energy N (incidentBonds Λ) (fill s Λ ω)

theorem continuous_fill (s : Spin N) (Λ : Finset Site) : Continuous (fill s Λ) :=
  StatisticalMechanics.continuous_fill Λ _

theorem continuous_energy (s : Spin N) (Λ : Finset Site) : Continuous (energy s Λ) :=
  (Pressure.energy N _).continuous.comp (continuous_fill s Λ)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
