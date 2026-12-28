module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Average
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
public import Mathlib.Data.ZMod.Basic

/-!
# A free cross-section with a periodic longitudinal coordinate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology


open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

abbrev Time (L : ℕ) := ZMod (2*L)
abbrev Vertex (L : ℕ) (B : Type) := Time L × B
abbrev Edge (L : ℕ) (B H : Type) := Time L × (B ⊕ H)
abbrev SpinTable (L : ℕ) (B : Type) := Vertex L B → Circle

variable {B H : Type} {L : ℕ}

def start (u : H → B) (e : Edge L B H) : Vertex L B :=
  (e.1, Sum.elim id u e.2)

def stop (v : H → B) (e : Edge L B H) : Vertex L B :=
  Sum.elim (fun z => (e.1+1,z)) (fun h => (e.1,v h)) e.2

def current (β : ℝ) (t : Time L) (z : B) (σ : SpinTable L B) : ℝ :=
  -β * XY.im (σ (t,z) / σ (t+1,z))

def D (β : ℝ) (t : Time L) (z : B) (σ : SpinTable L B) : ℝ :=
  current β (t-1) z σ + current β t z σ

variable [Fintype B] [Fintype H]

def V (β : ℝ) (t : Time L) (a : B → ℝ) (σ : SpinTable L B) : ℝ :=
  ∑ z, a z * D β t z σ

def weight (L : ℕ) [NeZero L] (u v : H → B) (β : ℝ) (σ : SpinTable L B) : ℝ :=
  Twist.graphWeight (start (L := L) u) (stop v) (fun _ => β) σ

def pair [NeZero L] (u v : H → B) (β : ℝ) (t s : Time L) (z w : B) : ℝ :=
  -Twist.average (weight L u v β) (fun σ => D β t z σ * D β s w σ)

def K [NeZero L] (u v : H → B) (β : ℝ) (d : Time L) (a b : B → ℝ) : ℝ :=
  -Twist.average (weight L u v β) (fun σ => V β 0 a σ * V β d b σ)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
