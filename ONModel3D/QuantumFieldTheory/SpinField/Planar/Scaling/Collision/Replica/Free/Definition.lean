module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free

/-! The same two independent free samples are used at every spacing.
A dose has finite support, with either sign allowed at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open NonGaussian MeasureTheory StatisticalMechanics.PhaseDiagram

abbrev Dose := Site →₀ ℝ
abbrev Legs := List (Bool × Site)

def angles (s : Reflect.Pair) : Sample Site :=
  (fun x => XY.point (s.1 x), fun x => XY.point (s.2 x))

def restrict (Λ : Finset Site) (s : Sample Site) : Sample ↥Λ :=
  (fun i => s.1 i.val, fun i => s.2 i.val)

def field (Λ : Finset Site) (v : Dose) (i : ↥Λ) : ℝ := v i.val

def cast (Λ : Finset Site) (p : List (Bool × ↥Λ)) : Legs :=
  p.map (fun x => (x.1,x.2.val))

def trim (Λ : Finset Site) (p : Legs) : List (Bool × ↥Λ) :=
  p.filterMap (fun x => if h : x.2 ∈ Λ then some (x.1,⟨x.2,h⟩) else none)

def Inside (Λ : Finset Site) (p : Legs) : Prop := ∀ x ∈ p, x.2 ∈ Λ

def mean (ν : State) (F : Sample Site → ℝ) : ℝ :=
  ∫ s, F (angles s) ∂ν.toMeasure.prod ν.toMeasure

def action (v : Dose) (s : Sample Site) : ℝ :=
  ∑ i ∈ v.support, v i * overlap s i

def tilt (v : Dose) (s : Sample Site) := Real.exp (action v s)

def physical (ν : State) (v : Dose) (p n : Legs) : ℝ :=
  mean ν fun s => word (spin s) p n * tilt v s

def observed (ν : State) (v : Dose) (p n : Legs) : ℝ :=
  mean ν fun s => word (folded s) p n * tilt v s

def mass (ν : State) (v : Dose) : ℝ := physical ν v [] []

def linear (ν : State) (v w : Dose) (p n : Legs) : ℝ :=
  physical ν v p n + ∑ i ∈ w.support, w i * ∑ l : Bool,
    physical ν v ((l,i)::p) ((!l,i)::n)

def block (ν : State) (v : Dose) (p n : List Site) (F : Sample Site → ℝ) : ℝ :=
  mean ν fun s => word (folded s) (p.map (Prod.mk true)) (n.map (Prod.mk true)) * tilt v s * F s

abbrev graph (Λ : Finset Site) := Bridge.freeGraph NonGaussian.Threshold.betaChi_pos.le Λ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
end
