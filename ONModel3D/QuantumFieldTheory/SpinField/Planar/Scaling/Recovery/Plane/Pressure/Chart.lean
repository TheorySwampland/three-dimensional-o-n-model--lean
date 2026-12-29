module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Torus.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Lattice

/-! Cut a periodic graph down to the bonds inside a fixed lattice chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

def place (p : Site →+ T) (c : T) (x : Site) : T := c + p x

def chart (p : Site →+ T) (c : T) (Ω : Finset Site) (x : ↥Ω) : T := place p c x.val

def slot (p : Site →+ T) (c : T) (e : LatticeBond) : T × Fin 3 :=
  (place p c e.1,e.2)

def support (p : Site →+ T) (c : T) (Ω : Finset Site) :=
  (internalBonds Ω).image (slot p c)

def retained (p : Site →+ T) (c : T) (Ω : Finset Site) (A : Finset T) :=
  (internalBonds Ω).filter fun e => place p c e.1 ∈ A

def innerBond (p : Site →+ T) (c : T) (Ω : Finset Site) (A : Finset T) (e : T × Fin 3) : ℝ :=
  if e ∈ support p c Ω then bond A e else 0

def outerBond (p : Site →+ T) (c : T) (Ω : Finset Site) (A : Finset T) (e : T × Fin 3) : ℝ :=
  if e ∈ support p c Ω then 0 else bond A e


def total {Ω : Finset Site} (o : ↥Ω) (E : Finset LatticeBond) : ℝ :=
  ∫ z, Tube.weight betaChi o E z ∂XY.product ↥Ω

theorem total_pos {Ω : Finset Site} (o : ↥Ω) (E : Finset LatticeBond) : 0 < total o E :=
  LayerBridge.Twist.total_pos (continuous_graphWeight _ _ _) (fun _ => Real.exp_pos _)

omit [Fintype T] [DecidableEq T] in
theorem tip_slot (p : Site →+ T) (c : T) (e : LatticeBond) :
    tip p (slot p c e) = place p c (target e) := by
  simp only [tip,slot,place,target,map_add,add_assoc]

omit [Fintype T] [DecidableEq T] in
theorem chart_injective {p : Site →+ T} {Ω : Finset Site} (c : T)
    (h : Set.InjOn p (Ω : Set Site)) : Function.Injective (chart p c Ω) := by
  intro x y he
  exact Subtype.ext (h x.property y.property (add_left_cancel he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
end
