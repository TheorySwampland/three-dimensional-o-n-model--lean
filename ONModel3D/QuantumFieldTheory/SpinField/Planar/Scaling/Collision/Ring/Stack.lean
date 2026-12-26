module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Plan

/-! A stack is indexed in increasing order of radius. One can add
a shell at the inner end while keeping the older readings unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Replica
open Free (Legs)

structure Stack where
  length : ℕ
  radius : Fin length → ℝ
  zone : Fin length → Zone
  dose : Fin length → ℝ

namespace Stack

def empty : Stack := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def push (S : Stack) (r : ℝ) (D : Zone) (t : ℝ) : Stack :=
  ⟨S.length+1, Fin.cons r S.radius, Fin.cons D S.zone, Fin.cons t S.dose⟩

def Valid (S : Stack) (Δ C M T η : ℝ) :=
  Plan Δ C M T η S.radius S.zone S.dose

def Strong (S : Stack) (Δ C M T η : ℝ) :=
  Paired Δ C M T η S.radius S.zone S.dose

def ValidAt (S : Stack) (Γ : Gauge) (C M T η : ℝ) :=
  PlanAt Γ C M T η S.radius S.zone S.dose

def StrongAt (S : Stack) (Γ : Gauge) (C M T η : ℝ) :=
  PairedAt Γ C M T η S.radius S.zone S.dose

variable {S : Stack} {Δ C M T η : ℝ}

theorem Valid.general (h : S.Valid Δ C M T η) : S.ValidAt (homogeneous Δ) C M T η :=
  Plan.general h

theorem ValidAt.original (h : S.ValidAt (homogeneous Δ) C M T η) : S.Valid Δ C M T η :=
  PlanAt.original h

theorem Strong.general (h : S.Strong Δ C M T η) : S.StrongAt (homogeneous Δ) C M T η :=
  Paired.general h

theorem StrongAt.original (h : S.StrongAt (homogeneous Δ) C M T η) : S.Strong Δ C M T η :=
  PairedAt.original h

def total (S : Stack) (M : ℝ) := ∑ j, cost M S.dose j

def field (S : Stack) (z : UnitFn) (n : ℕ) := fields S.zone z n S.dose

def read (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (P N : Legs) :=
  scaled ν z n (S.field z n) Finset.univ P N

def mark (S : Stack) (ν : State) (z : UnitFn) (n : ℕ) (P N : Legs) (i : Site) :=
  marked ν z n (S.field z n) Finset.univ P N i

end Stack
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
