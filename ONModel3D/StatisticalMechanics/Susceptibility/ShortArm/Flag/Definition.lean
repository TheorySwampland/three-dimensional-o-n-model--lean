module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition
public import Mathlib.Logic.Relation

/-! Internal bond tests use only the first part of an open path up to
the inner wall. A configuration of marks is identified with the finite
set of bonds that opened. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

open ExternalField
open Decay (target)

abbrev Bond := Site × Fin 3

def bonds (Λ : Finset Site) : Finset Bond :=
  (incidentBonds Λ).filter fun b => b.1 ∈ Λ ∧ target b ∈ Λ

def conn (A : Finset Bond) : Site → Site → Prop :=
  Relation.EqvGen fun x y => ∃ e ∈ A, x = e.1 ∧ y = target e

def hit (A : Finset Bond) (x : Site) (S : Finset Site) : Prop :=
  ∃ y ∈ S, conn A x y

open Classical in
def arm (x : Site) (S : Finset Site) (A : Finset Bond) : ℝ :=
  if hit A x S then 1 else 0

def prob (β : ℝ) (t : Site → ℝ) (e : Bond) : ℝ :=
  1 - Real.exp (-(2 * β * max (t e.1 * t (target e)) 0))

def weight (β : ℝ) (B : Finset Bond) (t : Site → ℝ) (A : Finset Bond) : ℝ :=
  ∏ e ∈ B, if e ∈ A then prob β t e else 1 - prob β t e

def draw (β : ℝ) (B : Finset Bond) (t : Site → ℝ) (F : Finset Bond → ℝ) :=
  ∑ A ∈ B.powerset, weight β B t A * F A

variable {N : ℕ+} {Λ : Finset Site}

def axis (a : Fin N) (σ : Pattern N Λ) (x : Site) : ℝ :=
  if hx : x ∈ Λ then (σ ⟨x,hx⟩).val a else 0

def test (β : ℝ) (a : Fin N) (Λ : Finset Site) (F : Finset Bond → ℝ)
    (σ : Pattern N Λ) := draw β (bonds Λ) (axis a σ) F

def reach (β : ℝ) (a : Fin N) (r : ℕ) (x : Site) :=
  test β a (box r) (arm x (Wire.wall r))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
end
