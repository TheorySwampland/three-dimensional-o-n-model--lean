module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Coin
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Retention
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Result

/-! The physical repeated scan on a dyadic torus. The center and the
one-site charge are both set to zero outside the acceptance event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

structure Setup (N : ℕ+) (k R m : ℕ) where
  a : Fin N
  b : Fin N
  hab : a ≠ b
  β : ℝ
  u : ℝ
  s : ℝ
  h : ℝ
  pos : 0 < β
  window : Pressure.Window β a b k u s h
  P : Plan (DyadicTorus k) (R+1)
  valid : P.Valid
  axes : Fin (m+1) ≃ Residual a b

namespace Setup

variable (B : Setup N k R m)

abbrev c := (B.axes 0).val

theorem hca : B.c ≠ B.a := (B.axes 0).property.1
theorem hcb : B.c ≠ B.b := (B.axes 0).property.2

abbrev H := dyadicAction B.β B.a B.b k B.s B.h
abbrev D := pendantData B.β (dyadicProjection k) B.s B.h B.hab
abbrev Space := Sample T (Residual B.a B.b)

theorem cont : Continuous B.H := Variance.continuous_dyadic _ _ _ _ _ _

def stop (ω : Tape T (R+1)) (i : Slot T (R+1)) : Set B.Space :=
  {z | accept B.hab B.H B.P ω (lift B.hab z) i}

def observe (ω : Tape T (R+1)) (i : Slot T (R+1)) (f : (Vertex T → Spin N) → ℝ)
    (σ : Vertex T → Spin N) := look B.hab B.H f (pre B.hab B.H B.P ω i σ) σ

def x (ω : Tape T (R+1)) (i : Slot T (R+1)) :=
  B.observe ω i (coordinate (.inr (B.P.site i)) B.a)

def d (ω : Tape T (R+1)) (i : Slot T (R+1)) :=
  B.observe ω i (fun τ => (τ (.inr (B.P.site i))).val B.a * (τ (.inr (B.P.site i))).val B.c)

def A (ω : Tape T (R+1)) (i : Slot T (R+1)) :=
  B.observe ω i (fun τ => (τ (.inr (B.P.site i))).val B.a ^ 2 - (τ (.inr (B.P.site i))).val B.b ^ 2)

def test : Test T (Residual B.a B.b) (R+1) m where
  plan := B.P
  axes := B.axes
  stop := B.stop
  center ω i := (B.stop ω i).indicator fun z =>
    B.d ω i (lift B.hab z) / B.x ω i (lift B.hab z)
  charge ω i := (B.stop ω i).indicator fun z =>
    B.x ω i (lift B.hab z) ^ 2 / B.A ω i (lift B.hab z)

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
