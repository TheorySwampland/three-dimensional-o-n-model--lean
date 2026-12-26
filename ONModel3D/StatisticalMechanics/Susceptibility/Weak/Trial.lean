module

public import ONModel3D.StatisticalMechanics.Susceptibility.Response.Compare
public import ONModel3D.StatisticalMechanics.Susceptibility.Parameter.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Derivative

/-! Parameters of the weak-field test at a prescribed octave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}
open Response (volume form near far J tailSq shell cost)
open Annulus (width)
open Parameter (δ)

variable {A : ℝ}

/-- A fixed scale, period, auxiliary field amplitude and background. -/
structure Trial (N : ℕ+) (β s : ℝ) (n a : ℕ) (L : Side) where
  i : Fin N
  j : Fin N
  k : Fin N
  l : Fin N
  h : ℝ
  axes : Torus.Axes i j k l
  pos : 0 < β
  field : h ∈ Set.Ioc (0 : ℝ) 1
  scale : Parameter.Bounds s n
  hn : 2 ≤ n
  lower : 4 * width s ≤ (a : ℝ)
  upper : (a : ℝ) ≤ s
  size : 2*n ≤ L.val
  period : 64*a ∣ L.val

namespace Trial

variable (P : Trial N β s n a L)

def data := Torus.background P.axes P.pos P.field

def graph := frame P.data L

def K : Cube L → ℝ := torusKernel P.i P.j β P.h (project L)

def φ := Profile.pull P.period (Profile.ramp a (width s))

def b := Profile.pull P.period (Profile.probe a (Parameter.ε s))

def weightAt (x : Cube L) := P.b (x 0)

def f := Parameter.v s • P.weightAt

def T := P.graph.T P.f

def inner := Profile.strip P.period a ((a:ℝ)-1)

def outer := Profile.strip P.period a a

theorem shift (x y : Cube L) : P.graph.K x y = P.K (y-x) :=
  Torus.background_K P.axes P.pos P.field x y

theorem row (x : Cube L) : (∑ y, P.graph.K x y) = ∑ z, P.K z :=
  Torus.background_row P.axes P.pos P.field x

theorem K_nonneg : 0 ≤ P.K := fun z => Kernel.torus_nonneg P.axes.ij P.pos.le z

theorem weight (z : ZMod L.val) : Parameter.ε s ≤ P.b z ∧ P.b z ≤ 1 :=
  Profile.probe_range _ P.scale.ε_le _

theorem nonneg (z : ZMod L.val) : 0 ≤ P.b z := P.scale.ε_pos.le.trans (P.weight z).1

theorem range (z : ZMod L.val) : 0 ≤ P.φ z ∧ P.φ z ≤ width s :=
  ⟨le_min (le_max_right _ _) P.scale.width_pos.le,min_le_right _ _⟩

theorem T_nonneg (x y : Cube L) : 0 ≤ P.T x y := Probe.T_nonneg _ _ x y

include P in
theorem a_pos : 0 < a := by
  exact_mod_cast (mul_pos (by norm_num : (0:ℝ) < 4) P.scale.width_pos).trans_le P.lower

include P in
theorem nz : NeZero (64*a) := ⟨(Nat.mul_pos (by decide) P.a_pos).ne'⟩

end Trial

structure Small (P : Trial N β s n a L) (A : ℝ) : Prop where
  mass : (∑ z, P.K z) ≤ 2*s
  moment : (∑ z, (radius z:ℝ)^2 * P.K z) ≤ A*s*(width s)^2
  near : J n P.K ≤ A*(s/Real.log s)
  far : tailSq n P.K ≤ A*(s^2/(n:ℝ)^3)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end
