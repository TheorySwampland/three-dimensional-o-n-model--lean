module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Axis

/-! A marked path with an additional weight on the spin vectors. The weight is carried by the unmarked part of the configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable (J h) (g : (V → SpinSpace N) → ℝ)

/-- Shell with a weight on the spins left after erasing the marked path. -/
def weighted (f : (V → SpinSpace N) → ℝ) := shell J h fun y => f y * g y

def mass := shell J h g

def through (i j : V) := path J (Mark.pin (mass J h g) j) i

def kernel (i j : V) := through J h g i j 1 / mass J h g 1

variable {J h g}

omit [DecidableEq V] in
theorem weighted_one : weighted J h g (fun _ => 1) = mass J h g := by
  simp [weighted,mass]

omit [DecidableEq V] in
theorem continuous_mass (hc : Continuous g) : Continuous (mass J h g) :=
  continuous_shell hc

omit [DecidableEq V] in
theorem continuous_weighted (hc : Continuous g) {f : (V → SpinSpace N) → ℝ}
    (hf : Continuous f) : Continuous (weighted J h g f) :=
  continuous_shell (hf.mul hc)

theorem continuous_source (hc : Continuous g) (j i : V) :
    Continuous (Mark.pin (mass J h g) j i) :=
  Mark.continuous_pin (continuous_mass hc) j i

theorem continuous_through (hc : Continuous g) (i j : V) :
    Continuous (through J h g i j) :=
  continuous_path (continuous_source hc j) i

theorem through_swap (hJ : ∀ x y, J x y = J y x) (hc : Continuous g) (i j : V) (r : V → ℝ) :
    through J h g i j r = through J h g j i r :=
  congrFun (Mark.path_swap hJ (continuous_mass hc) i j) r

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
