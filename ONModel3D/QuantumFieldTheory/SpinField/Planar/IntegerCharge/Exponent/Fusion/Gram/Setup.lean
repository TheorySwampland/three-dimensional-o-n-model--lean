module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result

/-! Index two, four, six and eight ordinary spins by their actual legs.
A mediator is a pair of spins. Its Gram entry uses the same four labels
in both copies, with a twelve-spin normalization in all. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision NonGaussian StatisticalMechanics.PhaseDiagram Filter QFTInfra.Foundation
open scoped Topology

variable {I : Type} {ν : State}

abbrev Table (I : Type) := List I → List I → ℝ

def g (A : Table I) (x u : I) := A [x] [u]
def f (A : Table I) (P T : I × I) := A [P.1,P.2] [T.1,T.2]
def j (A : Table I) (P : I × I) (s : I) (Q : I × I) (t : I) :=
  A [P.1,P.2,s] [Q.1,Q.2,t]
def b (A : Table I) (P Q T U : I × I) :=
  A [P.1,P.2,Q.1,Q.2] [T.1,T.2,U.1,U.2]

def entry (A : Table I) (P Q T U : I × I) := f A T U * b A P Q T U

def PSD {ι : Type} (A : ι → ι → ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (x : J → ι) (c : J → ℝ),
    0 ≤ ∑ i, ∑ k, c i * c k * A (x i) (x k)

def lattice (ν : State) : Table Site := fun P N => (siteMoment ν P N).re

def read (ν : State) (z : UnitFn) (k : ℕ) : Table (Point 2) :=
  fun P N => (z (Sample.step k)).val ^ (P.length + N.length) *
    lattice ν (P.map (Quad.site k)) (N.map (Quad.site k))

def physical (ν : State) (z : UnitFn) : Table (Point 2) := Cloud.joint ν z

def Distinct (P Q T U : I × I) :=
  [P.1,P.2,Q.1,Q.2,T.1,T.2,U.1,U.2].Nodup

def Up (A : Table I) (P Q T U : I × I) :=
  b A P Q T U * g A P.1 T.1 ≤
    f A P T * j A Q P.1 U T.1 +
    f A P (T.1,U.1) * j A Q P.1 T U.2 +
    f A P (T.1,U.2) * j A Q P.1 T U.1

def Down (A : Table I) (P Q T U : I × I) :=
  f A P T * f A Q U ≤ b A P Q T U +
    (g A T.1 U.1 * j A P U.2 Q T.2 + g A T.1 U.2 * j A P U.1 Q T.2 +
     g A T.2 U.1 * j A P U.2 Q T.1 + g A T.2 U.2 * j A P U.1 Q T.1)

def Rearrange (A : Table I) (P : I × I) (s : I) (Q : I × I) (t : I) :=
  j A P s Q t * g A P.1 Q.1 ≤
    f A P Q * f A (P.1,s) (Q.1,t) + f A P (Q.1,t) * f A (P.1,s) Q

def Remove (A : Table I) (P : I × I) (s : I) (Q : I × I) (t : I) :=
  j A P s Q t ≤
    g A s t * f A P Q + g A s Q.1 * f A P (t,Q.2) +
      g A s Q.2 * f A P (t,Q.1)

def pairCharge (P : I × I) := XY.evaluation P.1 * XY.evaluation P.2

def Orient (A : XY.Charge I → ℝ) (p : XY.Charge I) :=
  PSD (fun a b : XY.Charge I => A (a/b) * A (p/(a*b)))

theorem lattice_eq (ν : State) (P N : List Site) :
    lattice ν P N = Dipole.corr ν (Bridge.Arm.labels P / Bridge.Arm.labels N) :=
  siteMoment_re ν P N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
end
