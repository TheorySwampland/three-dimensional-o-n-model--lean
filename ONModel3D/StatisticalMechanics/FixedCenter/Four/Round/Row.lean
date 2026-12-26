module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Statement

/-! The small-magnetization scan parameters in center/sequence.md. The
meeting point 1.72 allows fourth-moment control on both signals.
Reserve 0.001 in the exponent of the retained fraction on the second branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

open Set

structure Row where
  b : ℝ
  L : ℝ
  D : ℝ
  e : ℝ
  byTwo : Bool

/-- Exponent of the entrance frequency after the initial stages. -/
def kept (a : ℝ) : ℝ := if a ≤ 1.72 then 12.8 - 6*a else 7.759 - 3*a

def initial (a : ℝ) : ℝ :=
  if a ≤ 1.72 then a + kept a / 2 else 6.4 - 2*a + kept a / 4

def target (a : ℝ) := 8.01 - a - kept a

def threshold (a : ℝ) (n : ℕ) :=
  min (target a) (initial a + 0.09 * n)

def first (a : ℝ) : Row :=
  if a ≤ 1.72 then ⟨12.88 - 2*a, initial a, 0, 12.88 - 2*a, false⟩
  else ⟨8.8 + 2*a, 4.01, 0, 10, true⟩

def second (a : ℝ) : Row :=
  if a ≤ 1.72 then ⟨12.88 - 2*a, initial a, kept a, 12.88 - 2*a, false⟩
  else ⟨9.44, a + 0.0125, 2*a - 3.36, 7.76 + a, false⟩

def third (a : ℝ) : Row :=
  if a ≤ 1.72 then second a
  else ⟨4*a + kept a / 2, initial a, kept a, 4*a + kept a, false⟩

def later (a : ℝ) (n : ℕ) : Row :=
  let L := threshold a (n+1)
  let b := 12.8 + kept a - 2*L
  ⟨b, L, kept a, min (4*a + kept a) (b + kept a/2), false⟩

/-- The final sixteen steps use the same rule for both starts. -/
def program (a : ℝ) : ℕ → Row
  | 0 => first a
  | 1 => second a
  | 2 => third a
  | n+3 => later a n

def amount (u : ℝ) := u ^ (8.005 : ℝ)

def Row.prob (r : Row) (u : ℝ) := u ^ r.b
def Row.cut (r : Row) (u : ℝ) := u ^ r.L
def Row.freq (r : Row) (u : ℝ) := u ^ r.D
def Row.info (r : Row) (u : ℝ) := u ^ (r.e - 0.0002)
def Row.error (r : Row) (u : ℝ) := u ^ (r.e / 2 - 0.0002)
def Row.tail (r : Row) (u a : ℝ) := u ^ (r.e - 0.001 - 4*a)

structure Basic (r : Row) : Prop where
  pos : 1 ≤ r.b
  cut : 0 ≤ r.L
  freq : 0 ≤ r.D
  low : 1 ≤ r.e
  high : r.e ≤ 10
  le : r.e ≤ r.b + r.D / 2

structure Tiny (u : ℝ) : Prop where
  pos : 0 < u
  le : u ≤ 1/2
  small : u ^ (0.0002 : ℝ) ≤ 1/4096

structure Band (u a M h : ℝ) : Prop extends Tiny u where
  range : a ∈ Icc (1.6 : ℝ) 2
  low : u ^ a / 4 ≤ M
  high : M ≤ u ^ a
  field : 0 < h
  product : h*M ≤ 2 * u ^ Q

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
