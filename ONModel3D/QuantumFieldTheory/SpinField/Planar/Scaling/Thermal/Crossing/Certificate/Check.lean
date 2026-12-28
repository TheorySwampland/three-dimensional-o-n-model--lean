module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Polynomial

/-! Finite arithmetic of the crossing test. Homogeneous linear forms allow
closed energy intervals and the final half-line to use the same expansion.
We retain the rational and irrational coordinates separately. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

/-- The two linear forms are aX+bY and cX+dY. -/
structure Form where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- Coefficient of X^(k-n) Y^n. Multiply i copies of the first form,
then k-i copies of the second one. -/
def weight (A : Form) (i : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
    (if k < i then A.a else A.c) * weight A i k n +
    (if n = 0 then 0 else (if k < i then A.b else A.d) * weight A i k (n-1))

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => total f k + f k

def splitSum (f : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | k + 1 =>
    let p := splitSum f k
    if k % 2 = 0 then (p.1 + f k, p.2) else (p.1, p.2 + f k)

/-- Strict positivity of x+y√2 by signed integer comparisons. -/
def positive : ℤ × ℤ → Bool
  | (.ofNat x, .ofNat y) => Nat.ble 1 (x + y)
  | (.negSucc x, .ofNat y) => Nat.ble ((x+1)^2 + 1) (2*y^2)
  | (.ofNat x, .negSucc y) => Nat.ble (2*(y+1)^2 + 1) (x^2)
  | (.negSucc _, .negSucc _) => false

def each (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => each f k && f k

def dimension (h : ℕ) : Form := ⟨10,h,1,1⟩

/-- First change the dimension variable, uniformly in energy and spin. -/
def dimCoeff (C : Table) (h a b n : ℕ) : ℤ :=
  total (fun c => C a b c * Int.ofNat (20^(11-c) * weight (dimension h) c 11 n)) (12-a-b)

def checkVacuum (C : Table) (h : ℕ) : Bool :=
  each (fun n => positive (dimCoeff C h 0 0 n, 0)) 12

/-- Then specialize the spin. Both physical lengths are in twentieths. -/
def fixedCoeff (C : Table) (h l a n : ℕ) : ℤ :=
  total (fun b => dimCoeff C h a b n * Int.ofNat (l^b * 20^(11-a))) (12-a)

def segmentCoeff (C : Table) (h l : ℕ) (A : Form) (m n : ℕ) : ℤ × ℤ :=
  splitSum (fun a => fixedCoeff C h l a n * Int.ofNat (weight A a 11 m)) 12

def checkSegment (C : Table) (h l : ℕ) (A : Form) : Bool :=
  each (fun n => each (fun m => positive (segmentCoeff C h l A m n)) 12) 12

/-- For spins L+v the energy is L+1+v+u. First choose the factors of u.
The two remaining affine powers are expanded together. -/
def highCoeff (C : Table) (h L u v n : ℕ) : ℤ × ℤ :=
  splitSum (fun a =>
    if u ≤ a then
      total (fun b => if v ≤ a-u+b then
        dimCoeff C h a b n * Int.ofNat (a.choose u * weight ⟨L+1,1,L,1⟩ (a-u) (a-u+b) v)
        else 0) (12-a)
    else 0) 12

def checkHigh (C : Table) (h L : ℕ) : Bool :=
  each (fun n => each (fun u => each (fun v => positive (highCoeff C h L u v n)) (12-u)) 12) 12

def offset (j : ℕ) : ℕ :=
  [0,5,10,20,40,60,100,140,200,300,500].getD j 500

def segment (lo j : ℕ) : Form :=
  if j < 10 then ⟨lo + offset j, lo + offset (j+1), 1, 1⟩
  else ⟨lo + offset j, 1, 1, 0⟩

def checkFixed (C : Table) (h l lo : ℕ) : Bool :=
  each (fun j => checkSegment C h l (segment lo j)) 11

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
