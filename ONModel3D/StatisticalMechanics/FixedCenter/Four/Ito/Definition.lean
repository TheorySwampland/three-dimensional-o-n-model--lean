module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Definition

/-! The forward and backward Gaussian Riemann sums used for the two parts of
the drift in centerstep/drift.md (4), (5), (8), (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Elliptic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def size (b : ℝ) (n : ℕ) : ℝ := b / (2 * (n : ℝ))

def time (b : ℝ) (n j : ℕ) : ℝ := (j : ℝ) * size b n

def later (n : ℕ) : Finset (Fin (2*n)) := Finset.univ.filter fun j => n ≤ j.val

abbrev Scalar (ι : Type) := ℝ → State ι → ℝ
abbrev Vector (ι : Type) := ℝ → State ι → State ι

def dt (a : Scalar ι) (s : ℝ) (x : State ι) : ℝ := deriv (fun t => a t x) s

def grad (a : Scalar ι) (s : ℝ) (x : State ι) (i : ι) : ℝ := D i (a s) x

def hess (a : Scalar ι) (s : ℝ) (x : State ι) (i j : ι) : ℝ := D j (D i (a s)) x

def jac (Z : Vector ι) (s : ℝ) (x : State ι) (i j : ι) : ℝ :=
  D j (fun y => Z s y i) x

def radial (Z : Vector ι) (s : ℝ) (x : State ι) : ℝ := ∑ i, x i / s * Z s x i

def drift (a : Scalar ι) (Z : Vector ι) (s : ℝ) (x : State ι) : ℝ :=
  dt a s x + (∑ i, hess a s x i i) / 2 - (∑ i, jac Z s x i i) + radial Z s x

def change (a : Scalar ι) (Z : Vector ι) (b : ℝ) (n : ℕ) (W : Sample (2*n) ι)
    (j : Fin (2*n)) : ℝ :=
  let s := time b n j.val
  let t := time b n (j.val + 1)
  let x := X W j.val
  let x' := X W (j.val + 1)
  a t x' - a s x - size b n * drift a Z s x -
    (∑ i, (grad a s x i - Z s x i) * W j i) +
      ∑ i, Z t x' i * residual W j i

def error (a : Scalar ι) (Z : Vector ι) (b : ℝ) (n : ℕ) (W : Sample (2*n) ι) : ℝ :=
  ∑ j ∈ later n, change a Z b n W j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
