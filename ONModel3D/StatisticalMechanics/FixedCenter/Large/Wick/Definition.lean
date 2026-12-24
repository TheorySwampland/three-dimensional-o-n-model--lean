module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Marked paths of a one-component spin with prescribed amplitudes,
uniform-phase-diagram/center/sign.md, lines 37–62. In the squared amplitudes
the open path from `i` to `k` is the matrix element of the inverse of
`2Λ - J` under the Laplace transform. In the amplitudes themselves one step of
the path integrates the coordinate of the current site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Attach signs to the amplitudes. -/
def signed (s : V → ℤˣ) (r : V → ℝ) : V → ℝ := fun x => ((s x : ℤ) : ℝ) * r x

/-- The interaction counts each unordered pair twice with half its strength. -/
def energy (J : V → V → ℝ) (ξ : V → ℝ) : ℝ := (∑ x, ∑ y, J x y * (ξ x * ξ y)) / 2

/-- The unnormalized mean over all signs at prescribed amplitudes. -/
def average (J : V → V → ℝ) (f : (V → ℝ) → ℝ) (r : V → ℝ) : ℝ :=
  (∑ s : V → ℤˣ, f (signed s r) * Real.exp (energy J (signed s r))) / 2 ^ Fintype.card V

def partition (J : V → V → ℝ) : (V → ℝ) → ℝ := average J fun _ => 1

/-- The unnormalized two-point reading. -/
def pair (J : V → V → ℝ) (i j : V) : (V → ℝ) → ℝ := average J fun ξ => ξ i * ξ j

/-- One visit of an open path to the site `i`. -/
def sweep (i : V) (f : (V → ℝ) → ℝ) (r : V → ℝ) : ℝ :=
  r i * ∫ t in (0:ℝ)..r i, f (update r i t)

/-- Open paths with exactly `n` interaction steps, ended by the source `g`. -/
def walk (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) : ℕ → V → (V → ℝ) → ℝ
  | 0 => fun i => sweep i (g i)
  | n+1 => fun i => sweep i fun r => ∑ x, J i x * walk J g n x r

/-- All open paths ended by the source `g`. -/
def path (J : V → V → ℝ) (g : V → (V → ℝ) → ℝ) (i : V) (r : V → ℝ) : ℝ :=
  ∑' n, walk J g n i r

/-- The unnormalized weight of four legs connected as `ik` and `jl`. -/
def four (J : V → V → ℝ) (i k j l : V) : (V → ℝ) → ℝ :=
  path J (fun x => if x = k then pair J j l else 0) i

/-- The two-point function of the signs, with amplitudes. -/
def kernel (J : V → V → ℝ) (r : V → ℝ) (i j : V) : ℝ := pair J i j r / partition J r

/-- The weight `W_{ik|jl}` of sign.md, line 40. -/
def cross (J : V → V → ℝ) (r : V → ℝ) (i k j l : V) : ℝ := four J i k j l r / partition J r

def magnet (J : V → V → ℝ) (a r : V → ℝ) (i : V) : ℝ := ∑ k, a k * kernel J r i k

def split (J : V → V → ℝ) (a r : V → ℝ) (i j : V) : ℝ :=
  ∑ k, ∑ l, a k * a l * cross J r i k j l

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
