module

public import ONModel3D.StatisticalMechanics.LeeYang.Source
public import Mathlib.MeasureTheory.Integral.Pi

/-! Coordinate insertions on the product of spheres in
continuity/cone-source.md, lines 69–83 and 105–113. The auxiliary
coordinate is not differentiated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial MeasureTheory

variable {I : Type*} {N : ℕ+} {a : Fin N} {x v b : Axis I N → ℝ}

def mixed : List (I × Fin N) → MvPolynomial (Axis I N) ℝ → MvPolynomial (Axis I N) ℝ
  | [], P => P
  | p :: l, P => pderiv (some p) (mixed l P)

def spinChar (a : Fin N) (p : I × Fin N) (σ : I → Spin N) : ℂ :=
  phase a p.2 * ((σ p.1).val p.2 : ℂ)

def marks (a : Fin N) : List (I × Fin N) → (I → Spin N) → ℂ
  | [], _ => 1
  | p :: l, σ => spinChar a p σ * marks a l σ

def slots [DecidableEq I] (i : I) : List (I × Fin N) → ℕ
  | [] => 0
  | p :: l => if p.1 = i then slots i l + 1 else slots i l

def factors [DecidableEq I] (a : Fin N) (i : I) : List (I × Fin N) → Spin N → ℂ
  | [], _ => 1
  | p :: l, z => if p.1 = i then phase a p.2 * (z.val p.2 : ℂ) * factors a i l z
      else factors a i l z

variable [Fintype I]

abbrev prior (I : Type*) [Fintype I] (N : ℕ+) : Measure (I → Spin N) :=
  Measure.pi fun _ : I => sphereLaw N

def signal (a : Fin N) (x : Axis I N → ℝ) (σ : I → Spin N) : ℂ :=
  ∑ i, source a i x (σ i).val

def initial (I : Type*) [Fintype I] (a : Fin N) (m : ℕ) :=
  ∏ i : I, siteSeed a m i

def mass (v : Axis I N → ℝ) : ℝ := ∑ p : I × Fin N, |v (some p)|

def Reads (a : Fin N) (x : Axis I N → ℝ) (P : ℕ → MvPolynomial (Axis I N) ℝ)
    (W : (I → Spin N) → ℂ) (M : ℝ) : Prop :=
  Continuous W ∧ 0 ≤ M ∧
    ∀ l : List (I × Fin N), (∀ m, ‖(eval x (mixed l (P m)) : ℂ)‖ ≤ M) ∧
      Tendsto (fun m => (eval x (mixed l (P m)) : ℂ)) atTop
        (𝓝 (∫ σ, marks a l σ * W σ ∂prior I N))

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
