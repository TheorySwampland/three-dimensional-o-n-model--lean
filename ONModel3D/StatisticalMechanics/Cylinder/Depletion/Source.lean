module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Definition

/-! Separate the estimate on a single short step from the comparison
of the environment after a field path with a transverse component.
The former uses no field lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open MeasureTheory FixedCenter.Large
open Cylinder.Sign (interaction mass)

def excess {I : Type} [AddCommGroup I] (β t : ℝ) (n d : ℕ) (k : Fin 3)
    (p : Site →+ I) (i : I) (w : ℝ) (a : I → ℝ) :=
  max (bill β t n d k (read p i a) - w * (box (3*n)).card) 0

def Localized (N : ℕ+) (β : ℝ) (b : Fin N) : Prop :=
  ∀ δ τ K : ℝ, 0 < δ → 0 < τ → 0 < K →
    ∃ d n₀ : ℕ, ∃ C κ : ℝ, 1 ≤ d ∧ 0 < C ∧ 0 < κ ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ {I : Type} [AddCommGroup I] [Fintype I] (p : Site →+ I),
      Set.InjOn p (box (5*n+2) : Set Site) → ∀ h : ℝ, 0 < h → h ≤ κ →
      ∀ (i : I) (k : Fin 3),
      (∫ σ, excess β (2*(τ*n)) n d k p i (δ*d) (fun x => |(σ x).val b|)
        ∂Ghost.law N β p h) ≤ Real.exp (-K*n) ∧
      (∫ σ, excess β (2*(τ*n)) n 1 k p i C (fun x => |(σ x).val b|)
        ∂Ghost.law N β p h) ≤ Real.exp (-K*n)

def charge {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
    (β : ℝ) (p : Site →+ I) (h : ℝ) (j : I) (F : (I → ℝ) → ℝ) (a : I → ℝ) :=
  Wick.path (interaction β p) (fun _ y => h * mass (interaction β p) (fun _ => h) y * F y) j a /
    mass (interaction β p) (fun _ => h) a

def Exchange (N : ℕ+) (β : ℝ) (b : Fin N) : Prop :=
  ∀ {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I] (p : Site →+ I),
    ∀ h : ℝ, 0 < h → ∀ (j : I) (F : (I → ℝ) → ℝ), Continuous F → (∀ a, 0 ≤ F a) →
      AntitoneOn F (Set.Icc 0 1) →
      (∫ σ, charge β p h j F |Sign.axis σ| ∂Ghost.law N β p h) ≤
        ∫ σ, F (fun x => |(σ x).val b|) ∂Ghost.law N β p h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
end
