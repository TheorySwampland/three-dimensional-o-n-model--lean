module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-!
# Matching a local angular current with a finite magnetic table

The width ratio is fixed before the lattice limit. Neither the size of
the table nor its coefficient bound varies with this ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

def Matching (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ M : ℕ, 128 ≤ M → ∀ᶠ r : ℕ in atTop,
    ∀ i : Fin 3, ∃ P : Poly r, P.Bound ν d C ∧ P.OddBoth ∧
      prediction (Flow.J r i - P.eval) (M*r) ≤ C / (M:ℝ)^12

def MirrorMatching (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ M : ℕ, 128 ≤ M → ∀ᶠ r : ℕ in atTop,
    ∀ i : Fin 3, ∃ P : Poly r, P.Bound ν d C ∧ P.OddBoth ∧
      ∀ h : ℕ, 128*r ≤ h → h ≤ M*r →
        (h:ℝ)^12 * Shell.mirror ν (Flow.J r i - P.eval) h ≤ C * (r:ℝ)^12

variable {r : ℕ}

theorem Monomial.continuous (P : Monomial r) : Continuous P.eval :=
  continuous_finsetProd _ fun _ _ => Signal.continuous_field _ _ _

theorem Poly.continuous (P : Poly r) : Continuous P.eval :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (P.term i).continuous

theorem Monomial.depends (P : Monomial r) : DependsOn P.eval (box (18*r) : Set Site) := by
  intro σ τ h
  exact Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => by rw [h x hx]

theorem Poly.depends (P : Poly r) : DependsOn P.eval (box (18*r) : Set Site) :=
  fun _ _ he => Finset.sum_congr rfl fun i _ => congrArg (P.coeff i * ·) ((P.term i).depends he)

theorem Poly.residual_depends (P : Poly r) (i : Fin 3) (n : ℕ) (hn : 18*r ≤ n) :
    DependsOn (Flow.J r i - P.eval) (box n : Set Site) := by
  intro σ τ he
  have h₁ := (Flow.J_dependsOn r i).mono (Finset.coe_subset.mpr
    (Critical.Cut.box_subset (by omega : 2*r ≤ n)))
  have h₂ := P.depends.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hn))
  exact congrArg₂ (· - ·) (h₁ he) (h₂ he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
