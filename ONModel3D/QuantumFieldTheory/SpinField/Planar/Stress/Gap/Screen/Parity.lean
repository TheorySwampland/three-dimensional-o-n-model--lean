module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Parity.Term

/-!
# Both odd colors for magnetic screening tables

The angular current is odd in each color. Projecting the table in
the same two coordinates decreases every sufficiently distant
mirror seminorm of the residual and the unweighted second moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction StatisticalMechanics StatisticalMechanics.PhaseDiagram Stiffness
open NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {r d n : ℕ} {C : ℝ} {P : Poly r}

namespace Parity

theorem keep_square (hν : IsFreeBoundaryState betaChi ν) (P : Poly r) (a : Fin 2) :
    (∫ σ, |(keep a P).eval σ|^2 ∂ν.toMeasure) ≤ ∫ σ, |P.eval σ|^2 ∂ν.toMeasure := by
  rw [keep_eval]
  exact square_le hν P.continuous a

theorem keep_mirror (hν : IsFreeBoundaryState betaChi ν) (P : Poly r) (a : Fin 2)
    (i : Fin 3) (hn : 18*r ≤ n) :
    Shell.mirror ν (Flow.J r i - (keep a P).eval) n ≤
      Shell.mirror ν (Flow.J r i - P.eval) n := by
  rw [keep_residual]
  exact mirror_le hν ((Flow.J_continuous _ _).sub P.continuous)
    (P.residual_depends i _ le_rfl) hn a

end Parity

open Parity

theorem Poly.Bound.parity (hP : P.Bound ν d C) (hν : IsFreeBoundaryState betaChi ν) :
    ∃ Q : Poly r, Q.Bound ν d C ∧ Q.OddBoth ∧
      (∫ σ, |Q.eval σ|^2 ∂ν.toMeasure) ≤ (∫ σ, |P.eval σ|^2 ∂ν.toMeasure) ∧
      ∀ (i : Fin 3) (h : ℕ), 128*r ≤ h →
        Shell.mirror ν (Flow.J r i - Q.eval) h ≤ Shell.mirror ν (Flow.J r i - P.eval) h := by
  refine ⟨keep 1 (keep 0 P), keep_bound (keep_bound hP _) _, keep_odd _,
    (keep_square hν _ _).trans (keep_square hν P _), fun i h hh => ?_⟩
  have hn : 18*r ≤ h := by omega
  exact (keep_mirror hν _ _ i hn).trans (keep_mirror hν P _ i hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
