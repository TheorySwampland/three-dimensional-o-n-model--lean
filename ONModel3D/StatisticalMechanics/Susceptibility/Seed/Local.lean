module

public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Boundary
public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Local
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess

/-! Integrate the conditional readings before choosing an endpoint.
The resulting endpoint depends only on the model and the torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open Finset MeasureTheory PhaseDiagram
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad rad_axis mem_box_iff)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {k R : ℕ}

def read (β : ℝ) (i j : Fin N) (R : ℕ) (x : DyadicTorus k) :=
  Board.polar Prod.fst endpoint i j (Board.restrict Prod.fst endpoint
    (fun _ => β) (block k R)) 0 x

def expected (β : ℝ) (i j : Fin N) (R : ℕ) (x : DyadicTorus k) :=
  ∫ σ, read β i j R x σ ∂(torusLaw N β (dyadicProjection k)).toMeasure

theorem continuous_read (β : ℝ) (i j : Fin N) (R : ℕ) (x : DyadicTorus k) :
    Continuous (read β i j R x) := Board.continuous_polar _ _ _ _ _ _ _

theorem expected_nonneg (hβ : 0 ≤ β) (i j : Fin N) (R : ℕ) (x : DyadicTorus k) :
    0 ≤ expected β i j R x := by
  refine integral_nonneg fun σ =>
    Board.polar_nonneg Prod.fst endpoint i j (J := Board.restrict Prod.fst endpoint
      (fun _ => β) (block k R)) ?_ 0 x σ
  exact fun _ => ite_nonneg hβ le_rfl

theorem continuous_charge (β : ℝ) (i j : Fin N) (R : ℕ) (e : DyadicTorus k × Fin 3) :
    Continuous fun σ => charge R e (fun x => read β i j R x σ) := by
  unfold charge
  apply Continuous.add <;> split_ifs <;> first | exact continuous_read _ _ _ _ _ | exact continuous_const

theorem integral_charge (β : ℝ) (i j : Fin N) (R : ℕ) (e : DyadicTorus k × Fin 3) :
    (∫ σ, charge R e (fun x => read β i j R x σ)
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) = charge R e (expected β i j R) := by
  unfold charge
  split_ifs with hu hv hv
  · exact False.elim (hu.2 hv.1)
  · simp only [add_zero, expected]
  · simp only [zero_add, expected]
  · simp

theorem boundary_max (β : ℝ) (i j : Fin N) (k R : ℕ) :
    ∃ z : Site, rad z = R ∧ ∀ y : Site, rad y = R →
      expected β i j R (dyadicProjection k y) ≤ expected β i j R (dyadicProjection k z) := by
  let S := (box R).filter fun y => rad y = R
  have hS : S.Nonempty := ⟨axis R, mem_filter.mpr
    ⟨mem_box_iff.mpr (rad_axis R).le, rad_axis R⟩⟩
  obtain ⟨z, hz, hm⟩ := exists_max_image S (fun y => expected β i j R (dyadicProjection k y)) hS
  exact ⟨z, (mem_filter.mp hz).2, fun y hy => hm y (mem_filter.mpr ⟨mem_box_iff.mpr hy.le,hy⟩)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
end
