module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Many.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Local
import Mathlib.Tactic

/-! Truncate the number of vertices reaching the wall before exchanging
the signs. Only the tail term pays for the comparison of the two weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge

open ExternalField
open ShortArm.Flag (Bond axis draw bonds)
open Cut (count mass Inside outer)

variable {N : ℕ+} {β : ℝ} {Λ : Finset Site} {a : Fin N} {r n : ℕ}
  {w : Profile N} {B D : Finset Bond}

def test (β : ℝ) (a : Fin N) (r : ℕ) (F : Finset Bond → ℝ) (σ : Pattern N Λ) :=
  draw β (bonds (box r)) (axis a σ) F

theorem continuous (β : ℝ) (a : Fin N) (Λ : Finset Site) (r : ℕ) (F : Finset Bond → ℝ) :
    Continuous (test (Λ := Λ) β a r F) :=
  Flag.continuous_draw β a Λ _ _

theorem inside (β : ℝ) (a : Fin N) (Λ : Finset Site) (r : ℕ) (F : Finset Bond → ℝ) :
    Inside (box r) (test (Λ := Λ) β a r F) := by
  intro σ τ h
  refine Flag.draw_bonds_congr (Λ := box r) ?_ β F
  intro x hx
  by_cases hm : x ∈ Λ
  · rw [Flag.axis_of_mem a σ hm,Flag.axis_of_mem a τ hm,h ⟨x,hm⟩ hx]
  rw [Flag.axis_of_notMem a σ hm,Flag.axis_of_notMem a τ hm]

theorem truncate (hβ : 0 ≤ β) (k : ℕ) :
    mass β a Λ w B D (test β a r (count r (r-n))) ≤
      (((box (2*n)).card * k : ℕ) : ℝ) * mass β a Λ w B D (fun _ => 1) +
      ((box (r-n)).card:ℝ) * mass β a Λ w B D (test β a r (Pack.bad n r k)) := by
  let m := (((box (2*n)).card * k : ℕ) : ℝ)
  let y := ((box (r-n)).card:ℝ)
  let F : Pattern N Λ → ℝ := test β a r (Pack.bad n r k)
  have hc : Continuous F := continuous ..
  have hl (A) : count r (r-n) A ≤ m + y * Pack.bad n r k A := by
    unfold Pack.bad
    split
    · rw [mul_one]
      exact (Cut.count_le ..).trans (le_add_of_nonneg_left (by unfold m; positivity))
    next h =>
      rw [mul_zero,add_zero]
      exact le_of_not_gt h
  have hs (σ : Pattern N Λ) : test β a r (count r (r-n)) σ ≤ m + y * F σ := by
    refine (Flag.draw_mono (G := fun A => m + y * Pack.bad n r k A) hβ
      (fun A _ => hl A)).trans_eq ?_
    rw [Flag.draw_add,Flag.draw_const,Flag.draw_mul]
    rfl
  refine (Cut.mass_mono hβ (continuous ..) (show Continuous (fun σ => m + y * F σ) from
    continuous_const.add (continuous_const.mul hc)) hs).trans_eq ?_
  rw [Cut.mass_add continuous_const (show Continuous (fun σ => y * F σ) from
    continuous_const.mul hc),Cut.mass_const,Cut.mass_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge
end
