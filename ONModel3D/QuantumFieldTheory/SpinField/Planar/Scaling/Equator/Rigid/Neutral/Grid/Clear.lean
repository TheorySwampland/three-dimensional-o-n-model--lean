module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Dense
import Mathlib.Tactic.FieldSimp

/-! Clear a common denominator for the two configurations and
both inversions. All four integer arrays now use the same grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction
open QFTInfra.Foundation (Point Config)
open UniqueCFT.Kelvin (positions)

variable {n : ℕ} {x y : Config 2 n}

def Lift (R : ℕ) (x : Config 2 n) (X : Fin n → Site) : Prop :=
  ∀ i j, (X i j : ℝ) = (R:ℝ) * x i j

theorem clear {I : Type} [Fintype I] (a : I → ℝ) (ha : ∀ i, a i ∈ scalars) :
    ∃ R : ℕ, 0 < R ∧ ∃ b : I → ℤ, ∀ i, (b i : ℝ) = (R:ℝ) * a i := by
  have he (i) : ∃ q : ℚ, (q:ℝ) = a i := RingHom.mem_fieldRange.mp (ha i)
  choose q hq using he
  let R := ∏ i, (q i).den
  have hr : 0 < R := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hd (i) : (q i).den ∣ R := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose k hk using hd
  refine ⟨R, hr, fun i => (q i).num * (k i : ℤ), fun i => ?_⟩
  rw [← hq i, Rat.cast_def, hk i]
  push_cast
  have ht : (0:ℝ) < (q i).den := Nat.cast_pos.mpr (q i).den_pos
  field_simp

theorem common (hx : Exact x) (hy : Exact y) :
    ∃ R : ℕ, 0 < R ∧ ∃ X X' Y Y' : Fin n → Site,
      Lift R x X ∧ Lift R (positions x) X' ∧ Lift R y Y ∧ Lift R (positions y) Y' := by
  let Z : Fin 4 → Config 2 n := ![x, positions x, y, positions y]
  let a (p : Fin 4 × Fin n × Fin 3) := Z p.1 p.2.1 p.2.2
  have ha : ∀ p, a p ∈ scalars := by
    rintro ⟨k, i, j⟩
    fin_cases k
    · exact hx.2.1 i j
    · exact hx.2.2 i j
    · exact hy.2.1 i j
    · exact hy.2.2 i j
  obtain ⟨R, hr, b, hb⟩ := clear a ha
  let B (k : Fin 4) (i : Fin n) : Site := fun j => b (k, i, j)
  exact ⟨R, hr, B 0, B 1, B 2, B 3, fun i j => hb (0, i, j), fun i j => hb (1, i, j),
    fun i j => hb (2, i, j), fun i j => hb (3, i, j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
end
