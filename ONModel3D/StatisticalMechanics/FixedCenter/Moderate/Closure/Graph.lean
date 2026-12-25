module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The edges of a periodic prism: they are not loops, every site has degree
six, and the unit table in the time direction has a small contact energy,
moderate.md, section 8, items 2 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open PhaseDiagram
open Large (prismMap uniform)

theorem prism_step_ne {n M : ℕ} (hn : 2 ≤ n) (hM : 2 ≤ M) (i : Fin 3) :
    prismMap n M (Pi.single i 1) ≠ 0 := by
  have : Fact (1 < n) := ⟨hn⟩
  have : Fact (1 < M) := ⟨hM⟩
  intro h
  fin_cases i
  · have h1 := congrArg Prod.fst h
    simp [prismMap] at h1
  · have h1 := congrArg (fun z => z.2.1) h
    simp [prismMap] at h1
  · have h1 := congrArg (fun z => z.2.2) h
    simp [prismMap] at h1

theorem source_ne_target {n M : ℕ} (hn : 2 ≤ n) (hM : 2 ≤ M)
    (e : (ZMod n × ZMod M × ZMod M) × Fin 3) : e.1 ≠ Large.target (prismMap n M) e := by
  intro h
  exact prism_step_ne hn hM e.2 (left_eq_add.mp h)

/-- Every site of a quotient of the lattice has degree at most six. -/
theorem degree_le {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {β : ℝ} (hβ : 0 ≤ β)
    (p : Site →+ T) (x : T) :
    (∑ e : T × Fin 3, if e.1 = x ∨ Large.target p e = x then β else 0) ≤ 6 * β := by
  have h1 (e : T × Fin 3) : (if e.1 = x ∨ Large.target p e = x then β else 0) ≤
      (if e.1 = x then β else 0) + (if e.1 = x - p (Pi.single e.2 1) then β else 0) := by
    have h2 : Large.target p e = x ↔ e.1 = x - p (Pi.single e.2 1) := eq_sub_iff_add_eq.symm
    simp only [h2]
    split_ifs with ha hb hc hc hb hc hc <;> first | linarith only [hβ] | tauto
  refine (Finset.sum_le_sum fun e _ => h1 e).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem contact_energy_le {T : Type} [Fintype T] {β t : ℝ} (hβ : 0 ≤ β) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (∑ e : T × Fin 3, β * (Real.cosh (t * uniform e) - 1)) ≤ β * t^2 * Fintype.card T := by
  rw [Fintype.sum_prod_type]
  have h2 (x : T) : (∑ i : Fin 3, β * (Real.cosh (t * uniform (x, i)) - 1)) =
      β * (Real.cosh t - 1) := by
    rw [Fin.sum_univ_three]
    simp [uniform]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left (Large.Charge.cosh_sub_one_le h0 h1)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card T)) hβ)
  linarith only [h3]

theorem abs_uniform_le {T : Type} (e : T × Fin 3) : |uniform e| ≤ 1 := by
  unfold uniform
  split_ifs <;> norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
