module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth.Result
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! Weights which cancel the polynomials of low degree cancel the low orders in the
expansion of a translation in the differences of single steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open Finset

variable {s l : ℕ} {γ : Site → ℝ} {m : ℝ}

/-- Weights on the shifts of size at most `s` with mass `m` and no moments below the
degree `l`. -/
structure Cancels (s l : ℕ) (m : ℝ) (γ : Site → ℝ) : Prop where
  mass : ∑ z ∈ Table.Smooth.box s, |γ z| ≤ m
  moment : ∀ P : MvPolynomial (Fin 3) ℝ, P.totalDegree < l →
    ∑ z ∈ Table.Smooth.box s, γ z * MvPolynomial.eval (fun a => (z a : ℝ)) P = 0

/-- The distance of a shift from the lower corner of the cube. -/
def corner (s : ℕ) (z : Site) (a : Fin 3) : ℕ := (z a + s).toNat

theorem corner_le {z : Site} (hz : z ∈ Table.Smooth.box s) (a : Fin 3) : corner s z a ≤ 2 * s := by
  have := mem_Icc.mp (Fintype.mem_piFinset.mp hz a)
  unfold corner
  omega

theorem corner_cast {z : Site} (hz : z ∈ Table.Smooth.box s) (a : Fin 3) :
    ((corner s z a : ℕ) : ℤ) = z a + s := by
  have := mem_Icc.mp (Fintype.mem_piFinset.mp hz a)
  exact Int.toNat_of_nonneg (by omega)

/-- The binomial coefficient of a shifted coordinate as a polynomial. -/
def binomialPoly (s j : ℕ) (a : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C ((j.factorial : ℝ)⁻¹) *
    ∏ i ∈ range j, (MvPolynomial.X a + MvPolynomial.C ((s:ℝ) - i))

theorem binomialPoly_degree (s j : ℕ) (a : Fin 3) : (binomialPoly s j a).totalDegree ≤ j := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  norm_num

theorem binomialPoly_eval {z : Site} (hz : z ∈ Table.Smooth.box s) (j : ℕ) (a : Fin 3) :
    MvPolynomial.eval (fun a => (z a : ℝ)) (binomialPoly s j a) =
      ((corner s z a).choose j : ℝ) := by
  have h1 : (z a : ℝ) + s = (corner s z a : ℕ) := by
    exact_mod_cast (corner_cast hz a).symm
  have h2 := descPochhammer_eval_eq_descFactorial ℝ (corner s z a) j
  rw [descPochhammer_eval_eq_prod_range] at h2
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h2
  simp only [binomialPoly, map_mul, map_prod, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [prod_congr rfl fun (i : ℕ) _ => show (z a : ℝ) + ((s:ℝ) - i) = (corner s z a : ℕ) - i by
    rw [← h1]; ring, h2, inv_mul_cancel_left₀ (by positivity)]

/-- The low orders of the two expansions vanish together. -/
theorem Cancels.orders (h : Cancels s l m γ) {α β : Fin 3 → ℕ}
    (hl : ∑ a, α a + ∑ a, β a < l) :
    ∑ z ∈ Table.Smooth.box s, γ z * ((∏ a, ((corner s z a).choose (α a) : ℝ)) *
      ∏ a, ((corner s z a).choose (β a) : ℝ)) = 0 := by
  have h1 := h.moment ((∏ a, binomialPoly s (α a) a) * ∏ a, binomialPoly s (β a) a) (by
    refine ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add
      ((MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun a _ =>
        binomialPoly_degree s (α a) a))
      ((MvPolynomial.totalDegree_finsetProd _ _).trans (sum_le_sum fun a _ =>
        binomialPoly_degree s (β a) a)))).trans_lt hl)
  rw [← h1]
  refine sum_congr rfl fun z hz => ?_
  simp only [map_mul, map_prod, binomialPoly_eval hz]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
