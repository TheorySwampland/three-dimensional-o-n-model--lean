module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Balance

/-! Group the radii of all arrows and external legs using charge balance.
The resulting exponent of the remaining squared radius at a vertex is
the number of outgoing choices there, including negative external legs.
This identity also holds at zero radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

/-- Unnormalized insertion for two tables of labeled legs. -/
def tagged (q : I → ℝ) (p n : I → ℕ) : ℝ :=
  ratePower (Real.sqrt ∘ q) p * ratePower (Real.sqrt ∘ q) n *
    coefficient g.charge (g.weaken q) (monomial evaluation p / monomial evaluation n)

theorem tagged_zero (q : I → ℝ) : tagged g q 0 0 = vacuum g q := by
  simp [tagged,ratePower,monomial_zero,coefficient_one,vacuum]

theorem tagged_nonneg (q : I → ℝ) (p n : I → ℕ) : 0 ≤ tagged g q p n :=
  mul_nonneg (mul_nonneg (ratePower_nonneg (fun i => Real.sqrt_nonneg (q i)) p)
    (ratePower_nonneg (fun i => Real.sqrt_nonneg (q i)) n))
      (coefficient_nonneg _ (g.weaken_nonneg q) _)

theorem ratePower_add (v : I → ℝ) (p n : I → ℕ) :
    ratePower v (p + n) = ratePower v p * ratePower v n := by
  simp only [ratePower,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem ratePower_sqrt {q : I → ℝ} (hq : 0 ≤ q) (n : I → ℕ) :
    ratePower (Real.sqrt ∘ q) n * ratePower (Real.sqrt ∘ q) n = ratePower q n := by
  rw [ratePower,ratePower,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← mul_pow,Function.comp_apply,Real.mul_self_sqrt (hq i)]

variable [DecidableEq I]

theorem tagged_single (q : I → ℝ) (a b : I) :
    tagged g q (Pi.single a 1) (Pi.single b 1) = source g q a b := by
  simp only [tagged,ratePower_single,Function.comp_apply,monomial_single,pow_one,source]

/-- Number of unpaired outgoing choices, including terminal labels. -/
def choices (n : I → ℕ) (m : Arrow E → ℕ) : I → ℕ := n + tally g.tail m

/-- A current contribution, written as a monomial in the remaining times. -/
def term (q : I → ℝ) (p n : I → ℕ) (m : Arrow E → ℕ) : ℝ :=
  sector (direction g.charge) (rate g.coupling)
    (monomial evaluation p / monomial evaluation n) m * ratePower q (choices g n m)

theorem term_nonneg {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) (m : Arrow E → ℕ) :
    0 ≤ term g q p n m :=
  mul_nonneg (sector_nonneg _ (rate_nonneg g.nonneg) _ _) (ratePower_nonneg hq _)

theorem term_mono {q r : I → ℝ} (hq : 0 ≤ q) (h : q ≤ r) (p n : I → ℕ)
    (m : Arrow E → ℕ) : term g q p n m ≤ term g r p n m := by
  refine mul_le_mul_of_nonneg_left ?_ (sector_nonneg _ (rate_nonneg g.nonneg) _ _)
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hq i) _)
    (fun i _ => pow_le_pow_left₀ (hq i) (h i) _)

theorem continuous_term (p n : I → ℕ) (m : Arrow E → ℕ) :
    Continuous fun q => term g q p n m :=
  continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _)

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem weakened_rate (q : I → ℝ) (d : Arrow E) :
    rate (g.weaken q) d =
      rate g.coupling d * (Real.sqrt (q (g.head d)) * Real.sqrt (q (g.tail d))) := by
  rcases d with ⟨e,_|_⟩ <;> simp [rate,Graph.weaken,Graph.head,Graph.tail] <;> ring

theorem weakened_weight (q : I → ℝ) (m : Arrow E → ℕ) :
    Current.weight (rate (g.weaken q)) m =
      Current.weight (rate g.coupling) m *
        (ratePower (Real.sqrt ∘ q) (tally g.head m) *
          ratePower (Real.sqrt ∘ q) (tally g.tail m)) := by
  simp only [Current.weight,ratePower,← prod_tally,Function.comp_apply,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  rw [weakened_rate,mul_pow,mul_pow]
  ring

theorem term_eq {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) (m : Arrow E → ℕ) :
    term g q p n m =
      ratePower (Real.sqrt ∘ q) p * ratePower (Real.sqrt ∘ q) n *
        sector (direction g.charge) (rate (g.weaken q))
          (monomial evaluation p / monomial evaluation n) m := by
  unfold term sector
  split
  · rename_i h
    have hb := (balanced_iff g p n m).mp h
    rw [weakened_weight,choices,← ratePower_sqrt hq,← hb]
    conv_lhs => rhs; rhs; rw [hb]
    rw [ratePower_add,ratePower_add]
    ring
  · rw [zero_mul,mul_zero]

theorem hasSum_term {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) :
    HasSum (term g q p n) (tagged g q p n) := by
  rw [funext (term_eq g hq p n)]
  exact (hasSum_coefficient _ _ _).mul_left _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
