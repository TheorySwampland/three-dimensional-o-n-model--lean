module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Average
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Gaussian
import Mathlib.Tactic

/-! Tilting by the squared global moment preserves the one-step block estimate up to the square root of the entropy per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open Sample
open PhaseDiagram (PeriodicConfig torusLaw torusShift)
open PhaseDiagram.Periodic (blockMean)
open Cylinder.Periodic (T)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)

variable {N L : ℕ+} {β : ℝ} {n : ℕ} [NeZero n]

def fluctuation (T : Type) [Fintype T] (s : ℝ) := √((|s| + 1) / Fintype.card T)

theorem fluctuation_nonneg (T : Type) [Fintype T] (s : ℝ) : 0 ≤ fluctuation T s :=
  Real.sqrt_nonneg _

theorem error_bound (T : Type) [Fintype T] (s : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    v + ((⌊|s|⌋₊ + 1 : ℕ) : ℝ) / Fintype.card T ≤ (√v + fluctuation T s)^2 := by
  rw [add_sq, Real.sq_sqrt hv, fluctuation, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
  exact add_le_add (le_add_of_nonneg_right (by positivity))
    (div_le_div_of_nonneg_right (add_le_add (Nat.floor_le (abs_nonneg _)) le_rfl) (by positivity))

theorem gradient_exp (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (c : Fin N) (j : Fin 3) (g : T n L → ℝ) :
    (∫ σ, Real.exp (test (diff c (step (prismMap n L.val) j)) g σ)
      ∂(torusLaw N β (prismMap n L.val)).toMeasure) ≤
        Real.exp (1 / (2 * β) * ∑ i, g i ^ 2) := by
  have h := Concentration.gaussian hβ hn hL c (fun e => if e.2 = j then g e.1 else 0)
  simp only [Fintype.sum_prod_type (α₁ := T n L) (α₂ := Fin 3)] at h
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ite_pow,
    zero_pow (by decide : 2 ≠ 0)] at h
  rw [one_div, ← div_eq_inv_mul]
  exact h

theorem gradient (hβ : 0 < β) (hn : Even n) (hL : Even L.val) (s : ℝ)
    (c : Fin N) (j : Fin 3) {B : Finset (T n L)} (hB : B.Nonempty) :
    (∫ σ, |blockMean B σ c - blockMean B (torusShift (step (prismMap n L.val) j) σ) c|
      ∂(law N β (prismMap n L.val) s).toMeasure) ≤
        (3 + 1 / (2 * β)) * (√((B.card : ℝ)⁻¹) + fluctuation (T n L) s) := by
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hB
  have hf (σ : PeriodicConfig N (T n L)) : |source s σ| ≤ (⌊|s|⌋₊ + 1 : ℕ) := by
    push_cast
    exact (source_bound _ _).trans (Nat.lt_floor_add_one _).le
  have h := estimate (continuous_source s) (Nat.succ_pos _) hf
    (continuous_diff c (step (prismMap n L.val) j)) (by positivity : 0 ≤ 1 / (2 * β))
    (gradient_exp hβ hn hL c j) (uniform_nonneg B) (uniform_sum hB) (uniform_sq hB).le
    (stationary_test (stationary N β (prismMap n L.val) s) c (step (prismMap n L.val) j)
      (uniform B))
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (inv_pos.mpr hcard)) (fluctuation_nonneg _ s))
    (error_bound _ _ (inv_nonneg.mpr hcard.le))
  simp only [uniform_eq] at h
  exact h


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
