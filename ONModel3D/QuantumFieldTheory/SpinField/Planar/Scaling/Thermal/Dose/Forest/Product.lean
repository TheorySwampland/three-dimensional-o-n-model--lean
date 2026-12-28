module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Series
import Mathlib.Data.Nat.Choose.Sum

/-! Exponential generating functions for labelled vacuum subtractions.
A compensated word sums over all choices of vacuum labels. Each choice
uses exactly the same lattice table as the original source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open PowerSeries

/-- The coefficient at a list of positions assigned to the vacuum. -/
abbrev Vacuum := (n : ℕ) → (Fin n → LatticeBond) → ℝ

def series (M R : ℕ) (v : Vacuum) : PowerSeries ℝ :=
  PowerSeries.mk fun j => mass M R (v j) / j.factorial

theorem constant_series (M R : ℕ) {v : Vacuum} (hv : ∀ x, v 0 x = 1) :
    constantCoeff (series M R v) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, series, coeff_mk, mass, sum_positions]
  simp [hv]

def word (v : Vacuum) (Y : LatticeBond → ℝ) (n : ℕ) (x : Fin n → LatticeBond) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    v s.card (select s x) * ∏ i ∈ sᶜ, Y (x i)

theorem word_mass (M R : ℕ) (v : Vacuum) (Y : LatticeBond → ℝ) (n : ℕ) :
    mass M R (word v Y n) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * mass M R (v j) *
        ((∑ e ∈ domain M R, Y e) / (R : ℝ)^3) ^ (n-j) := by
  unfold word
  rw [mass_additive M R _ (fun (s : Finset (Fin n)) x =>
    v s.card (select s x) * ∏ i ∈ sᶜ, Y (x i))]
  simp only [mass_cut, Fintype.card_fin]
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using
    (Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n)))
      (fun j => mass M R (v j) * ((∑ e ∈ domain M R, Y e) / (R : ℝ)^3) ^ (n-j)))

theorem series_mul (M R : ℕ) (v : Vacuum) (B : ℕ → ℝ) (n : ℕ) :
    coeff n (series M R v * PowerSeries.mk (fun k => B k / k.factorial)) =
      (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * mass M R (v j) * B (n-j)) /
        n.factorial := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj))
  simp only [series,coeff_mk]
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), ← h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
