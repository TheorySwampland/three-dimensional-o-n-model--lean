module

public import ONModel3D.StatisticalMechanics.Susceptibility.Prism.Cycle

/-! The first pressure limit with the prescribed periods and literal prism volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Prism

open Filter
open FixedCenter.Large.Charge (tendsto_log_cycle plane)
open Stiffness.Slab (Plate fieldPotential)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem volume (n L : ℕ) :
    (Fintype.card (Prism n L) : ℝ) = (((n+1 : ℕ) : ℝ) + 2) * ((L+3 : ℕ) : ℝ)^2 := by
  simp only [Prism, Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- Infinite time at fixed width, before subtraction of the reference level. -/
theorem time_log (hβ : 0 ≤ β) (hij : i ≠ j) (h μ : ℝ) (L : ℕ) :
    Tendsto (fun n => Real.log (fieldPartition β i j h μ n L).re /
      (Fintype.card (Prism n L) : ℝ)) atTop (𝓝 (Pressure.sectionLog β hij h μ (L+3))) := by
  have ht := tendsto_log_cycle hβ (fun _ : Plate (L+3) => (plane hij).turn) (fun _ => μ)
    (fieldPotential β i h (L+3))
  refine ((ht.comp (tendsto_add_atTop_nat 1)).div_const (((L+3 : ℕ) : ℝ)^2)).congr fun n => ?_
  rw [field_cycle hβ hij, Complex.ofReal_re, volume]
  exact div_div _ _ _

/-- The comparison keeps the same axial field in both partition functions.
The formula uses no division by the tilt. -/
theorem field_time (hβ : 0 ≤ β) (hij : i ≠ j) (h μ : ℝ) (L : ℕ) :
    Tendsto (fun n => Real.log ((fieldPartition β i j h μ n L).re /
      (fieldPartition β i j h 0 n L).re) / (Fintype.card (Prism n L) : ℝ)) atTop
      (𝓝 (Pressure.sectionLog β hij h μ (L+3) - Pressure.sectionLog β hij h 0 (L+3))) := by
  refine ((time_log hβ hij h μ L).sub (time_log hβ hij h 0 L)).congr fun n => ?_
  rw [Real.log_div (field_real_pos hβ hij h μ n L).2.ne' (field_real_pos hβ hij h 0 n L).2.ne',
    sub_div]

theorem time (hβ : 0 ≤ β) (hij : i ≠ j) (μ : ℝ) (L : ℕ) :
    Tendsto (fun n => Real.log ((partition β i j μ n L).re / (partition β i j 0 n L).re) /
      (Fintype.card (Prism n L) : ℝ)) atTop
      (𝓝 (Pressure.sectionLog β hij 0 μ (L+3) - Pressure.sectionLog β hij 0 0 (L+3))) := by
  simpa only [field_zero] using field_time hβ hij 0 μ L

open FixedCenter.Large (gain prismMap uniform)
open Stiffness.Slab (act)

/-- In the normalization of the finite-graph curvature estimates the numerator
and reference partition function have the same untwisted action. -/
theorem field_gain (β : ℝ) (i j : Fin N) (h μ : ℝ) (n L : ℕ) :
    Real.log ((fieldPartition β i j h μ n L).re / (fieldPartition β i j h 0 n L).re) =
      gain Prod.fst (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) i j
        (act i Prod.fst (FixedCenter.Large.target (prismMap (n+3) (L+3)))
          (fun _ => β) (fun _ => h)) (fun e => μ * uniform e) := by
  rw [field_untwisted, Complex.ofReal_re, field_twist]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Prism
end
