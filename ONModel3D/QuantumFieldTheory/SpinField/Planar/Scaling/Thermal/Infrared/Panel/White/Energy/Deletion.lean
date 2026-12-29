module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deleting the entire old magnetic answer table from a quadratic prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial
open scoped BigOperators
local notation "Ω" => SpinConfiguration 2

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W L : Finset Site}
    {m : ι → Ω → Fin 2 → ℝ} {θ : ℝ} {B : Finset ι → ℝ}

private theorem axis_density (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ)
    (axis : ι → Fin 2) (a : ι → Bool) (σ : Ω) :
    Answer.tableDensity m θ (fun i => (axis i, a i)) σ =
      Walsh.density (fun i => θ * m i σ (axis i)) a / (Fintype.card (ι → Fin 2) : ℝ) := by
  have he : (Fintype.card (ι → Fin 2) : ℝ) = ∏ _i : ι, (2 : ℝ) := by
    simp [Fintype.card_pi]
  unfold Answer.tableDensity Walsh.density
  rw [he, ← prod_div_distrib]
  exact prod_congr rfl fun _ _ => by unfold Answer.density; ring

/-- Each nonempty subtable is charged once, with its squared signal bound. -/
theorem estimate {f : Ω → ℝ} (hf : Test f 1) (hfW : DependsOn f (W : Set Site)) (hLW : L ⊆ W)
    (hm : ∀ i j, Test (fun σ => θ * m i σ j) 1)
    (hB : ∀ axis : ι → Fin 2, MomentBound μ W (fun i σ => θ * m i σ (axis i)) B) :
    Answer.tableBenefit μ L f m θ - benefit μ L f ≤
      9 * μ.real Set.univ * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, B S ^ 2 := by
  let q (axis : ι → Fin 2) (a : ι → Bool) :=
    predict (Answer.tableWeight μ m θ (fun i => (axis i, a i))) L f
  let value (axis : ι → Fin 2) (a : ι → Bool) : ℝ :=
    ∫ σ, Walsh.density (fun i => θ * m i σ (axis i)) a *
      (2 * f σ * q axis a σ - q axis a σ ^ 2) ∂μ
  let loss := 9 * μ.real Set.univ * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, B S ^ 2
  let n : ℝ := Fintype.card (ι → Fin 2)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have haxis (axis : ι → Fin 2) : (∑ a, value axis a) ≤ benefit μ L f + loss := by
    have h := score hf hfW hLW (fun i => hm i (axis i)) (hB axis) (q axis)
      (fun a => predict_test (Answer.tableWeight μ m θ (fun i => (axis i, a i))) L hf)
      (fun a => predict_local (Answer.tableWeight μ m θ (fun i => (axis i, a i))) L f)
    change (∑ a, value axis a) - benefit μ L f ≤ loss at h
    linarith only [h]
  have hv (axis : ι → Fin 2) (a : ι → Bool) :
      benefit (Answer.tableWeight μ m θ (fun i => (axis i, a i))) L f = value axis a / n := by
    rw [← utility_self _ L hf, utility, Answer.integral_tableWeight μ hm]
    simp_rw [axis_density, div_mul_eq_mul_div]
    exact integral_div _ _
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ => Fin 2) (fun _ => Bool)
  have hsum : Answer.tableBenefit μ L f m θ =
      (∑ axis, ∑ a, value axis a) / n := by
    rw [Answer.tableBenefit, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [show ∀ axis a, (e.symm (axis, a) : ι → Answer.Bit) = fun i => (axis i, a i)
      from fun _ _ => rfl, hv, ← sum_div]
  have htotal : Answer.tableBenefit μ L f m θ ≤ benefit μ L f + loss := by
    rw [hsum, div_le_iff₀ hn]
    calc
      _ ≤ ∑ _axis : ι → Fin 2, (benefit μ L f + loss) := sum_le_sum fun axis _ => haxis axis
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, n, mul_comm]
  linarith only [htotal]

/-- The conditional average of each exterior signal product supplies its price. -/
theorem of_predict {f : Ω → ℝ} (hf : Test f 1) (hfW : DependsOn f (W : Set Site)) (hLW : L ⊆ W)
    (hm : ∀ i j, Test (fun σ => θ * m i σ j) 1)
    (hB : ∀ (axis : ι → Fin 2) (S : Finset ι), S.Nonempty → ∀ᵐ σ ∂μ,
      |predict μ W (fun τ => ∏ i ∈ S, θ * m i τ (axis i)) σ| ≤ B S) :
    Answer.tableBenefit μ L f m θ - benefit μ L f ≤
      9 * μ.real Set.univ * ∑ S ∈ (univ : Finset (Finset ι)).erase ∅, B S ^ 2 :=
  estimate hf hfW hLW hm fun axis => MomentBound.of_predict (fun i => hm i (axis i)) (hB axis)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion
end
