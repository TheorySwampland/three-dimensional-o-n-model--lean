module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Parity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The residual comparison after removal of the plane legs, sector/fold.md (5).
A single matrix of two-point readings handles all the coefficients of the payoff.
Its diagonal is exact, so the diagonal coefficients may have either sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge Base

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {c : ℝ} {P : Pay I}

private theorem read_square {r : I → ℝ} (h0 : 0 ≤ r) (q : XY.Charge I) :
    read g c P r (q ^ 2) [] = c * Z g r q ^ 2 +
      P (fun i j => ∫ z, entry g r (q ^ 2) i j z ∂law I) := by
  let p := q ^ 2
  let M (z : Sample I) := density g r p z • signal z.1 (second r z)
  have hc : Continuous M := (continuous_density g r p).smul (continuous_signal r)
  have hi : Integrable M (law I) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ z, M z ∂law I) = fun i j => ∫ z, entry g r p i j z ∂law I := by
    funext i j
    rw [eval_integral (f := M) (μ := law I) (fun k =>
        ((continuous_apply k).comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)) i,
      eval_integral (f := fun z => M z i) (μ := law I) (fun k =>
        (continuous_entry g r p i k).integrable_of_hasCompactSupport (.of_compactSpace _)) j]
    rfl
  have hd : Integrable (fun z => c * density g r p z) (law I) :=
    (continuous_const.mul (continuous_density g r p)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hp : Integrable (fun z => P (M z)) (law I) :=
    (P.continuous.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_density g h0 q, ← he, ← P.integral_comp_comm hi, ← integral_const_mul,
    ← integral_add hd hp]
  apply integral_congr_ae
  filter_upwards with z
  simp only [M, p, density, map_smul, smul_eq_mul, word, List.map_nil, List.prod_nil, cost]
  ring

/-- Nonnegative payoff for the folded system without remaining plane legs.
Odd center sectors vanish. In even sectors the square of one common charge
coefficient multiplies the lower bound, also for zero-weight sectors. -/
theorem base_nonneg (hP : Admissible P) (hL : Lower g c P) {r : I → ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (p : XY.Charge I) : 0 ≤ read g c P r p [] := by
  rcases square_or_zero g c P r p with ⟨q, rfl⟩ | hz
  · let t := fun i => r i ^ 2
    have ht : t ≤ 1 := fun i => by
      change r i ^ 2 ≤ 1
      simpa only [one_pow] using pow_le_pow_left₀ (h0 i) (show r i ≤ 1 from h1 i) 2
    have hb := mul_nonneg (sq_nonneg (Z g r q)) (hL t (fun i => sq_nonneg (r i)) ht)
    have hp := hP (Z g r q ^ 2 • response g t)
      (fun i j => ∫ z, entry g r (q ^ 2) i j z ∂law I)
      (fun i j => entry_lower g h0 q i j) (entry_diagonal g h0 q)
    rw [map_smul, smul_eq_mul] at hp
    rw [mul_add, mul_comm _ c] at hb
    rw [read_square g h0 q]
    exact hb.trans (add_le_add le_rfl hp)
  · exact hz.ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
