module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Estimate

/-! # The twelfth moment from an exponential square moment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I : Type} [Fintype I] {ν μ : Law} {r : ℕ} {T : Table I} {a B : ℝ}

def signalMoment (a B : ℝ) : ℝ :=
  (Nat.factorial 6 : ℝ) * B / a ^ 6

theorem signalMoment_pos (ha : 0 < a) (hB : 1 ≤ B) : 0 < signalMoment a B := by
  unfold signalMoment
  positivity

private theorem pow_bound {X : Observable} (h : Posterior.Controlled μ a B X) (ha : 0 < a) :
    Integrable (fun σ => X σ ^ 12) μ.toMeasure ∧
      (∫ σ, X σ ^ 12 ∂μ.toMeasure) ≤ signalMoment a B := by
  let f := fun σ => Real.exp (a * X σ ^ 2)
  have he (σ) : X σ ^ 12 ≤ (Nat.factorial 6 : ℝ) * f σ / a ^ 6 := by
    have hh := Real.pow_div_factorial_le_exp (a * X σ ^ 2) (by positivity) 6
    rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul] at hh
    rw [le_div_iff₀ (by positivity), mul_comm, mul_comm (Nat.factorial 6 : ℝ)]
    exact hh
  have hi := (h.integrable_exp.const_mul (Nat.factorial 6 : ℝ)).div_const (a ^ 6)
  have hq := hi.mono_nonneg (f := fun σ => X σ ^ 12)
    (h.measurable.pow_const 12).aestronglyMeasurable (.of_forall fun _ => by positivity)
    (.of_forall he)
  refine ⟨hq, (integral_mono hq hi he).trans ?_⟩
  rw [integral_div, integral_const_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.exp (Nat.cast_nonneg _)) (by positivity)

theorem Regular.signal_twelfth (h : Regular ν r a B T) (ha : 0 < a) (hμ : Input ν r μ) :
    Integrable (fun σ => twelfth (fun u => T.signal u σ)) μ.toMeasure ∧
      (∫ σ, twelfth (fun u => T.signal u σ) ∂μ.toMeasure) ≤
        Fintype.card (I × Fin 2) * signalMoment a B := by
  have hx (u) := pow_bound (h.signal μ hμ u) ha
  refine ⟨integrable_finsetSum _ (fun u _ => (hx u).1), ?_⟩
  unfold twelfth
  rw [integral_finsetSum _ (fun u _ => (hx u).1)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun u _ => (hx u).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem twelfth_le {J : Type} [Fintype J] {x : J → ℝ} {L : ℝ} (hL : ∀ u, |x u| ≤ L) :
    twelfth x ≤ Fintype.card J * L ^ 12 := by
  have hx (u : J) : x u ^ 12 ≤ L ^ 12 := by
    rw [← Even.pow_abs (show Even 12 by decide)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hL u) 12
  refine (Finset.sum_le_sum (s := Finset.univ) fun u _ => hx u).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
