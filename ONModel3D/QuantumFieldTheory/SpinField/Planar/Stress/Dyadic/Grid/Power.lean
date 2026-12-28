module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cost
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Higher moments of the single-channel majorant -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ} {a B : ℝ}

def powerPrice (a B : ℝ) (p : ℕ) : ℝ :=
  ((Nat.factorial (6 * p) : ℝ) * B / a ^ (6 * p)) ^ ((p : ℝ)⁻¹)

theorem powerPrice_nonneg (ha : 0 < a) (hB : 1 ≤ B) (p : ℕ) : 0 ≤ powerPrice a B p := by
  unfold powerPrice
  positivity

private theorem power_moment {X : Observable} (h : Posterior.Controlled μ a B X)
    (ha : 0 < a) (p : ℕ) :
    Integrable (fun σ => (X σ) ^ (12 * p)) μ.toMeasure ∧
      (∫ σ, (X σ) ^ (12 * p) ∂μ.toMeasure) ≤
        (Nat.factorial (6 * p) : ℝ) * B / a ^ (6 * p) := by
  let m := 6 * p
  have hb (σ) : X σ ^ (12 * p) ≤
      (Nat.factorial m : ℝ) * Real.exp (a * X σ ^ 2) / a ^ m := by
    have hh := Real.pow_div_factorial_le_exp (a * X σ ^ 2) (by positivity) m
    rw [div_le_iff₀ (by positivity), mul_pow, ← pow_mul,
      show 2 * m = 12 * p by unfold m; omega] at hh
    rw [le_div_iff₀ (by positivity), mul_comm, mul_comm (Nat.factorial m : ℝ)]
    exact hh
  have hi := (h.integrable_exp.const_mul (Nat.factorial m : ℝ)).div_const (a ^ m)
  have hq := hi.mono_nonneg (f := fun σ => X σ ^ (12 * p))
    (h.measurable.pow_const _).aestronglyMeasurable
    (.of_forall fun _ => by rw [pow_mul]; positivity) (.of_forall hb)
  refine ⟨hq, (integral_mono hq hi hb).trans ?_⟩
  rw [integral_div, integral_const_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.exp (Nat.cast_nonneg _)) (by positivity)

theorem signal_power {X : Observable} (h : Posterior.Controlled μ a B X)
    (ha : 0 < a) (hp : 1 ≤ p) :
    MemLp (fun σ => X σ ^ 12) p μ.toMeasure ∧
      lpNorm (fun σ => X σ ^ 12) p μ.toMeasure ≤ powerPrice a B p := by
  have hn : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hi : (p : ℝ≥0∞) ≠ ∞ := by simp
  have he (σ) : ‖X σ ^ 12‖ ^ (p : ℝ≥0∞).toReal = X σ ^ (12 * p) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ X σ ^ 12),
      ENNReal.toReal_natCast, Real.rpow_natCast, pow_mul]
  have hm := (h.measurable.pow_const 12).aestronglyMeasurable (μ := μ.toMeasure)
  obtain ⟨hm', hb⟩ := power_moment h ha p
  rw [← integrable_norm_rpow_iff hm hn hi,
    lpNorm_eq_integral_norm_rpow_toReal hn hi hm]
  simp only [he]
  rw [ENNReal.toReal_natCast]
  exact ⟨hm', Real.rpow_le_rpow (integral_nonneg fun _ => by rw [pow_mul]; positivity)
    hb (by positivity)⟩

theorem Regular.twelfth_lp (hT : Regular ν r a B T)
    (ha : 0 < a) (hp : 1 ≤ p) (hμ : Input ν r μ) :
    MemLp (fun σ => twelfth (fun u => T.signal u σ)) p μ.toMeasure ∧
      lpNorm (fun σ => twelfth (fun u => T.signal u σ)) p μ.toMeasure ≤
        Fintype.card (I × Fin 2) * powerPrice a B p := by
  have hc (u) := signal_power (hT.signal μ hμ u) ha hp
  have h' := lpNorm_sum_le (s := Finset.univ) (fun u _ => (hc u).1)
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))
  have hb := h'.trans (Finset.sum_le_sum fun u _ => (hc u).2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  refine ⟨memLp_finsetSum _ (fun u _ => (hc u).1), ?_⟩
  have he : (fun σ => twelfth (fun u => T.signal u σ)) =
      ∑ u, fun σ => T.signal u σ ^ 12 := by
    funext σ
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
