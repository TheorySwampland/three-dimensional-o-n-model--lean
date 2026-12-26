module

public import ONModel3D.StatisticalMechanics.Susceptibility.Sector.Feature
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Preserve
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Bound

/-! A diagonal Gram representation of the tilted transfer. Selecting a single
coordinate repeatedly keeps any prescribed number of units of charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector

open MeasureTheory
open LeeYang (prior)
open FixedCenter.Large.Charge
open scoped ComplexConjugate

variable {N : ℕ+} {B : Type} [Fintype B] (p : Pairing N) {β : ℝ}

/-- Coordinates diagonalizing the real tilt in the fixed plane. -/
def channel (β t : ℝ) (e : B × Fin N) : C(B → Spin N, ℂ) :=
  (Real.sqrt (β * p.weight t e.2) : ℂ) • p.generator e

theorem gram_channel (hβ : 0 ≤ β) (t : ℝ) :
    gram (channel (B := B) p β t) (channel p β t) =
      exponent β (fun _ => p.turn) (fun _ => (t : ℂ)) := by
  ext z
  rcases z with ⟨s, u⟩
  rw [exponent_apply, Finset.mul_sum]
  change (∑ e : B × Fin N, conj (channel p β t e s) * channel p β t e u) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [p.link_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hr : (Real.sqrt (β * p.weight t c) : ℂ) * Real.sqrt (β * p.weight t c) =
      (β : ℂ) * p.weight t c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hβ (p.weight_nonneg _ _)),
      Complex.ofReal_mul]
  simp only [channel, ContinuousMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
    Pairing.generator, ContinuousMap.coe_mk, p.coordinate_conj]
  rw [mul_mul_mul_comm, hr, mul_assoc]

/-- The untwisted moment of one coordinate power in the product law. -/
def size (e : B × Fin N) (n : ℕ) : ℝ :=
  ∫ s, ‖p.generator e s ^ n‖^2 ∂prior B N

theorem channel_size (hβ : 0 ≤ β) (t : ℝ) (e : B × Fin N) (n : ℕ) :
    (∫ s, ‖channel p β t e s ^ n‖^2 ∂prior B N) =
      (β * p.weight t e.2)^n * size p e n := by
  rw [size, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [channel, ContinuousMap.smul_apply, smul_eq_mul, mul_pow, norm_mul, mul_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_right_comm,
    Real.sq_sqrt (mul_nonneg hβ (p.weight_nonneg _ _))]

/-- A single occupied mode of the time link supplies a lower bound for the
level before the within-layer interaction is included. -/
theorem level_lower (hβ : 0 ≤ β) (t : ℝ) (e : B × Fin N) (n : ℕ) :
    ((n.factorial : ℝ))⁻¹ * ((β * p.weight t e.2)^n * size p e n) ≤
      level β (fun _ : B => p.turn) (fun _ => t) 0 := by
  have he (K : C((B → Spin N) × (B → Spin N), ℂ)) : transfer 0 K = K := by
    ext z
    simp [transfer, dress, halfWeight]
  rw [level, he, ← gram_channel p hβ, ← channel_size p hβ]
  exact feature_le _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Sector
end
