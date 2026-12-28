module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Hilbert
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The odd spectral gap controls a single marker at a true sphere
after removing its leading projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory Marker

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : I → H} {w : H} {r σ K : ℝ}

theorem squared (ho : ∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0)
    (S : Finset I) : ‖∑ i ∈ S, u i‖ ^ 2 = ∑ i ∈ S, ‖u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum, sum_eq_single_of_mem i hi (fun j _ h => ho i j h.symm)]
  exact real_inner_self_eq_norm_sq _

/-- The non-leading sector is expanded in orthogonal energy
projections before radial transport. Only the initial squared norm
budget and the lower bound on the remaining energies are used. -/
def Remainder (r σ K : ℝ) (w : H) : Prop :=
  ∃ (I : Type) (u : I → H) (E : I → ℝ),
    (∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0) ∧ (∀ i, σ ≤ E i) ∧
    (∀ S : Finset I, ∑ i ∈ S, ‖u i‖ ^ 2 ≤ K ^ 2) ∧
    HasSum (fun i => (r ^ E i) • u i) w

theorem Remainder.bound (h : Remainder r σ K w) (hr : 0 < r) (hu : r ≤ 1) (hk : 0 ≤ K) :
    ‖w‖ ≤ K * r ^ σ := by
  obtain ⟨J,f,E,ho,he,hb,hs⟩ := h
  let v := fun j => r ^ E j • f j
  have hv (i j) (hij : i ≠ j) : inner ℝ (v i) (v j) = 0 := by
    simp only [v, real_inner_smul_left, real_inner_smul_right, ho i j hij, mul_zero]
  have hm (S : Finset J) : ‖∑ i ∈ S, v i‖ ≤ K * r ^ σ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [squared hv, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb S) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [show v i = r ^ E i • f i from rfl, norm_smul, Real.norm_of_nonneg
      (Real.rpow_nonneg hr.le _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hr.le _)
      (Real.rpow_le_rpow_of_exponent_ge hr hu (he i)) 2) (sq_nonneg _)
  exact le_of_tendsto hs.norm (Eventually.of_forall hm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f p : Ω → ℝ} {ℓ Δ : ℝ}

/-- After removing the leading magnetic projection of the marker,
all remaining energies are separated from its dimension. -/
structure Projection (μ : Measure Ω) (f p : Ω → ℝ) (r ℓ Δ σ K : ℝ) : Prop where
  scale : 0 < r
  upper : r ≤ 1
  leading : 0 < ℓ
  budget : 0 ≤ K
  point : Second μ p K
  marked : MemLp f 2 μ
  high : Remainder r (Δ+σ) (ℓ*K)
    (marked.toLp f - (ℓ*r^Δ) • point.1.toLp p)

theorem Projection.error (h : Projection μ f p r ℓ Δ σ K) :
    Second μ ((ℓ*r^Δ)⁻¹ • f - p) (K * r ^ σ) := by
  have hr := Real.rpow_pos_of_pos h.scale Δ
  have hb := mul_pos h.leading hr
  have he := h.high.bound h.scale h.upper (mul_nonneg h.leading.le h.budget)
  apply second_of_norm ((h.marked.const_smul (ℓ*r^Δ)⁻¹).sub h.point.1)
  rw [MemLp.toLp_sub (h.marked.const_smul _) h.point.1, MemLp.toLp_const_smul _ h.marked]
  apply le_of_mul_le_mul_left _ hb
  rw [← norm_smul_of_nonneg hb.le, smul_sub, smul_inv_smul₀ hb.ne']
  refine he.trans_eq ?_
  rw [Real.rpow_add h.scale]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
