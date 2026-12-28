module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Excess

/-! The two four-arm probabilities at a fixed physical ratio. Neither the
state nor the units need converge along a row for these finite estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Trim (excess)

/-- Both tables live on finite punctured free graphs at this row's
temperature. The extra sixty-fourfold wall occurs only in the first. -/
def Small (R : Row) (x : ℝ) (k : ℕ) (d : ℝ) : Prop :=
  let t := R.radius x
  let s := R.radius (64*x)
  let L := R.radius (2^k*x)
  Rewire.failure R.β t s L ≤ d ∧ Rewire.failure R.β t (8*t) (L-1) ≤ d

/-- The two finite experiments at each fixed rescaling of a diagonal. -/
def Rate (L : ℕ → Row) (S : ℕ → ℝ) (Δ K : ℝ) (n : ℕ) : Prop :=
  ∀ x > (0 : ℝ), ∀ k : ℕ, n ≤ k → ∀ᶠ i in atTop,
    Small (L i) (x*S i) k (K*((2:ℝ)^k)^(-(4*Δ)))

variable {L : ℕ → Row} {S : ℕ → ℝ} {R : Row} {C M K Δ d r x z b : ℝ} {j k n : ℕ}
  {H : Dipole}

theorem Rate.comp (h : Rate L S Δ K n) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Rate (L ∘ φ) (S ∘ φ) Δ K n :=
  fun y hy j hj => hφ.eventually (h y hy j hj)

theorem Ready.first (h : Ready R C M) (hM : 0 < M) (hK : 1 ≤ K)
    (G : ℝ → ℝ) (hH : H.Inside) (hr : 1 ≤ r) (hx : r ≤ x) (hk : 7 ≤ k)
    (hz : 0 ≤ z) (hs : Small R x k (K*d)) :
    z * R.cost G H r (2^k*x) ≤
      M*K * (z * fullPrediction R.β (R.radius (64*x)) (R.probe G H r)) +
      M*K * d * (z * R.cost G H r x) := by
  obtain ⟨hu,hv,_⟩ := space R (hr.trans hx) hk
  have hd : DependsOn (R.probe G H r) (box (R.radius x-1) : Set Site) :=
    inner_depends R.state R.raw R.z h.mesh G hH hr hx
  have he := h.estimate.first (R.radius_pos (hr.trans hx)) hu hv hd
  refine (mul_le_mul_of_nonneg_left he hz).trans ?_
  rw [mul_add, mul_left_comm z M, mul_left_comm z (M * _), mul_assoc M K d]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM.le hK)
    (mul_nonneg hz (fullPrediction_nonneg ..)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.1 hM.le)
      (mul_nonneg hz (freePrediction_nonneg ..)))

private theorem excess_le (y a c : ℝ) (h : a ≤ c) :
    |y| * excess c y - c * excess c y ≤ max 0 (|y| - a) := by
  by_cases hy : c < |y|
  · rw [excess, ite_eq_left hy, mul_one, mul_one]
    exact (sub_le_sub_left h _).trans (le_max_right _ _)
  rw [excess, ite_eq_right hy, mul_zero, mul_zero, sub_self]
  exact le_max_left _ _

theorem Ready.high (h : Ready R C M) (hM : 0 < M) (hK : 1 ≤ K)
    (G : ℝ → ℝ) (hH : H.Inside) (hr : 1 ≤ r) (hx : r ≤ x) (hk : 7 ≤ k)
    (hz : 0 ≤ z) (hs : Small R x k (K*d)) (hb : z * R.cost G H r x ≤ b) :
    let X := z • R.prediction G H r (2^k*x)
    (∫ σ, |X σ| * excess (M*K*b) (X σ) - M*K*b * excess (M*K*b) (X σ) ∂R.state.toMeasure) ≤
      M*K*b * d := by
  let X := z • R.prediction G H r (2^k*x)
  have hb₀ := (mul_nonneg hz (R.cost_nonneg G H r x)).trans hb
  have hd : DependsOn (R.probe G H r) (box (R.radius x-1) : Set Site) :=
    inner_depends R.state R.raw R.z h.mesh G hH hr hx
  have hu := h.estimate.high (R.radius_pos (hr.trans hx)) (space R (hr.trans hx) hk).2.2 hd hz hb
  have he : M*b ≤ M*K*b := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM.le hK) hb₀
  have hc : Continuous (fun σ => max 0 (|X σ| - M*b)) :=
    continuous_const.max (X.continuous.abs.sub continuous_const)
  have hv (σ) : 0 ≤ |X σ| * excess (M*K*b) (X σ) - M*K*b * excess (M*K*b) (X σ) := by
    rw [← Stress.Fixed.Construction.Trim.clip_error (by
      exact (mul_nonneg hM.le hb₀).trans he)]
    exact abs_nonneg _
  refine (integral_mono_of_nonneg (μ := R.state.toMeasure) (.of_forall hv)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun σ => excess_le (X σ) _ _ he)).trans (hu.trans ?_)
  rw [mul_right_comm M K, mul_assoc (M*b)]
  exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM.le hb₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify
end
