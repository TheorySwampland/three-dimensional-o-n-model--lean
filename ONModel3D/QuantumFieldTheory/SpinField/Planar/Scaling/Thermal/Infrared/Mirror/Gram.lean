module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sign

/-! A two-by-two positivity test on the heated row. The exterior reading
is a bounded continuous function of the actual lattice wall. Its mixed
entry uses the centered inner dipole itself, before any conditioning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror

open Filter MeasureTheory StatisticalMechanics
open scoped Topology

/-- The reflected dipole pair is separated by the square of the
magnification. The off-diagonal entry is linear in the wall reading. -/
def Gram (R : Row) (G : ℝ → ℝ) (H A : Dipole) (B x : ℝ) (j : ℕ) (δ : ℝ) : Prop :=
  ∀ Y : Observable, DependsOn Y (R.boundary (64*(2^j*x)) : Set Site) →
    (∀ σ, |Y σ| ≤ 1) → ∀ c : ℝ,
    2*c * pairing R.state (R.probe G H x) Y ≤
      c^2 + B * covariance R.field G H A x (2^(j+j)*x) + δ

/-- The scale and then the mesh may depend on the tolerance. There is
no cluster exponent or predicted-wall cost in this test. -/
def Positive (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole) (B : ℝ) : Prop :=
  ∀ (j : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ x in atTop, ∀ᶠ a in atTop, Gram (L a) G H A B x j δ

variable {R : Row} {G : ℝ → ℝ} {H A : Dipole} {B x δ : ℝ} {j : ℕ}

theorem read (R : Row) (G : ℝ → ℝ) (H : Dipole) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    fullPrediction R.β (R.radius y) (R.probe G H x) ≤
      pairing R.state (R.probe G H x) (score (R.prediction G H x y) ht) + t := by
  let Y := score (R.prediction G H x y) ht
  have he (σ η) : Y (fillRegion (box (R.radius y-1)) σ η) = Y σ := by
    simp only [Y, score, ContinuousMap.coe_mk, Row.prediction, predict, resample_fill]
  rw [pairing, Row.state, integral_predict_outer R.β (R.radius y) _ Y he]
  exact pairing_sign R.state (R.prediction G H x y) ht

theorem Gram.square (h : Gram R G H A B x j δ)
    (hn : 3 ≤ R.n) (hH : H.Inside) (hx : 1 ≤ x) :
    (fullPrediction R.β (R.radius (64*(2^j*x))) (R.probe G H x)) ^ 2 ≤
      B * covariance R.field G H A x (2^(j+j)*x) + δ := by
  let y := 64*(2^j*x)
  let w := fullPrediction R.β (R.radius y) (R.probe G H x)
  have hw : 0 ≤ w := fullPrediction_nonneg ..
  have hy : x ≤ y := by
    have ht : x ≤ 2^j*x := le_mul_of_one_le_left (zero_le_one.trans hx) (one_le_pow₀ one_le_two)
    exact ht.trans (le_mul_of_one_le_left ((zero_le_one.trans hx).trans ht) (by norm_num))
  have hd := R.prediction_depends G hH hn hx hy
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*w)
  rw [mul_zero] at ht
  have hu := ht.const_add (B * covariance R.field G H A x (2^(j+j)*x) + δ)
  rw [add_zero] at hu
  apply ge_of_tendsto hu
  · refine Eventually.of_forall fun i => ?_
    let t := 1 / ((i:ℝ)+1)
    have hp : 0 < t := by unfold t; positivity
    let Y := score (R.prediction G H x y) hp
    have hu : DependsOn Y (R.boundary y : Set Site) :=
      fun _ _ he => congrArg (fun u => u / (|u|+t)) (hd he)
    have hf := read R G H x y hp
    have hg := h Y hu (score_bound _ hp) w
    change w ≤ pairing R.state (R.probe G H x) Y + t at hf
    change w ^ 2 ≤ B * covariance R.field G H A x (2^(j+j)*x) + δ + 2*w*t
    linarith only [hg,mul_le_mul_of_nonneg_left hf hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mirror
end
