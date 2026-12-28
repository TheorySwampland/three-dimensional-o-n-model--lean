module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Center
import Mathlib.Tactic.FieldSimp

/-! Separate the avoidance gain from the possible singularity
at the exact record. The power 13 on the fourteenth root of the
distance ratio leaves a summable cost at every flat face. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open MeasureTheory
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

private theorem truncate {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    x^2 ≤ d * x + x^8 / d^6 := by
  rcases le_total x d with h|h
  · rw [sq]
    exact (mul_le_mul_of_nonneg_right h hx).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (mul_nonneg hd.le hx) ?_
  rw [le_div_iff₀ (by positivity : 0 < d^6)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 6)
    (sq_nonneg x)).trans_eq (by ring)

private theorem split_face {W A L : ℝ} (ha : 1 ≤ A) (hw : 1 ≤ W)
    (hl : 0 ≤ L) (hh : L ≤ 1) :
    A * W^12 * L + W^12 / A^6 ≤ A^25 * L + 2 * W^13 / A := by
  have hW := zero_lt_one.trans_le hw
  have hA := zero_lt_one.trans_le ha
  have he : W^12 / A^6 ≤ W^13 / A :=
    div_le_div₀ (by positivity) (pow_le_pow_right₀ hw (by decide)) hA
      (le_self_pow₀ ha (by decide : (6:ℕ) ≠ 0))
  rw [two_mul, add_div, ← add_assoc]
  refine add_le_add ?_ he
  rcases le_total W (A^2) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hl
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le h 12) hA.le).trans_eq (by ring)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine (mul_le_of_le_one_right (by positivity : 0 ≤ A * W^12) hh).trans ?_
  rw [le_div_iff₀ hA]
  exact (show A * W^12 * A = A^2 * W^12 by ring).trans_le
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))


theorem covariance_cost {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Bounded f)
    {C P A L W : ℝ} (hc : 0 ≤ C) (hp : 0 < P) (ha : 1 ≤ A) (hw : 1 ≤ W)
    (hl : 0 ≤ L) (hh : L ≤ 1)
    (h₁ : (∫ z, |f z| ∂μ) ≤ C * P * L)
    (h₈ : (∫ z, |f z|^8 ∂μ) ≤ C * P^8 * W^84) :
    (∫ z, |f z|^2 ∂μ) ≤ C * P^2 * (A^25 * L + 2 * W^13 / A) := by
  let d := A * P * W^12
  have hW := zero_lt_one.trans_le hw
  have hA := zero_lt_one.trans_le ha
  have hd : 0 < d := by unfold d; positivity
  have hu := (hf.abs.const_mul d).integrable μ
  have hv := ((hf.abs.pow 8).integrable μ).div_const (d^6)
  have he := integral_mono ((hf.abs.pow 2).integrable μ) (hu.add hv)
    (fun z => truncate hd (abs_nonneg (f z)))
  simp only [Pi.add_apply,integral_add hu hv,integral_const_mul,integral_div] at he
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hd.le)
    (div_le_div_of_nonneg_right h₈ (pow_nonneg hd.le 6))).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (split_face ha hw hl hh) (by positivity))
  unfold d
  apply le_of_eq
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
