module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Marker
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Project a signed marker velocity onto the one magnetic charge
of a calibrated row. The velocity has no positivity constraint.
Its remainder has the strict exterior gain in the first absolute
prediction norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open Selection.Observation.Estimate

variable {ν : State} {α C U B b c a d : ℝ} {l R : ℕ} {X Y : Fin 2 → Observable}

theorem marker_bound (g : Growth ν α C) (hl : 1 ≤ l) (hr : l ≤ R)
    (hX : VectorTest (box l) X) (h : Single.Fit ν α X l R b U)
    (hB : 0 < B) (hs : ∀ i, prediction (Single.spin i) R ≤ B * leg ν R) (i : Fin 2) :
    prediction (X i) R ≤ (1+B)*U * (leg ν R / leg ν l) := by
  have hll := leg_pos g.free l
  have hlr := leg_pos g.free R
  have ht := IsBoundedObservable.of_continuous (hX.continuous i)
  have hu : IsBoundedObservable (Single.spin i) := coordinate_bounded 0 i
  have hh := prediction_add_le (ht.sub (hu.smul b)) (hu.smul b) R
  rw [sub_add_cancel,prediction_smul] at hh
  have hb := mul_le_mul_of_nonneg_right h.1 (mul_pos hB (div_pos hlr hll)).le
  have hU := (mul_nonneg (abs_nonneg b) hll.le).trans h.1
  have he : U * Single.price ν α l R ≤ U * (leg ν R / leg ν l) :=
    mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (div_pos hlr hll).le (Single.gain_le_one g.pos hl hr)) hU
  refine hh.trans ((add_le_add ((h.2 i).trans he)
    (mul_le_mul_of_nonneg_left (hs i) (abs_nonneg _))).trans ?_)
  have he' : |b| * (B * leg ν R) ≤ U * (B * (leg ν R / leg ν l)) := by
    refine le_trans (le_of_eq ?_) hb
    field_simp
  exact (add_le_add le_rfl he').trans_eq (by ring)

theorem signed_charge (g : Growth ν α C) (hl : 1 ≤ l)
    (hU : 0 < U) (hu : Single.Uniform ν α U)
    (hx : VectorTest (box l) X) (hy : VectorTest (box l) Y)
    (ha : 0 < a) (hb : a ≤ b * leg ν l)
    (hY : ∀ R, l ≤ R → Single.Fit ν α Y l R b U)
    (hd : 0 ≤ d) (hX : ∀ i, prediction (X i) l ≤ d) :
    ∃ γ : ℝ, |γ| ≤ U/a * d ∧ ∀ R, l ≤ R → ∀ i,
      prediction (X i - γ • Y i) R ≤ (U + U/a * U) * d * Single.price ν α l R := by
  have hf i := IsBoundedObservable.of_continuous (hx.continuous i)
  have hg i := IsBoundedObservable.of_continuous (hy.continuous i)
  obtain ⟨c,hc⟩ := hu l hl d hd X hx.toColors hf hx.support hX
  have hb' := pos_of_mul_pos_left (ha.trans_le hb) (leg_pos g.free l).le
  let γ := c/b
  have he : γ*b = c := div_mul_cancel₀ _ hb'.ne'
  have hγ : |γ| ≤ U/a * d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
    rw [← mul_assoc,← abs_of_pos hb',← abs_mul,he]
    exact (hc l le_rfl).1
  refine ⟨γ,hγ,fun R hr i => ?_⟩
  have hs : IsBoundedObservable (Single.spin i) := coordinate_bounded 0 i
  have hh := prediction_add_le ((hf i).sub (hs.smul c))
    (((hg i).sub (hs.smul b)).smul (-γ)) R
  have hz : X i - γ • Y i =
      (X i - c • Single.spin i) + (-γ) • (Y i - b • Single.spin i) := by
    rw [neg_smul,smul_sub,smul_smul,he]
    abel
  rw [hz]
  refine hh.trans ?_
  rw [prediction_smul,abs_neg]
  refine (add_le_add ((hc R hr).2 i)
    (mul_le_mul hγ ((hY R hr).2 i) (prediction_nonneg _ _)
      (mul_nonneg (div_pos hU ha).le hd))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
