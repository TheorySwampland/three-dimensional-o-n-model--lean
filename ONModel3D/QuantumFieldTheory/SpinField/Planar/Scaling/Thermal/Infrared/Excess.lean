module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Truncation of the inner wall under the whole-lattice law. In the
second estimate of Ir8 (5), take the event above the comparison level.
The subtraction in (5) is exactly the first moment of the clipping
error. Only fixed dyadic radii are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Collision Filter MeasureTheory
open Stress.Fixed.Construction.Trim (clip clip_error excess)
open scoped Topology

/-- A uniformly bounded continuous reading of an actual prediction. -/
def clipped (t : ℝ) (X : Observable) : Observable :=
  ⟨fun σ => clip t (X σ), continuous_const.min (continuous_const.max X.continuous)⟩

/-- The high-event part of Ir8 (5). The comparison threshold `b`
is chosen after fixing the smaller radius. The error allowance `a`
is chosen before taking the lattice limit. -/
def HighEvent (π : ℕ → State) (X : ℕ → Observable) (W : ℕ → ℕ → ℝ) (Δ : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ b > (0 : ℝ),
    (∃ c < b, ∀ᶠ i in atTop, W k i < c) →
    ∀ a : ℝ, C*b * ((2:ℝ)^k)^(-(4*Δ)) < a →
    ∀ᶠ i in atTop, (∫ σ, |X i σ| * excess (C*b) (X i σ) -
      C*b * excess (C*b) (X i σ) ∂(π i).toMeasure) ≤ a

variable {π : ℕ → State} {X : ℕ → Observable} {W : ℕ → ℕ → ℝ} {Δ p : ℝ}

/-- At every fixed wall a finite clipping height suffices. No norm
bound on the original sequence of shrinking insertions is used. -/
theorem HighEvent.truncate (h : HighEvent π X W Δ) (hgap : p < 4*Δ) {j : ℕ}
    (hb : ∀ (k : ℕ) (b : ℝ), ((2:ℝ)^(j+k))^p < b → ∀ᶠ i in atTop, W k i < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t > (0 : ℝ), ∀ᶠ i in atTop,
      (∫ σ, |X i σ - clipped t (X i) σ| ∂(π i).toMeasure) ≤ ε := by
  obtain ⟨C, hC, hc⟩ := h
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hgap)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_mul
      (C * (2 * ((2:ℝ)^j)^p))
  rw [mul_zero] at ht
  obtain ⟨k, hk, hs⟩ := (hc.and (ht.eventually_lt_const hε)).exists
  let b := 2 * ((2:ℝ)^(j+k))^p
  have hu : ((2:ℝ)^(j+k))^p < b := lt_two_mul_self (by positivity)
  obtain ⟨c, hl, hr⟩ := exists_between hu
  have hp : 0 < C*b := by unfold b; positivity
  have he : C*b * ((2:ℝ)^k)^(-(4*Δ)) < ε := by
    dsimp only [Function.comp_def] at hs
    unfold b
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
      ← mul_assoc 2, ← mul_assoc C, mul_assoc (C * _), ← Real.rpow_add (by positivity),
      ← sub_eq_add_neg, ← neg_sub]
    exact hs
  refine ⟨C*b, hp, ?_⟩
  filter_upwards [hk b (by unfold b; positivity) ⟨c, hr, hb k c hl⟩ ε he] with i hi
  change (∫ σ, |X i σ - clip (C*b) (X i σ)| ∂(π i).toMeasure) ≤ ε
  simpa only [clip_error hp.le] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
