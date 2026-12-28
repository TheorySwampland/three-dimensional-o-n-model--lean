module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Diagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Ir8 (5) implies the free-wall vanishing in (9) once a zero insertion
has been shown to vanish against the whole-lattice wall tests. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- The first estimate in Ir8 (5) on the doubled wall. `W j` is the
free prediction at radius `2⁻ʲ`, and `A j` is the whole-lattice one at
radius `64 * 2⁻ʲ`. All three readings include the same row multiplier. -/
def Exchange (Δ : ℝ) (M : ℕ → ℝ) (W A : ℕ → ℕ → ℝ) : Prop :=
  IsBoundedUnder (· ≤ ·) atTop M ∧ ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    limsup M atTop ≤ C * limsup (A j) atTop +
      C * ((2 : ℝ)^j)^(-(4*Δ)) * limsup (W j) atTop

variable {Δ p : ℝ} {M : ℕ → ℝ} {W A : ℕ → ℕ → ℝ}

/-- First pass to the upper limit at a fixed ratio, then take the
comparison radius to zero. No moving-ratio estimate is needed. -/
theorem Exchange.vanish (h : Exchange Δ M W A) (hgap : p < 4 * Δ)
    (hM : ∀ i, 0 ≤ M i) (hW : ∀ j i, 0 ≤ W j i)
    (hb : ∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^p < b → ∀ᶠ i in atTop, W j i < b)
    (ha : ∀ j, Tendsto (A j) atTop (𝓝 0)) : Tendsto M atTop (𝓝 0) := by
  obtain ⟨hm, C, hC, hc⟩ := h
  have hu (j : ℕ) : limsup (W j) atTop ≤ ((2:ℝ)^j)^p := by
    have hn := isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (f := atTop) (hW j))
    have ht := isBoundedUnder_of_eventually_le
      ((hb j _ (lt_add_one _)).mono fun _ hi => hi.le)
    exact (limsup_le_iff hn.isCoboundedUnder_le ht).mpr (hb j)
  have hz := ((tendsto_rpow_neg_atTop (sub_pos.mpr hgap)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_mul C
  rw [mul_zero] at hz
  have hl : limsup M atTop ≤ 0 := by
    apply ge_of_tendsto hz
    filter_upwards [hc] with j hj
    rw [(ha j).limsup_eq, mul_zero, zero_add] at hj
    refine hj.trans ((mul_le_mul_of_nonneg_left (hu j) (by positivity)).trans_eq ?_)
    dsimp only [Function.comp_def]
    rw [mul_assoc, ← Real.rpow_add (by positivity), neg_sub, sub_eq_neg_add]
  refine tendsto_order.mpr ⟨fun a h₀ => Eventually.of_forall fun i => h₀.trans_le (hM i),
    fun b h₀ => eventually_lt_of_limsup_lt (hl.trans_lt h₀) hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
