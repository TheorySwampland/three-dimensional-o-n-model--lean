module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Physical
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Binary
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Attach

/-! The reading of one pendant: a coin decides whether the outer projection of the pendant is
read. The density of the projection has uniform bounds and differs from a multiple of
`density` by the size of the field and of the anisotropy. See
research/critical-state/work/moderate.md, section 三. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Domination (pendantFactor pendantWeight continuous_pendantFactor pendantWeight_pos)
section Outcome

/-- The law of a coin with the probability `p` of `true`. -/
def coinLaw (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem coin_probability {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (coinLaw p) := by
  constructor
  simp only [coinLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

theorem integral_coin {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ x, f x ∂coinLaw p = p * f true + (1 - p) * f false := by
  have h (x : Bool) (q : ℝ) : Integrable f (ENNReal.ofReal q • Measure.dirac x) :=
    Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  rw [coinLaw, integral_add_measure (h _ _) (h _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul, smul_eq_mul]

variable {N : ℕ+}

/-- The outcome at one site: a coin, a projection and a fair sign. -/
abbrev Outcome (a b : Fin N) : Type := (Bool × Disc a b) × Bool

def outcomeLaw (a b : Fin N) (p : ℝ) : Measure (Outcome a b) :=
  ((coinLaw p).prod (discLaw a b)).prod (coinLaw (1 / 2))

/-- The indicator of `true`. -/
def bit (x : Bool) : ℝ := if x then 1 else 0

theorem continuous_bit : Continuous bit := continuous_of_discreteTopology

variable {a b : Fin N} {p : ℝ}

theorem outcome_probability (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (outcomeLaw a b p) := by
  have := coin_probability hp hp1
  have := coin_probability (p := 1 / 2) (by norm_num) (by norm_num)
  unfold outcomeLaw
  infer_instance

theorem integral_outcome (hp : 0 ≤ p) (hp1 : p ≤ 1) {g : Bool × Disc a b → ℝ} (hg : Continuous g) :
    ∫ x, g x.1 ∂outcomeLaw a b p =
      p * ∫ z, g (true, z) ∂discLaw a b + (1 - p) * ∫ z, g (false, z) ∂discLaw a b := by
  have := coin_probability hp hp1
  have := coin_probability (p := 1 / 2) (by norm_num) (by norm_num)
  have h1 : Continuous fun x : (Bool × Disc a b) × Bool => g x.1 := hg.comp continuous_fst
  rw [outcomeLaw, integral_prod _ (integrable_continuous h1)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_prod _ (integrable_continuous hg), integral_coin hp hp1]

/-- The fair sign of an outcome. -/
def sign (x : Outcome a b) : ℝ := 2 * bit x.2 - 1

theorem fair_sign (hp : 0 ≤ p) (hp1 : p ≤ 1) : Fair (outcomeLaw a b p) (sign (a := a) (b := b)) where
  continuous := (continuous_const.mul (continuous_bit.comp continuous_snd)).sub continuous_const
  square x := by
    obtain ⟨x, y⟩ := x
    cases y <;> norm_num [sign, bit]
  mean := by
    have := coin_probability hp hp1
    have := coin_probability (p := 1 / 2) (by norm_num) (by norm_num)
    have h1 : Continuous (sign (a := a) (b := b)) :=
      (continuous_const.mul (continuous_bit.comp continuous_snd)).sub continuous_const
    rw [outcomeLaw, integral_prod _ (integrable_continuous h1)]
    have h2 (x : Bool × Disc a b) : ∫ y, sign (a := a) (b := b) (x, y) ∂coinLaw (1 / 2) = 0 := by
      rw [integral_coin (by norm_num) (by norm_num)]
      norm_num [sign, bit]
    simp only [h2, integral_zero]

end Outcome

variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) (s h : ℝ)

/-- The weight of the pendant projection `z` with the field and the anisotropy. -/
def slab (z : Disc a b) (u : Spin N) : ℝ :=
  ∫ x : Circle, pendantFactor a b s h u (joinSpin hab (z, x)) ∂XY.uniform

/-- The conditional density of the projection of a pendant. -/
def quotient (z : Disc a b) (u : Spin N) : ℝ := slab hab s h z u / pendantWeight a b s h u

/-- The reading of the pendant at `t`. -/
def reading {T : Type} (t : T) (x : Outcome a b) (ω : T → Spin N) : ℝ :=
  1 + bit x.1.1 * (quotient hab s h x.1.2 (ω t) - 1)

theorem continuous_circle (z : Disc a b) (u : Spin N) :
    Continuous fun x : Circle => pendantFactor a b s h u (joinSpin hab (z, x)) := by
  have h1 : Continuous fun x : Circle => (u, joinSpin hab (z, x)) :=
    continuous_const.prodMk ((continuous_joinSpin hab).comp (Continuous.prodMk_right z))
  exact (continuous_pendantFactor a b s h).comp h1

theorem continuous_slab : Continuous fun q : Disc a b × Spin N => slab hab s h q.1 q.2 := by
  have h1 : Continuous fun q : (Disc a b × Spin N) × Circle => (q.1.2, joinSpin hab (q.1.1, q.2)) :=
    (continuous_snd.comp continuous_fst).prodMk ((continuous_joinSpin hab).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have h2 := (continuous_pendantFactor a b s h).comp h1
  change Continuous fun q : Disc a b × Spin N =>
    ∫ x : Circle, pendantFactor a b s h q.2 (joinSpin hab (q.1, x)) ∂XY.uniform
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := XY.uniform) (f := fun (q : Disc a b × Spin N)
      (x : Circle) => pendantFactor a b s h q.2 (joinSpin hab (q.1, x))) h2 isCompact_univ

theorem continuous_quotient : Continuous fun q : Disc a b × Spin N => quotient hab s h q.1 q.2 :=
  (continuous_slab hab s h).div ((pendantWeight a b s h).continuous.comp continuous_snd)
    fun q => (pendantWeight_pos a b s h q.2).ne'

theorem integral_slab (u : Spin N) :
    ∫ z, slab hab s h z u ∂discLaw a b = pendantWeight a b s h u := by
  have hp := joinSpin_preserving hab
  have hc : Continuous fun t : Spin N => pendantFactor a b s h u t :=
    (continuous_pendantFactor a b s h).comp (Continuous.prodMk_right u)
  have h1 := integral_prod (μ := discLaw a b) (ν := XY.uniform)
    (fun q : Disc a b × Circle => pendantFactor a b s h u (joinSpin hab q))
      (integrable_continuous (hc.comp (continuous_joinSpin hab)))
  have h2 := integral_map (μ := (discLaw a b).prod XY.uniform) hp.measurable.aemeasurable
    (f := fun t : Spin N => pendantFactor a b s h u t) hc.aestronglyMeasurable
  rw [hp.map_eq] at h2
  exact h1.symm.trans h2.symm

theorem integral_quotient (u : Spin N) : ∫ z, quotient hab s h z u ∂discLaw a b = 1 := by
  simp only [quotient, integral_div, integral_slab]
  exact div_self (pendantWeight_pos a b s h u).ne'

section Bound

variable {s h}
include hab

theorem factor_mem (hs : 0 ≤ s) (hh : 0 ≤ h) (u t : Spin N) :
    Real.exp (-(h + s)) * Real.exp (inner ℝ u.val t.val) ≤ pendantFactor a b s h u t ∧
      pendantFactor a b s h u t ≤ Real.exp (h + s) * Real.exp (inner ℝ u.val t.val) := by
  have h1 := abs_le.mp (Anisotropy.abs_value_le a t)
  have h2 := Compare.planar_nonneg a b t
  have h3 := Compare.planar_le_one hab t
  have h4 := mul_le_mul_of_nonneg_left h1.1 hh
  have h5 := mul_le_mul_of_nonneg_left h1.2 hh
  have h6 := mul_le_mul_of_nonneg_left h3 hs
  have h7 := mul_nonneg hs h2
  rw [pendantFactor, ← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

theorem slab_mem (hs : 0 ≤ s) (hh : 0 ≤ h) (z : Disc a b) (u : Spin N) :
    Real.exp (-(h + s)) * density hab z u ≤ slab hab s h z u ∧
      slab hab s h z u ≤ Real.exp (h + s) * density hab z u := by
  have hc : Continuous fun x : Circle => Real.exp (inner ℝ u.val (joinSpin hab (z, x)).val) :=
    (continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp ((continuous_joinSpin hab).comp
      (Continuous.prodMk_right z)))).rexp
  have hp := integrable_continuous (μ := XY.uniform) (continuous_circle hab s h z u)
  simp only [density, slab, ← integral_const_mul]
  exact ⟨integral_mono ((integrable_continuous hc).const_mul _) hp fun x =>
      (factor_mem hab hs hh u _).1,
    integral_mono hp ((integrable_continuous hc).const_mul _) fun x =>
      (factor_mem hab hs hh u _).2⟩

theorem weight_mem (hs : 0 ≤ s) (hh : 0 ≤ h) (u : Spin N) :
    Real.exp (-(h + s)) * Pressure.base N ≤ pendantWeight a b s h u ∧
      pendantWeight a b s h u ≤ Real.exp (h + s) * Pressure.base N := by
  have hc : Continuous fun t : Spin N => Real.exp (inner ℝ u.val t.val) :=
    (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).rexp
  have hp : Integrable (fun t => pendantFactor a b s h u t) (sphereLaw N) :=
    integrable_continuous ((continuous_pendantFactor a b s h).comp (Continuous.prodMk_right u))
  rw [← Pressure.integral_base u, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono ((integrable_continuous hc).const_mul _) hp fun t =>
      (factor_mem hab hs hh u t).1,
    integral_mono hp ((integrable_continuous hc).const_mul _) fun t =>
      (factor_mem hab hs hh u t).2⟩

end Bound

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
