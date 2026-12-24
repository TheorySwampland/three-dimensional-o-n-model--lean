module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! Circle systems with varying radii, uniform-phase-diagram/arm/diagonal.md, lines 1–12.
The field is a coupling to one more site. The Fourier integrals of all integer
charges are kept without normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open MeasureTheory PhaseDiagram

variable {V : Type} [Fintype V]

/-- The character with integer multiplicities. -/
def phase (r : V → ℤ) : XY.Charge V := ∏ x, XY.evaluation x ^ r x

theorem phase_add (r s : V → ℤ) : phase (r + s) = phase r * phase s := by
  simp only [phase, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem phase_zero : phase (0 : V → ℤ) = 1 := by simp [phase]

theorem phase_neg (r : V → ℤ) : phase (-r) = (phase r)⁻¹ := by
  simp only [phase, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem phase_single [DecidableEq V] (x : V) (n : ℤ) :
    phase (Pi.single x n) = XY.evaluation x ^ n := by
  rw [phase, Finset.prod_eq_single x]
  · rw [Pi.single_eq_same]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, zpow_zero]
  · exact fun h => (h (Finset.mem_univ x)).elim

section Hop

variable {V : Type} [DecidableEq V]

/-- Move one unit of charge from `x` to `y`. -/
def hop (x y : V) : V → ℤ := Pi.single y 1 - Pi.single x 1

theorem hop_add (x y z : V) : hop x y + hop y z = hop x z := by
  unfold hop
  abel

theorem hop_neg (x y : V) : -hop x y = hop y x := by
  unfold hop
  abel

@[simp] theorem hop_self (x : V) : hop x x = 0 := sub_self _

end Hop

theorem phase_hop [DecidableEq V] (x y : V) (z : V → Circle) : phase (hop x y) z = z y / z x := by
  rw [hop, sub_eq_add_neg, phase_add, phase_neg, phase_single, phase_single, zpow_one, zpow_one,
    div_eq_mul_inv]
  rfl

/-- The exponent for the radii `R`. -/
def energy (B : V → V → ℝ) (R : V → ℝ) (z : V → Circle) : ℝ :=
  1 / 2 * ∑ x, ∑ y, B x y * (R x * R y) * XY.re (z x / z y)

/-- The integral of a character against the weight. -/
def value (B : V → V → ℝ) (r : V → ℤ) (R : V → ℝ) : ℝ :=
  ∫ z, XY.re (phase r z) * Real.exp (energy B R z) ∂XY.product V

/-- The radii between zero and one. -/
def box (V : Type) : Set (V → ℝ) := {R | ∀ x, R x ∈ Set.Icc (0 : ℝ) 1}

/-- Symmetric nonnegative couplings without loops. -/
structure Coupling (B : V → V → ℝ) : Prop where
  symm : ∀ x y, B x y = B y x
  loop : ∀ x, B x x = 0
  nonneg : ∀ x y, 0 ≤ B x y

omit [Fintype V] in
theorem continuous_ratio (x y : V) : Continuous fun z : V → Circle => XY.re (z x / z y) :=
  XY.continuous_re.comp ((continuous_apply x).div' (continuous_apply y))

theorem continuous_phase (r : V → ℤ) : Continuous fun z : V → Circle => XY.re (phase r z) :=
  XY.continuous_re.comp (map_continuous (phase r))

theorem continuous_energy (B : V → V → ℝ) :
    Continuous fun p : (V → ℝ) × (V → Circle) => energy B p.1 p.2 :=
  continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_const.mul (((continuous_apply x).comp continuous_fst).mul
      ((continuous_apply y).comp continuous_fst))).mul ((continuous_ratio x y).comp continuous_snd))

theorem abs_re_le_one (z : Circle) : |XY.re z| ≤ 1 := by
  simpa [XY.re] using Complex.abs_re_le_norm (z : ℂ)

theorem integrable {F : (V → Circle) → ℝ} (hF : Continuous F) : Integrable F (XY.product V) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous_value (B : V → V → ℝ) (r : V → ℤ) : Continuous (value B r) := by
  have h := continuous_parametric_integral_of_continuous (μ := XY.product V) (s := Set.univ)
    (f := fun R z => XY.re (phase r z) * Real.exp (energy B R z))
    (((continuous_phase r).comp continuous_snd).mul (continuous_energy B).rexp) isCompact_univ
  rw [Measure.restrict_univ] at h
  exact h

/-- All integrals are bounded together on the unit box. -/
theorem abs_value_le {B : V → V → ℝ} (hB : Coupling B) (r : V → ℤ) {R : V → ℝ}
    (hR : ∀ x, R x ∈ Set.Icc (0 : ℝ) 1) :
    |value B r R| ≤ Real.exp (∑ x, ∑ y, B x y) := by
  have he (z : V → Circle) : energy B R z ≤ ∑ x, ∑ y, B x y := by
    have h0 : 0 ≤ ∑ x, ∑ y, B x y :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hB.nonneg x y
    have h1 : ∑ x, ∑ y, B x y * (R x * R y) * XY.re (z x / z y) ≤ ∑ x, ∑ y, B x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have h2 : R x * R y ≤ 1 := 
        (mul_le_mul (hR x).2 (hR y).2 (hR y).1 zero_le_one).trans_eq (one_mul 1)
      have h3 : 0 ≤ B x y * (R x * R y) := mul_nonneg (hB.nonneg x y) (mul_nonneg (hR x).1 (hR y).1)
      calc _ ≤ B x y * (R x * R y) * 1 :=
            mul_le_mul_of_nonneg_left (abs_le.mp (abs_re_le_one _)).2 h3
        _ ≤ B x y := by
            rw [mul_one]
            exact mul_le_of_le_one_right (hB.nonneg x y) h2
    rw [energy]
    linarith only [h0, h1]
  have h := norm_integral_le_of_norm_le_const (μ := XY.product V)
    (f := fun z => XY.re (phase r z) * Real.exp (energy B R z))
    (C := Real.exp (∑ x, ∑ y, B x y)) (Filter.Eventually.of_forall fun z => ?_)
  · simpa [value] using h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (abs_re_le_one _)).trans
      (Real.exp_le_exp.mpr (he z))

/-- The couplings of the characters `z x / z y` for the radii `R`. -/
def rate (B : V → V → ℝ) (R : V → ℝ) (p : V × V) : ℝ := 1 / 2 * (B p.1 p.2 * (R p.1 * R p.2))

/-- The character of an ordered pair. -/
def pairing (p : V × V) : XY.Charge V := XY.evaluation p.1 / XY.evaluation p.2

theorem exp_energy (B : V → V → ℝ) (R : V → ℝ) (z : V → Circle) :
    Real.exp (energy B R z) = XY.angleWeight pairing (rate B R) 1 z := by
  rw [energy, XY.angleWeight, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.one_apply, mul_one, rate, ← mul_assoc]
  rfl

theorem value_eq (B : V → V → ℝ) (r : V → ℤ) (R : V → ℝ) :
    value B r R = XY.coefficient pairing (rate B R) (phase r) := by
  simp only [value, XY.coefficient, exp_energy]

omit [Fintype V] in
theorem rate_nonneg {B : V → V → ℝ} (hB : Coupling B) {R : V → ℝ} (hR : ∀ x, 0 ≤ R x)
    (p : V × V) : 0 ≤ rate B R p :=
  mul_nonneg (by norm_num) (mul_nonneg (hB.nonneg _ _) (mul_nonneg (hR _) (hR _)))

theorem value_nonneg {B : V → V → ℝ} (hB : Coupling B) (r : V → ℤ) {R : V → ℝ}
    (hR : ∀ x, 0 ≤ R x) : 0 ≤ value B r R := by
  rw [value_eq]
  exact XY.coefficient_nonneg _ (rate_nonneg hB hR) _

theorem value_zero_pos (B : V → V → ℝ) (R : V → ℝ) : 0 < value B 0 R := by
  rw [value_eq, phase_zero, XY.coefficient_one]
  exact XY.partition_pos _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
