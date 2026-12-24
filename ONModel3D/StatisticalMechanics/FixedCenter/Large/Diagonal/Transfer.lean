module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation

/-! The normalized Fourier coefficients of a circle system at fixed radii and the
exchange of one charge, uniform-phase-diagram/embedding/energy.md, (3)–(4), for at
most three units of charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (Graph)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm (labels legSum fourier_leg)

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {R : V → ℝ}

/-- The normalized coefficient of a charge. -/
def corr (B : V → V → ℝ) (R : V → ℝ) (r : V → ℤ) : ℝ :=
  XY.fourier pairing (rate B R) (phase r)

omit [DecidableEq V] in
theorem value_eq_corr (r : V → ℤ) : value B r R = value B 0 R * corr B R r := by
  have h := (value_zero_pos B R).ne'
  rw [corr, XY.fourier, ← value_eq, ← XY.coefficient_one, ← phase_zero, ← value_eq,
    mul_div_cancel₀ _ h]

/-- The graph of all ordered pairs at the given radii. -/
def pairs (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) : Graph V (V × V) where
  left := Prod.fst
  right := Prod.snd
  coupling := rate B R
  nonneg := rate_nonneg hB hR

omit [DecidableEq V] in
theorem corr_nonneg (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (r : V → ℤ) : 0 ≤ corr B R r :=
  XY.fourier_nonneg _ (rate_nonneg hB hR) _

omit [DecidableEq V] in
theorem corr_le_one (r : V → ℤ) : corr B R r ≤ 1 := XY.Current.fourier_le_one _ _ _

omit [DecidableEq V] in
theorem corr_zero : corr B R 0 = 1 := by
  rw [corr, phase_zero, XY.fourier_one]

omit [DecidableEq V] in
theorem corr_neg (r : V → ℤ) : corr B R (-r) = corr B R r := by
  rw [corr, phase_neg, XY.Current.fourier_inv, corr]

/-- One unit of charge. -/
def one (x : V) : V → ℤ := Pi.single x 1

theorem phase_one (x : V) : phase (one x) = XY.evaluation x := by
  rw [one, phase_single, zpow_one]

omit [Fintype V] in
theorem hop_eq (x y : V) : hop x y = one y - one x := rfl

omit [DecidableEq V] in
theorem phase_sub (r s : V → ℤ) : phase (r - s) = phase r / phase s := by
  rw [sub_eq_add_neg, phase_add, phase_neg, div_eq_mul_inv]

theorem phase_exchange (r : V → ℤ) (a w : V) :
    phase r * XY.evaluation w / XY.evaluation a = phase (r + one w - one a) := by
  rw [phase_sub, phase_add, phase_one, phase_one]

/-- The charge at `a` ends at one of three opposite charges. -/
theorem leg_three (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (s : V → ℤ) (a b c x y z : V) :
    corr B R (one a + one b + one c - one x - one y - one z + s) * corr B R s ≤
      corr B R (one b + one c - one y - one z + s) * corr B R (hop x a + s) +
      corr B R (one b + one c - one x - one z + s) * corr B R (hop y a + s) +
      corr B R (one b + one c - one x - one y + s) * corr B R (hop z a + s) := by
  let r := one a + one b + one c - one x - one y - one z + s
  have h := fourier_leg (pairs hB hR) (rate_nonneg hB hR) (phase r) (phase s) a [b, c] [x, y, z] (by
    rw [← phase_sub]
    simp only [labels, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← phase_one, ← phase_add, ← phase_sub]
    congr 1
    simp only [r]
    abel)
  have he (w : V) := phase_exchange r a w
  have he' (w : V) : phase s * XY.evaluation a / XY.evaluation w = phase (hop w a + s) := by
    rw [phase_exchange, hop_eq]
    congr 1
    abel
  simp only [legSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he, he'] at h
  have h1 : r + one x - one a = one b + one c - one y - one z + s := by
    simp only [r]
    abel
  have h2 : r + one y - one a = one b + one c - one x - one z + s := by
    simp only [r]
    abel
  have h3 : r + one z - one a = one b + one c - one x - one y + s := by
    simp only [r]
    abel
  rw [h1, h2, h3] at h
  refine h.trans (le_of_eq ?_)
  rw [← add_assoc]
  rfl

/-- The charge at `a` ends at one of two opposite charges. -/
theorem leg_two (hB : Coupling B) (hR : ∀ x, 0 ≤ R x) (a b x y : V) :
    corr B R (one a + one b - one x - one y) ≤
      corr B R (hop y b) * corr B R (hop x a) + corr B R (hop x b) * corr B R (hop y a) := by
  let r := one a + one b - one x - one y
  have h := fourier_leg (pairs hB hR) (rate_nonneg hB hR) (phase r) 1 a [b] [x, y] (by
    rw [div_one]
    simp only [labels, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← phase_one, ← phase_add, ← phase_sub]
    congr 1
    simp only [r]
    abel)
  have he (w : V) := phase_exchange r a w
  have he' (w : V) : 1 * XY.evaluation a / XY.evaluation w = phase (hop w a) := by
    rw [hop_eq, phase_sub, phase_one, phase_one, one_mul]
  simp only [legSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, he, he',
    XY.fourier_one, mul_one] at h
  have h1 : r + one x - one a = hop y b := by
    simp only [r, hop_eq]
    abel
  have h2 : r + one y - one a = hop x b := by
    simp only [r, hop_eq]
    abel
  rw [h1, h2] at h
  exact h

/-- The balance of all charges moved across the edges at one site. -/
theorem corr_balance (hB : Coupling B) (r : V → ℤ) (x : V) : (r x : ℝ) * corr B R r =
    ∑ y, B x y * (R x * R y) * (1 / 2 * (corr B R (r + hop x y) - corr B R (r + hop y x))) := by
  have h := charge_value hB r R x
  have hz := value_zero_pos B R
  simp only [value_eq_corr (B := B) (R := R) r, value_eq_corr (B := B) (R := R) (r + _)] at h
  apply mul_left_cancel₀ hz.ne'
  rw [mul_left_comm, h, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
