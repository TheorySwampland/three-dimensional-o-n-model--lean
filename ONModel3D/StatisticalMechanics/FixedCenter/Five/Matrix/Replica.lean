module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Mean
import Mathlib.Tactic

/-! The two replica experiments. The distinguished copy is `none`; the
remaining indices enumerate one or two independent replica groups. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real

variable {R : Type*} [Fintype R] {a ε : ℝ}

/-- Normalized indicator of the first group in the initial experiment. -/
def initialK (R : Type*) [Fintype R] : Option R → ℝ
  | none => 0
  | some _ => (√(Fintype.card R : ℝ))⁻¹

/-- Normalized difference of the two replica indicators. -/
def incrementK (R : Type*) [Fintype R] : Option (R ⊕ R) → ℝ
  | none => 0
  | some (.inl _) => (√(2 * Fintype.card R : ℝ))⁻¹
  | some (.inr _) => -(√(2 * Fintype.card R : ℝ))⁻¹

/-- Norm of the projection of the vector at the distinguished copy. -/
def zeroScale (R : Type*) [Fintype R] : ℝ := √(1 - 1 / (2 * Fintype.card R + 1 : ℝ))

theorem average_incrementK : average (incrementK R) = 0 := by
  simp [average, Fintype.sum_option, Fintype.sum_sum_type, incrementK]

variable [Nonempty R]

theorem half_le_zeroScale : 1 / 2 ≤ zeroScale R := by
  have h : 1 ≤ (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 1 / (2 * Fintype.card R + 1 : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  apply Real.le_sqrt_of_sq_le
  linarith

theorem zeroScale_pos : 0 < zeroScale R := lt_of_lt_of_le (by norm_num) half_le_zeroScale

theorem zeroScale_sq : zeroScale R ^ 2 = 1 - 1 / (2 * Fintype.card R + 1 : ℝ) :=
  Real.sq_sqrt (Real.sqrt_pos.mp zeroScale_pos).le

theorem zeroScale_le_one : zeroScale R ≤ 1 := by
  have hn : 0 ≤ 1 / (2 * Fintype.card R + 1 : ℝ) := by positivity
  nlinarith [zeroScale_sq (R := R)]

theorem initialK_unit : initialK R ⬝ᵥ initialK R = 1 := by
  have hn : (Fintype.card R : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, Fintype.sum_option, initialK, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sq, inv_pow]
  rw [Real.sq_sqrt (by positivity), mul_inv_cancel₀ hn]

theorem incrementK_unit : incrementK R ⬝ᵥ incrementK R = 1 := by
  have hn : 2 * (Fintype.card R : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, Fintype.sum_option, Fintype.sum_sum_type, incrementK,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, neg_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← sq, inv_pow]
  rw [Real.sq_sqrt (by positivity), ← add_mul, ← two_mul, mul_inv_cancel₀ hn]

theorem initialK_dot (x : Option R → ℝ) :
    initialK R ⬝ᵥ x = √(Fintype.card R : ℝ) * average (fun i => x (some i)) := by
  simp only [dotProduct, Fintype.sum_option, initialK, zero_mul, zero_add, ← Finset.mul_sum]
  rw [sum_eq_card_mul_average, ← mul_assoc]
  have h : 0 < (Fintype.card R : ℝ) := by positivity
  rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr h).ne' |>.mpr
    (Real.mul_self_sqrt h.le).symm]

theorem incrementK_dot (x : Option (R ⊕ R) → ℝ) :
    incrementK R ⬝ᵥ x = √((Fintype.card R : ℝ) / 2) *
      (average (fun i => x (some (.inl i))) - average (fun i => x (some (.inr i)))) := by
  have h : 0 < (Fintype.card R : ℝ) := by positivity
  have he : (√(2 * Fintype.card R : ℝ))⁻¹ * Fintype.card R =
      √((Fintype.card R : ℝ) / 2) := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity), ← Real.sqrt_mul (by positivity)]
    ring_nf
    exact (Real.sqrt_sq h.le).symm
  simp only [dotProduct, Fintype.sum_option, Fintype.sum_sum_type, incrementK,
    zero_mul, zero_add, ← Finset.mul_sum]
  rw [sum_eq_card_mul_average, sum_eq_card_mul_average, neg_mul, ← mul_assoc,
    ← mul_assoc, he]
  ring

variable [DecidableEq R]

/-- The unit vector along the projection of the distinguished coordinate. -/
def incrementE (R : Type*) [Fintype R] [DecidableEq R] : Option (R ⊕ R) → ℝ :=
  (zeroScale R)⁻¹ • (center _ *ᵥ Pi.single none 1)

omit [Nonempty R] in
theorem center_single_none :
    (center (Option (R ⊕ R)) *ᵥ Pi.single none 1) none =
      1 - 1 / (2 * Fintype.card R + 1 : ℝ) := by
  rw [center_mulVec]
  simp [average, two_mul]

theorem incrementE_none : incrementE R none = zeroScale R := by
  rw [incrementE, Pi.smul_apply, smul_eq_mul, center_single_none, ← zeroScale_sq, sq,
    inv_mul_cancel_left₀ zeroScale_pos.ne']

theorem incrementE_unit : incrementE R ⬝ᵥ incrementE R = 1 := by
  rw [incrementE, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    center_sq, single_dotProduct, one_mul, center_single_none, ← zeroScale_sq, sq,
    inv_mul_cancel_left₀ zeroScale_pos.ne', inv_mul_cancel₀ zeroScale_pos.ne']

theorem initial_frame : Frame 1 (Pi.single none 1) (initialK R) where
  symm := by simp [Matrix.IsSymm]
  idem := Matrix.one_mul _
  fix_e := one_mulVec _
  fix_k := one_mulVec _
  unit_e := by simp
  unit_k := initialK_unit
  orthogonal := by simp [initialK]

theorem increment_frame : Frame (center _) (incrementE R) (incrementK R) where
  symm := center_symm
  idem := center_idem
  fix_e := by rw [incrementE, Matrix.mulVec_smul, Matrix.mulVec_mulVec, center_idem]
  fix_k := center_fix average_incrementK
  unit_e := incrementE_unit
  unit_k := incrementK_unit
  orthogonal := by
    rw [incrementE, smul_dotProduct, center_dot, center_fix average_incrementK, single_dotProduct]
    simp [incrementK]

def initial (R : Type*) [Fintype R] [DecidableEq R] (a ε : ℝ) : Matrix (Option R) (Option R) ℝ :=
  skew 1 (Pi.single none 1) (initialK R) a ε

def increment (R : Type*) [Fintype R] [DecidableEq R] (a ε : ℝ) :
    Matrix (Option (R ⊕ R)) (Option (R ⊕ R)) ℝ :=
  skew (center _) (incrementE R) (incrementK R) a ε

theorem initial_dissipative (ha : 0 < a) (hε : ε ^ 2 = 1) :
    Dissipative (initial R a ε) (1 / (2 * a)) :=
  initial_frame.dissipative ha hε

theorem increment_dissipative (ha : 0 < a) (hε : ε ^ 2 = 1) :
    Dissipative (increment R a ε) (1 / (2 * a)) :=
  increment_frame.dissipative ha hε

theorem increment_const (a ε r : ℝ) : increment R a ε *ᵥ (fun _ => r) = 0 :=
  skew_center_const increment_frame _ _ _

theorem initial_none (a : ℝ) (hε : ε ^ 2 = 1) (x : Option R → ℝ) :
    (initial R a ε *ᵥ (ε • x)) none =
      a * √(Fintype.card R : ℝ) * average (fun i => x (some i)) - a * ε * x none := by
  rw [initial, skew_mulVec_signed _ _ _ _ hε, turn, initialK_dot]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same, initialK,
    one_mulVec]
  ring

theorem increment_none (a : ℝ) (hε : ε ^ 2 = 1) (x : Option (R ⊕ R) → ℝ) :
    (increment R a ε *ᵥ (ε • x)) none =
      a * zeroScale R * √((Fintype.card R : ℝ) / 2) *
        (average (fun i => x (some (.inl i))) - average (fun i => x (some (.inr i)))) -
        a * ε * (x none - average x) := by
  rw [increment, skew_mulVec_signed _ _ _ _ hε, turn, incrementK_dot, center_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, incrementK, incrementE_none]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
