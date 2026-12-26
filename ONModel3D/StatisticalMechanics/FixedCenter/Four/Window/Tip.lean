module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Orientation

/-! Bounds on the four leaf factors at fixed local complex data.
The source and target variables are kept separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)

def tip (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (i : Arm) (y : Spin N) :=
  Complex.exp ((L i : ℂ) * coupling G a x i y -
    (((G.β + s * ‖x.1 i.2‖^2) * ‖spin G i.2 y‖^2 / 2 : ℝ) : ℂ))

def side (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (o : Bool) (y : Spin N) :=
  ∏ p, tip G s a L x (o,p) y

def allowance (x : Sample m) (o : Bool) :=
  Real.exp (∑ p : Bool, Real.exp 2 * ‖x.1 p‖ * ‖Polar.last (x.2 (o,p))‖)

def strip (a : ℝ) (σ : V → Spin N) :=
  Complex.exp (-(G.β:ℂ) * Trace.bond G.c G.d 0 (σ (G.u e)) (σ (G.v e))) *
  Complex.exp (-(G.β:ℂ) * Trace.bond G.a G.b a (σ (G.u e)) (σ (G.v e)))

def insertions (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (σ : V → Spin N) :=
  side G s a L x true (σ (G.u e)) * side G s a L x false (σ (G.v e))

def packet (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (σ : V → Spin N) :=
  insertions G e s a L x σ * strip G e 0 σ

theorem spin_le (p : Bool) (y : Spin N) : ‖spin G p y‖ ≤ 1 := by
  unfold spin
  split
  · exact Trace.norm_coord_le G.axes.ab _
  · exact Trace.norm_coord_le G.axes.cd _

theorem continuous_spin (p : Bool) : Continuous (spin G p) := by
  unfold spin
  split <;> exact QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord _ _

theorem angle_le (ha : |a| ≤ 1) (i : Arm) : |angle a i| ≤ 1 := by
  unfold angle
  split
  · exact ha
  simp

theorem norm_dot (ha : |a| ≤ 1) (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖Normal.dot a z w‖ ≤ Real.exp 1 * ‖z‖ := by
  have h₁ : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp ha).2
  have h₂ : Real.exp (-a) ≤ Real.exp 1 := Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp ha).1)
  unfold Normal.dot
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (half_pos (Real.exp_pos _)).le]
  refine (add_le_add
    (mul_le_mul (div_le_div_of_nonneg_right h₂ (by norm_num))
      (mul_le_of_le_one_right (norm_nonneg _) hw) (by positivity) (by positivity))
    (mul_le_mul (div_le_div_of_nonneg_right h₁ (by norm_num))
      (mul_le_of_le_one_right (norm_nonneg _) hw) (by positivity) (by positivity))).trans_eq ?_
  ring

variable {L : Arm → ℝ}

theorem norm_tip (hs : 0 ≤ s) (ha : |a| ≤ 1) (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (x : Sample m) (i : Arm) (y : Spin N) :
    ‖tip G s a L x i y‖ ≤ Real.exp (Real.exp 2 * ‖x.1 i.2‖ * ‖Polar.last (x.2 i)‖) := by
  have hβ := G.pos
  have hpos := zero_le_one.trans (hL i).1
  have h := norm_dot (show |-(angle a i)| ≤ 1 by rw [abs_neg]; exact angle_le ha i)
    (x.1 i.2 * Polar.last (x.2 i)) _ (spin_le G i.2 y)
  rw [norm_mul] at h
  rw [tip, Complex.norm_exp, Real.exp_le_exp, Complex.sub_re, Complex.ofReal_re]
  refine (sub_le_self _ (by positivity)).trans ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  refine (mul_le_mul (hL i).2 h (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  ring

theorem norm_side (hs : 0 ≤ s) (ha : |a| ≤ 1) (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (x : Sample m) (o : Bool) (y : Spin N) : ‖side G s a L x o y‖ ≤ allowance x o := by
  rw [side, norm_prod, allowance, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => norm_tip G hs ha hL x (o,p) y)

theorem continuous_tip (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (i : Arm) :
    Continuous (tip G s a L x i) := by
  have := continuous_spin G i.2
  unfold tip coupling Normal.dot
  fun_prop

theorem continuous_side (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (o : Bool) :
    Continuous (side G s a L x o) :=
  continuous_finsetProd _ fun _ _ => continuous_tip G _ _ _ _ _

theorem allowance_pos (x : Sample m) (o : Bool) : 0 < allowance x o := Real.exp_pos _

theorem bound_pos (β : ℝ) (x : Sample m) : 0 < bound β x := Real.exp_pos _

theorem bound_eq (β : ℝ) (x : Sample m) :
    bound β x = allowance x true * allowance x false * Real.exp (2 * β * Real.cosh 1) := by
  rw [bound, allowance, allowance, Fintype.sum_prod_type, Fintype.sum_bool, Real.exp_add,
    Real.exp_add, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
