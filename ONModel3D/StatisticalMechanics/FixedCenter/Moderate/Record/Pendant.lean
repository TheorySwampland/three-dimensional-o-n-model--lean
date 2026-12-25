module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Sparse

/-! The record of all pendants is a sparse record whose strength is the probability of the
coins, up to the square of the size of the field and of the anisotropy. See
research/critical-state/work/moderate.md, section 三, item 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Domination (pendantWeight pendantWeight_pos)
variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {s h p : ℝ}

/-- The uniform lower bound of the densities. -/
def bottom : ℝ := Real.exp (-6)

/-- The constant in the cost of a pendant reading. -/
def toll : ℝ := 2 * Real.exp 2 + 32 * Real.exp 12

theorem one_le_toll : 1 ≤ toll := by
  have h1 := Real.one_le_exp (zero_le_two (α := ℝ))
  have h2 := Real.exp_pos 12
  unfold toll
  linarith

theorem bottom_le : bottom ≤ 1 / 2 := by
  have h1 := Real.add_one_le_exp (6 : ℝ)
  rw [bottom, Real.exp_neg, one_div]
  exact inv_anti₀ two_pos (by linarith)

theorem exp_neg_one_le_density (z : Disc a b) (u : Spin N) : Real.exp (-1) ≤ density hab z u := by
  have hc : Continuous fun x : Circle => Real.exp (inner ℝ u.val (joinSpin hab (z, x)).val) :=
    (continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp ((continuous_joinSpin hab).comp
      (Continuous.prodMk_right z)))).rexp
  refine le_trans (by simp) (integral_mono (integrable_const (Real.exp (-1)))
    (integrable_continuous (μ := XY.uniform) hc) fun x => Real.exp_le_exp.mpr ?_)
  exact (abs_le.mp (Compare.abs_inner_le_one u (joinSpin hab (z, x)))).1

theorem base_mem (u : Spin N) :
    Real.exp (-1) ≤ Pressure.base N ∧ Pressure.base N ≤ Real.exp 1 := by
  have hc : Continuous fun t : Spin N => Real.exp (inner ℝ u.val t.val) :=
    (continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).rexp
  have hi := integrable_continuous (μ := sphereLaw N) hc
  rw [← Pressure.integral_base u]
  constructor
  · exact le_trans (by simp) (integral_mono (integrable_const (Real.exp (-1))) hi fun t =>
      Real.exp_le_exp.mpr (abs_le.mp (Compare.abs_inner_le_one u t)).1)
  · exact (integral_mono hi (integrable_const (Real.exp 1)) fun t =>
      Real.exp_le_exp.mpr (abs_le.mp (Compare.abs_inner_le_one u t)).2).trans (by simp)

/-- The conditional density lies between two multiples of the reference density. -/
theorem quotient_mem (hs : 0 ≤ s) (hh : 0 ≤ h) (z : Disc a b) (u : Spin N) :
    Real.exp (-(2 * (h + s))) * ((Pressure.base N)⁻¹ * density hab z u) ≤ quotient hab s h z u ∧
      quotient hab s h z u ≤
        Real.exp (2 * (h + s)) * ((Pressure.base N)⁻¹ * density hab z u) := by
  obtain ⟨h1, h2⟩ := slab_mem hab hs hh z u
  obtain ⟨h3, h4⟩ := weight_mem hab hs hh u
  have hb := Pressure.base_pos N
  have hw := pendantWeight_pos a b s h u
  have hd := density_nonneg hab z u
  rw [quotient, le_div_iff₀ hw, div_le_iff₀ hw]
  have h5 : Real.exp (-(2 * (h + s))) = Real.exp (-(h + s)) * Real.exp (-(h + s)) := by
    rw [← Real.exp_add]
    ring_nf
  have h6 : Real.exp (2 * (h + s)) = Real.exp (h + s) * Real.exp (h + s) := by
    rw [← Real.exp_add]
    ring_nf
  have h7 : Real.exp (-(h + s)) * Real.exp (h + s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  constructor
  · refine le_trans ?_ h1
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    rw [h5]
    field_simp
    linear_combination density hab z u * h7
  · refine h2.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [h6]
    field_simp
    linear_combination (-(density hab z u)) * h7

theorem bottom_le_quotient (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (z : Disc a b)
    (u : Spin N) : bottom ≤ quotient hab s h z u := by
  refine le_trans ?_ (quotient_mem hab hs hh z u).1
  have h1 := inv_anti₀ (Pressure.base_pos N) (base_mem u).2
  rw [← Real.exp_neg] at h1
  have h2 := mul_le_mul h1 (exp_neg_one_le_density hab z u) (Real.exp_pos _).le
    (inv_nonneg.mpr (Pressure.base_pos N).le)
  have h3 := mul_le_mul (Real.exp_le_exp.mpr (by linarith : (-4 : ℝ) ≤ -(2 * (h + s)))) h2
    (by positivity) (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) h3
  rw [← Real.exp_add, ← Real.exp_add, bottom]
  norm_num

/-- The distance to the reference density. -/
theorem abs_quotient_sub_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (z : Disc a b)
    (u : Spin N) : |quotient hab s h z u - (Pressure.base N)⁻¹ * density hab z u| ≤
      2 * Real.exp 6 * (h + s) := by
  obtain ⟨h1, h2⟩ := quotient_mem hab hs hh z u
  set d := (Pressure.base N)⁻¹ * density hab z u with hd
  have h0 : 0 ≤ d := mul_nonneg (inv_nonneg.mpr (Pressure.base_pos N).le) (density_nonneg hab z u)
  have h3 : d ≤ Real.exp 2 := by
    have h4 := inv_anti₀ (Real.exp_pos _) (base_mem u).1
    rw [← Real.exp_neg, neg_neg] at h4
    refine (mul_le_mul h4 (density_le hab z u) (density_nonneg hab z u)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    norm_num
  set y := 2 * (h + s) with hy
  have hy0 : 0 ≤ y := by positivity
  have h5 : Real.exp y - 1 ≤ y * Real.exp 4 := by
    have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h6
    have h7 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : y ≤ 4)) hy0
    linarith
  have h8 : 1 - Real.exp (-y) ≤ y * Real.exp 4 := by
    have h9 := Real.add_one_le_exp (-y)
    have h10 := le_mul_of_one_le_right hy0 (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4))
    linarith
  have h11 : d * (y * Real.exp 4) ≤ 2 * Real.exp 6 * (h + s) := by
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    rw [show (6 : ℝ) = 2 + 4 by norm_num, Real.exp_add, hy]
    ring
  have h12 := mul_le_mul_of_nonneg_left h5 h0
  have h13 := mul_le_mul_of_nonneg_left h8 h0
  rw [abs_le]
  constructor <;> linarith

variable {T : Type}

theorem reading_true (t : T) (z : Disc a b) (y : Bool) :
    reading hab s h t ((true, z), y) = fun ω => quotient hab s h z (ω t) := by
  funext ω
  simp [reading, bit]

theorem reading_false (t : T) (z : Disc a b) (y : Bool) :
    reading hab s h t ((false, z), y) = fun _ => 1 := by
  funext ω
  simp [reading, bit]

theorem bottom_le_reading (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (t : T)
    (x : Outcome a b) (ω : T → Spin N) : bottom ≤ reading hab s h t x ω := by
  obtain ⟨⟨x, z⟩, y⟩ := x
  cases x
  · rw [reading_false]
    exact bottom_le.trans (by norm_num)
  · rw [reading_true]
    exact bottom_le_quotient hab hs hs1 hh hh1 z (ω t)

theorem kernel_reading (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : Kernel (outcomeLaw a b p) (reading (T := T) hab s h) where
  continuous t := by
    have h1 : Continuous fun q : Outcome a b × (T → Spin N) => (q.1.1.2, q.2 t) := by fun_prop
    exact continuous_const.add ((continuous_bit.comp (by fun_prop)).mul
      (((continuous_quotient hab s h).comp h1).sub continuous_const))
  pos t x ω := (Real.exp_pos _).trans_le (bottom_le_reading hab hs hs1 hh hh1 t x ω)
  total t ω := by
    have h0 : Continuous fun z : Disc a b => (z, ω t) := Continuous.prodMk_left (ω t)
    have hc := Continuous.comp (g := fun q : Disc a b × Spin N => quotient hab s h q.1 q.2)
      (continuous_quotient hab s h) h0
    have h1 := integral_outcome (a := a) (b := b) hp hp1
      (g := fun q => 1 + bit q.1 * (quotient hab s h q.2 (ω t) - 1))
      (continuous_const.add ((continuous_bit.comp continuous_fst).mul
        ((hc.comp continuous_snd).sub continuous_const)))
    refine h1.trans ?_
    simp [bit, integral_quotient]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
