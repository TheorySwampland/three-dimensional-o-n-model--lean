module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Shell

/-! One set of constants for all large dyadic scales, summable/duration.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical (susceptibility slidingConstant)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Growth (charge_le_axis axial_pos axial_anti double_pos double_anti radius_cast radius_add)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The single charge in the form of `Frame`. -/
theorem single_le {E K r : ℝ} {B l : ℕ} {A : ℝ} (hA0 : 0 ≤ A) (hr : 0 ≤ r) (hE : 1 ≤ E)
    (hK : E ≤ K) (hA : A ≤ E * r ^ 5) (hl : 1 ≤ l) :
    l.factorial * A ^ l ≤ (K * l ^ (B + 1) * (r ^ 2 * √r)) ^ (2 * l) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hK1 := hE.trans hK
  have hf : (l.factorial : ℝ) ≤ l ^ l := by exact_mod_cast Nat.factorial_le_pow l
  have hq : (√r) ^ 2 = r := Real.sq_sqrt hr
  have hp : (l : ℝ) ≤ (l ^ (B + 1)) ^ 2 := by
    rw [← pow_mul]
    exact le_self_pow₀ hl1 (by omega)
  have hb : l * A ≤ (K * l ^ (B + 1) * (r ^ 2 * √r)) ^ 2 := by
    calc
      _ ≤ (l ^ (B + 1)) ^ 2 * (K ^ 2 * r ^ 5) := by
        refine mul_le_mul hp (hA.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))) hA0
          (by positivity)
        nlinarith
      _ = K ^ 2 * (l ^ (B + 1)) ^ 2 * (r ^ 4 * r) := by ring
      _ = K ^ 2 * (l ^ (B + 1)) ^ 2 * (r ^ 4 * √r ^ 2) := by rw [hq]
      _ = _ := by ring
  calc
    _ ≤ (l : ℝ) ^ l * A ^ l := by gcongr
    _ = (l * A) ^ l := (mul_pow _ _ _).symm
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hb l).trans_eq (pow_mul _ 2 l).symm

/-- The double charge in the form of `Frame`. -/
theorem double_le {D E K r b : ℝ} {B l : ℕ} {A : ℝ} (hA0 : 0 ≤ A) (hE : 1 ≤ E)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hK : |D| * E ≤ K) (hA : A ≤ E * (r ^ 3 * b) ^ 2) (hl : 1 ≤ l) :
    (D * l ^ B) ^ (2 * l) * A ^ l ≤ (K * l ^ (B + 1) * (r ^ 3 * b)) ^ (2 * l) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ |D| * E).trans hK
  have hs : (D * l ^ B) ^ 2 * A ≤ (K * l ^ (B + 1) * (r ^ 3 * b)) ^ 2 := by
    calc
      _ = (|D| * l ^ B) ^ 2 * A := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ (|D| * l ^ B) ^ 2 * (E ^ 2 * (r ^ 3 * b) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
          (by positivity)
        exact le_self_pow₀ hE two_ne_zero
      _ = (|D| * E * l ^ B * (r ^ 3 * b)) ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        omega
  calc
    _ = ((D * l ^ B) ^ 2 * A) ^ l := by rw [pow_mul, ← mul_pow]
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hs l).trans_eq (pow_mul _ 2 l).symm

/-- The box `Q` at the scale `2 ^ n`. -/
def outer (q n : ℕ) : Finset Site := box (2 ^ q * 2 ^ n)

theorem exists_frame (h : BoundaryState β ν) (hij : i ≠ j) (hb : RowBound i j ν) {a : ℝ}
    (ha : 0 < a) (hlim : Tendsto (fun R : ℕ => (R : ℝ) * axial i j ν R) atTop (𝓝 a))
    {D : ℝ} {B : ℕ} (hpow : ∀ᶠ n : ℕ in atTop, DoubleMoment i j ν D B (2 ^ n))
    {α : ℝ} (hα : 0 < α) (M : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∃ q : ℕ, ∀ᶠ n : ℕ in atTop,
      ((2 ^ n : ℕ) : ℝ) * axial i j ν (2 ^ n) ≤ K ∧
      ∀ I : Finset Site, (∀ x ∈ I, α * ((2 ^ n : ℕ) : ℝ) ≤ ‖x‖ ∧ x ∈ box (M * 2 ^ n)) →
        Frame i j ν (B + 1) C K ((2 ^ n : ℕ) : ℝ) (double i j ν (2 ^ n)) (axial i j ν (2 ^ n))
          I (box (2 ^ n)) (outer q n) := by
  obtain ⟨S, hS⟩ := hlim.bddAbove_range
  have hS' (R : ℕ) : (R : ℝ) * axial i j ν R ≤ S := hS ⟨R, rfl⟩
  have hS0 : 0 ≤ S := (mul_nonneg (Nat.cast_nonneg 1) (axial_pos h hij 1).le).trans (hS' 1)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, M + 1 ≤ 2 ^ q := ⟨M + 1, Nat.lt_two_pow_self.le⟩
  set c := slidingConstant * susceptibility ν 1
  set E₁ := 216 * |c| * (2 ^ q) ^ 5 + 1
  set E₂ := ((2 ^ q : ℕ) : ℝ) ^ 3 * (2 * ((2 ^ q : ℕ) : ℝ) + 1) ^ 3
  have hq1 : (1 : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hE₁ : 1 ≤ E₁ := le_add_of_nonneg_left (by positivity)
  have hE₂ : 1 ≤ E₂ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) (one_le_pow₀ (by linarith))
  set K := E₁ + |D| * E₂ + 2 / a + S + (2 * ((2 ^ q : ℕ) : ℝ) + 1) ^ 3
  have hDE : 0 ≤ |D| * E₂ := by positivity
  have ha2 : 0 ≤ 2 / a := by positivity
  have hcq : 0 ≤ (2 * ((2 ^ q : ℕ) : ℝ) + 1) ^ 3 := by positivity
  refine ⟨S / α, K, by positivity, by linarith, q, ?_⟩
  have hpw : Tendsto (fun n : ℕ => 2 ^ n) atTop (atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hlow := hpw.eventually (hlim.eventually (lt_mem_nhds (half_lt_self ha)))
  filter_upwards [hlow, (tendsto_add_atTop_nat q).eventually hpow] with n hn hd
  have hR : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  set R := 2 ^ n
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : 1 ≤ 2 ^ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcard : ((box (2 ^ q * R)).card : ℝ) ≤ (2 * ((2 ^ q : ℕ) : ℝ) + 1) ^ 3 * R ^ 3 :=
    Stiffness.Compact.box_card_le (2 ^ q) hR
  have hsub : M * R + R ≤ 2 ^ q * R := by
    calc
      _ = (M + 1) * R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hq
  refine ⟨(hS' R).trans (by linarith), fun I hI => ?_⟩
  have hbox (x) (hx : x ∈ I) : radius x ≤ M * R := radius_le.mpr (hI x hx).2
  refine
    { scale := hR'
      const := by linarith
      cost := by positivity
      double_pos := double_pos h hij R
      axial_pos := axial_pos h hij R
      double_le := double_le_axial h hij hb R
      lower := ?_
      inner := fun y hy => ?_
      shift := fun x hx w hw => ?_
      card_shell := ?_
      card_shift := ?_
      card_box := ?_
      single := fun l hl => ?_
      double := fun l hl => ?_ }
  · have h1 : 1 ≤ 2 / a * (R * axial i j ν R) := by
      rw [div_mul_eq_mul_div, one_le_div ha]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (axial_pos h hij R).le))
  · rw [two_unit h, sub_zero, le_div_iff₀ hα]
    have h1 := charge_le_axis h hij one_ne_zero y
    have h2 : α * R ≤ radius y := (hI y hy).1.trans_eq (radius_cast y).symm
    calc
      _ ≤ R * charge i j 1 ν (axis (radius y)) * α := by gcongr
      _ = α * R * axial i j ν (radius y) := by rw [axial]; ring
      _ ≤ radius y * axial i j ν (radius y) :=
        mul_le_mul_of_nonneg_right h2 (axial_pos h hij _).le
      _ ≤ S := hS' _
  · exact radius_le.mp ((radius_add x w).trans
      ((add_le_add (hbox x hx) (radius_le.mpr hw)).trans hsub))
  · have h1 : I ⊆ box (2 ^ q * R) := fun x hx =>
      radius_le.mp ((hbox x hx).trans ((Nat.le_add_right _ _).trans hsub))
    exact (Nat.cast_le.mpr (Finset.card_le_card h1)).trans (hcard.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · rw [Pressure.box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  · exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine (single_moment h hij hb hL).trans (single_le (E := E₁) ?_ (by positivity) hE₁
      (by linarith) ?_ hl)
    · have := positive h hij {full (box (2 ^ q * R))} {full (box (2 ^ q * R))}
        (by simpa using full_nonneg _) (by simpa using full_nonneg _)
      exact this.trans (two_box_le h hij hL)
    · push_cast
      calc
        _ = 216 * c * (2 ^ q) ^ 5 * R ^ 5 := by ring
        _ ≤ E₁ * R ^ 5 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 216 * c * (2 ^ q) ^ 5 ≤ 216 * |c| * (2 ^ q) ^ 5 := by gcongr; exact le_abs_self c
          linarith
  · have h1 := hd (fun _ => 1) l hl
    rw [show 2 ^ (n + q) = 2 ^ q * R by rw [pow_add, mul_comm]] at h1
    simp only [one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    refine h1.trans (double_le (E := E₂) (by positivity) hE₂ (by positivity)
      (double_pos h hij R).le (by linarith) ?_ hl)
    have h2 : double i j ν (2 ^ q * R) ≤ double i j ν R :=
      double_anti h hij (Nat.le_mul_of_pos_left _ (by positivity))
    have h3 := (double_pos h hij (2 ^ q * R)).le
    calc
      _ ≤ ((2 ^ q * R : ℕ) : ℝ) ^ 3 * double i j ν R ^ 2 *
          ((2 * ((2 ^ q : ℕ) : ℝ) + 1) ^ 3 * R ^ 3) := by gcongr
      _ = _ := by simp only [E₂]; push_cast; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
