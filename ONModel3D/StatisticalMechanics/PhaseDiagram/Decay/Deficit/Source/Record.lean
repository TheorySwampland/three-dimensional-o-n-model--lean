module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Box sums at a record, twoplane/regular.md (1). The ordinary axial values grow
inwards at most like the power `2 * ρ < 3`, so the sum over a box of the radius
`R` is of the size `R ^ 3` times the axial value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open Growth
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

private theorem root_sum (R : ℕ) :
    ∑ u ∈ Finset.range R, (√((u + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * √R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    have h1 : 0 < √((R + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (R + 1))
    have h3 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)
    have h4 : (((R + 1 : ℕ) : ℝ)) = R + 1 := by push_cast; ring
    refine le_of_mul_le_mul_right ?_ h1
    rw [add_mul, inv_mul_cancel₀ h1.ne']
    nlinarith [sq_nonneg (√((R + 1 : ℕ) : ℝ) - √(R:ℝ))]

/-- A profile with less than the third power is summable from outside. -/
theorem shell_sum {a : ℕ → ℝ} {A : ℝ} {R : ℕ} (hA : 0 ≤ A)
    (h0 : a 0 ≤ A * R ^ 3)
    (h : ∀ u : ℕ, 1 ≤ u → u ≤ R → a u ≤ A * (((R:ℝ) / u) ^ 2 * √((R:ℝ) / u))) :
    ∑ u ∈ Finset.range (R + 1), (1 + (u:ℝ)) ^ 2 * a u ≤ 9 * A * R ^ 3 := by
  rw [Finset.sum_range_succ']
  have h1 : ∑ u ∈ Finset.range R, (1 + ((u + 1 : ℕ) : ℝ)) ^ 2 * a (u + 1) ≤
      ∑ u ∈ Finset.range R, 4 * A * R ^ 2 * √R * (√((u + 1 : ℕ) : ℝ))⁻¹ := by
    refine Finset.sum_le_sum fun u hu => ?_
    have h2 := h (u + 1) (by omega) (Finset.mem_range.mp hu)
    generalize hv : ((u + 1 : ℕ) : ℝ) = v at *
    have hv1 : 1 ≤ v := by rw [← hv]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) u]
    have hv0 : 0 < v := by linarith
    rw [Real.sqrt_div (Nat.cast_nonneg R)] at h2
    have h3 : (1 + v) ^ 2 ≤ 4 * v ^ 2 := by nlinarith
    have h4 : 0 ≤ A * (((R:ℝ) / v) ^ 2 * (√R / √v)) := by positivity
    calc _ ≤ (1 + v) ^ 2 * (A * (((R:ℝ) / v) ^ 2 * (√R / √v))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 4 * v ^ 2 * (A * (((R:ℝ) / v) ^ 2 * (√R / √v))) := mul_le_mul_of_nonneg_right h3 h4
      _ = _ := by field_simp
  rw [← Finset.mul_sum] at h1
  have h5 := mul_le_mul_of_nonneg_left (root_sum R) (by positivity : 0 ≤ 4 * A * R ^ 2 * √R)
  have h6 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) R)
  have h7 : 4 * A * R ^ 2 * √R * (2 * √R) = 8 * A * R ^ 3 := by
    linear_combination 8 * A * R ^ 2 * h6
  simp only [Nat.cast_zero, add_zero, one_pow, one_mul]
  linarith

theorem power_le (hρ' : 2 * ρ ≤ 5 / 2) {x : ℝ} (hx : 1 ≤ x) :
    x ^ (2 * ρ) ≤ x ^ 2 * √x := by
  refine (Real.rpow_le_rpow_of_exponent_le hx hρ').trans_eq ?_
  rw [show (5:ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_two,
    Real.sqrt_eq_rpow]

/-- The ordinary axial values grow inwards at most like the power `2 * ρ`. -/
theorem axial_record (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (C₀ : ℝ) :
    ∃ (C : ℝ) (R₀ : ℕ), 0 < C ∧ 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ r : ℕ, 1 ≤ r → r ≤ R → axial i j ν r ≤ C * ((R:ℝ) / r) ^ (2 * ρ) * axial i j ν R := by
  have p := profile h hij
  obtain ⟨q, Q, K, R₁, hq, hQ, hK, hqR, hs⟩ := axial_step h hij hρ hρ' C₀
  obtain ⟨c, hc, hd⟩ := descend p.pos p.anti (mul_nonneg two_pos.le hρ : 0 ≤ 2 * ρ)
  have h64 := p.pos 64
  have h00 := p.pos 0
  let D := Q ^ 2 * c
  have hD : 0 < D := by positivity
  let C := D + axial i j ν 0 / axial i j ν 64 * D + K
  have hCD : D ≤ C := by unfold C; have : 0 ≤ axial i j ν 0 / axial i j ν 64 * D := by positivity
                         linarith
  have hCE : axial i j ν 0 / axial i j ν 64 * D ≤ C := by unfold C; linarith
  have hCK : K ≤ C := by
    unfold C; have : 0 ≤ axial i j ν 0 / axial i j ν 64 * D := by positivity
    linarith
  refine ⟨C, max R₁ (64 * q), by linarith, by omega, fun R hR hrec r hr hrR => ?_⟩
  obtain ⟨hin, hout⟩ := hs R ((le_max_left _ _).trans hR) hrec
  have hf : 64 ≤ R / q := (Nat.le_div_iff_mul_le (by omega)).mpr ((le_max_right _ _).trans hR)
  have hR₀ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hg := p.pos R
  have good (r : ℕ) (hr : 64 ≤ r) (hrf : r ≤ R / q) :
      axial i j ν r ≤ D * ((R:ℝ) / r) ^ (2 * ρ) * axial i j ν R := by
    obtain ⟨t, ht, htr, hratio, hgain⟩ := hd r hr
    have hr₀ : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have ht₀ : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hgt := p.pos t
    have h1 := hin t (by omega) (htr.trans hrf)
    have h2 : axial i j ν (t / 4) ≤ c * axial i j ν t := (p.anti (by omega)).trans hratio
    have h3 : axial i j ν t ^ 2 ≤
        (Q * ((R:ℝ) / t) ^ ρ) ^ 2 * (axial i j ν (t / 4) * axial i j ν R) := by
      have := pow_le_pow_left₀ hgt.le h1 2
      rwa [mul_pow _ (√_), Real.sq_sqrt (mul_nonneg (p.pos _).le hg.le)] at this
    have h4 : (((R:ℝ) / t) ^ ρ) ^ 2 = ((R:ℝ) / t) ^ (2 * ρ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm ρ]
      norm_num
    have h5 : axial i j ν t ≤ D * ((R:ℝ) / t) ^ (2 * ρ) * axial i j ν R := by
      refine le_of_mul_le_mul_right ?_ hgt
      calc axial i j ν t * axial i j ν t = axial i j ν t ^ 2 := (sq _).symm
        _ ≤ _ := h3
        _ ≤ (Q * ((R:ℝ) / t) ^ ρ) ^ 2 * (c * axial i j ν t * axial i j ν R) := by gcongr
        _ = _ := by rw [mul_pow, h4]; unfold D; ring
    have h6 : ((R:ℝ) / t) ^ (2 * ρ) = ((R:ℝ) / r) ^ (2 * ρ) * ((r:ℝ) / t) ^ (2 * ρ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ hr₀.ne']
    rw [h6] at h5
    have h7 : 0 < ((r:ℝ) / t) ^ (2 * ρ) := by positivity
    refine le_of_mul_le_mul_left ?_ h7
    linarith [hgain.trans h5]
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  have hX : 0 < ((R:ℝ) / r) ^ (2 * ρ) := by positivity
  rcases le_total (R / q) r with h1 | h1
  · have h2 : 1 ≤ ((R:ℝ) / r) ^ (2 * ρ) :=
      Real.one_le_rpow ((one_le_div hr₀).mpr (by exact_mod_cast hrR)) (by linarith)
    calc _ ≤ K * axial i j ν R := hout r h1 hrR
      _ ≤ C * ((R:ℝ) / r) ^ (2 * ρ) * axial i j ν R := by
        refine mul_le_mul_of_nonneg_right ?_ hg.le
        nlinarith
  rcases le_total 64 r with h2 | h2
  · exact (good r h2 h1).trans (by gcongr)
  · have h3 := good 64 le_rfl hf
    have h4 : ((R:ℝ) / (64:ℕ)) ^ (2 * ρ) ≤ ((R:ℝ) / r) ^ (2 * ρ) :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hR₀.le hr₀ (by exact_mod_cast h2)) (by linarith)
    calc axial i j ν r ≤ axial i j ν 0 := p.anti (Nat.zero_le _)
      _ = axial i j ν 0 / axial i j ν 64 * axial i j ν 64 := by field_simp
      _ ≤ axial i j ν 0 / axial i j ν 64 * (D * ((R:ℝ) / (64:ℕ)) ^ (2 * ρ) * axial i j ν R) := by
        gcongr
      _ ≤ axial i j ν 0 / axial i j ν 64 * (D * ((R:ℝ) / r) ^ (2 * ρ) * axial i j ν R) := by gcongr
      _ = axial i j ν 0 / axial i j ν 64 * D * ((R:ℝ) / r) ^ (2 * ρ) * axial i j ν R := by ring
      _ ≤ _ := by gcongr

/-- The box sum of a charge whose axial profile is controlled by a record. -/
theorem box_record {k : ℕ} (h : BoundaryState β ν) (hij : i ≠ j) (hk : k = 1 ∨ k = 2)
    (hρ' : 2 * ρ ≤ 5 / 2) : ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) (C : ℝ), 1 ≤ R → 0 ≤ C →
      (∀ r : ℕ, 1 ≤ r → r ≤ R → charge i j k ν (axis r) ≤
        C * ((R:ℝ) / r) ^ (2 * ρ) * charge i j k ν (axis R)) →
      ∑ x ∈ box R, charge i j k ν x ≤ B * C * R ^ 3 * charge i j k ν (axis R) := by
  obtain ⟨A, hA, hs⟩ := Product.Axis.axis_sum
  have hk₀ : k ≠ 0 := by omega
  have h0 := charge_axis_pos h hij hk₀ 0
  have h1 := charge_axis_pos h hij hk₀ 1
  let m := max 1 (charge i j k ν (axis 0) / charge i j k ν (axis 1))
  have hm : 1 ≤ m := le_max_left _ _
  refine ⟨A * (9 * m), by positivity, fun R C hR hC hc => ?_⟩
  have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hg := charge_axis_pos h hij hk₀ R
  have hroot (x : ℝ) (hx : 1 ≤ x) : x ^ 2 * √x ≤ x ^ 3 := by
    have : √x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    nlinarith [sq_nonneg x]
  refine (hs h hij hk R).2.trans ?_
  have h2 := shell_sum (a := fun u => charge i j k ν (axis u))
    (A := m * C * charge i j k ν (axis R)) (R := R) (by positivity) ?_ fun u hu huR => ?_
  · refine (mul_le_mul_of_nonneg_left h2 hA.le).trans_eq (by ring)
  · have h3 := hc 1 le_rfl hR
    rw [Nat.cast_one, div_one] at h3
    have h4 : charge i j k ν (axis 0) ≤ m * charge i j k ν (axis 1) := by
      rw [← div_le_iff₀ h1]
      exact le_max_right _ _
    have h5 := (power_le hρ' hR₁).trans (hroot _ hR₁)
    calc _ ≤ m * charge i j k ν (axis 1) := h4
      _ ≤ m * (C * (R:ℝ) ^ (2 * ρ) * charge i j k ν (axis R)) := by gcongr
      _ ≤ m * (C * (R:ℝ) ^ 3 * charge i j k ν (axis R)) := by gcongr
      _ = _ := by ring
  · have hu₀ : (0:ℝ) < u := by exact_mod_cast hu
    have h5 := power_le hρ' ((one_le_div hu₀).mpr (by exact_mod_cast huR) : 1 ≤ (R:ℝ) / u)
    calc _ ≤ C * ((R:ℝ) / u) ^ (2 * ρ) * charge i j k ν (axis R) := hc u hu huR
      _ ≤ C * (((R:ℝ) / u) ^ 2 * √((R:ℝ) / u)) * charge i j k ν (axis R) := by gcongr
      _ ≤ m * (C * (((R:ℝ) / u) ^ 2 * √((R:ℝ) / u)) * charge i j k ν (axis R)) :=
        le_mul_of_one_le_left (by positivity) hm
      _ = _ := by ring

/-- The box sum of the ordinary two-point function at a record. -/
theorem bulk_record (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : 2 * ρ ≤ 5 / 2)
    (C₀ : ℝ) : ∃ (B : ℝ) (R₀ : ℕ), 0 < B ∧ 1 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      IsRecord (double i j ν) ρ C₀ R → ∑ x ∈ box R, charge i j 1 ν x ≤ B * R ^ 3 * axial i j ν R := by
  obtain ⟨C, R₀, hC, hR₀, hc⟩ := axial_record h hij hρ (by linarith) C₀
  obtain ⟨B, hB, hb⟩ := box_record (k := 1) h hij (.inl rfl) hρ'
  exact ⟨B * C, R₀, by positivity, hR₀, fun R hR hrec =>
    hb R C (hR₀.trans hR) hC.le (hc R hR hrec)⟩

/-- The box sum of the second charge at a record. -/
theorem double_record (h : BoundaryState β ν) (hij : i ≠ j) (hρ' : 2 * ρ ≤ 5 / 2)
    (C₀ : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∑ x ∈ box R, charge i j 2 ν x ≤ B * (R ^ 3 * double i j ν R ^ 2) := by
  obtain ⟨B, hB, hb⟩ := box_record (k := 2) h hij (.inr rfl) hρ'
  refine ⟨B * (C₀ ^ 2 + 1), by positivity, fun R hR hrec => ?_⟩
  have h1 := hb R (C₀ ^ 2) hR (sq_nonneg _) fun r hr hrR => ?_
  · refine h1.trans ?_
    rw [← double_sq h hij]
    have : 0 ≤ B * (R ^ 3 * double i j ν R ^ 2) := by positivity
    linarith
  · have h2 := pow_le_pow_left₀ (double_pos h hij r).le (hrec r hr hrR) 2
    have h4 : (((R:ℝ) / r) ^ ρ) ^ 2 = ((R:ℝ) / r) ^ (2 * ρ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm ρ]
      norm_num
    rw [← double_sq h hij, ← double_sq h hij]
    refine h2.trans_eq ?_
    rw [mul_pow, mul_pow, h4]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
