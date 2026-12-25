module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Difference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sided

/-! A first difference after averaging gains the square root of the scale ratio
in the moment estimate and the full ratio in the Lipschitz estimate.
This form of slow/fine.md (6) uses a single smoothing weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {K s d : ℕ} {v : Site} {θ : Site →₀ ℝ} {β C b Λ : ℝ}

/-- Eight translates of a cube cover the cube of twice its radius. -/
theorem double_spread (h : Spread i j ν C s b) : Spread i j ν C (2*s) b := by
  let t (a : Fin 3 → Bool) : Site := fun c => if a c then s else -(s:ℤ)
  let S (a : Fin 3 → Bool) := (Table.Smooth.box s).image (t a + ·)
  have cover (z : Site) (hz : z ∈ Table.Smooth.box (2*s)) : ∃ a, z ∈ S a := by
    let a : Fin 3 → Bool := fun c => decide (0 ≤ z c)
    refine ⟨a, mem_image.mpr ⟨z - t a, mem_box.mpr fun c => ?_, add_sub_cancel _ _⟩⟩
    have hc := abs_le.mp (mem_box.mp hz c)
    simp only [Pi.sub_apply, t, a, decide_eq_true_eq, abs_le]
    split <;> omega
  refine ⟨h.nonneg, fun x y => (Source.cover_sum cover
    (f := fun z => link ν.toMeasure (amp i j x) (amp i j (y + z))) (fun _ => h.nonneg _ _)).trans ?_⟩
  calc _ ≤ ∑ _a : Fin 3 → Bool, C * s ^ 3 * b ^ 2 := by
          refine sum_le_sum fun a _ => ?_
          have hi : Set.InjOn (t a + ·) (↑(Table.Smooth.box s) : Set Site) :=
            fun _ _ _ _ he => add_left_cancel he
          unfold S
          rw [sum_image hi]
          simpa only [add_assoc] using h.sum x (y + t a)
    _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          push_cast
          ring

/-- The fraction of the ordinary capacity needed by the new reading. -/
def fee (K s d : ℕ) : ℝ := 96 * (K:ℝ)^5 * √((d:ℝ)/s)

theorem fee_pos (hK : 1 ≤ K) (hs : 1 ≤ s) (hd : 1 ≤ d) : 0 < fee K s d := by
  unfold fee
  positivity

theorem diff_mass_fee (h : Table.Smooth.IsSmoothing K s θ)
    (hv : ∀ c, Even (v c) ∧ |v c| ≤ (d:ℤ)) (hd : d ≤ s) :
    ∑ z ∈ (diff v θ).support, |diff v θ z| ≤ fee K s d := by
  refine (diff_mass h hv).trans ?_
  rw [fee, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
  rw [sq]
  exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity))

theorem variance_fee (hK : 1 ≤ K) (hs : 1 ≤ s) (hC : 0 ≤ C) :
    96 * (K:ℝ)^5 * d / s * 1 *
      (1 * (128 * (K:ℝ)^9 / s^3 * (C * ((2*s:ℕ):ℝ)^3 * b^2))) ≤
        (√(512 * (K:ℝ)^12 * C) * fee K s d * b)^2 := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  rw [fee, mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  calc _ = 98304 * (K:ℝ)^14 * (C * (d/s) * b^2) := by field_simp; ring
    _ ≤ 4718592 * (K:ℝ)^22 * (C * (d/s) * b^2) := by gcongr <;> norm_num
    _ = _ := by ring

/-- The moment estimate for a smoothed difference at the layer where its two
offsets are identified. The factor multiplying the fee is the ordinary moment scale. -/
theorem diff_moment (h : Setting β ν i j) (hsym : IsSpinSymmetric ν)
    (hm : ∀ z, MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure)
    (hθ : Table.Smooth.IsSmoothing K s θ) (hK : 1 ≤ K) (hs : 1 ≤ s) (hd : d ≤ s)
    (hv : ∀ c, Even (v c) ∧ |v c| ≤ (d:ℤ)) (hc : Spread i j ν C s b) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hΛ : 0 ≤ Λ) (hΛ' : 640 ^ 2 * (512 * (K:ℝ)^12 * C) ≤ Λ^2) (x : Site) :
    Mom ν.toMeasure (fee K s d * Λ * b) (avg Model.move (diff v θ) (amp i j x)) := by
  have hh : ∀ c, |v c| ≤ (s:ℤ) := fun c => (hv c).2.trans (by exact_mod_cast hd)
  have ha : Lip i j 1 (amp i j x) := amp_lip _
  have h0 : ∫ σ, avg Model.move (diff v θ) (amp i j x) σ ∂ν.toMeasure = 0 := by
    rw [mean_avg (lip_tame ha) hm, amp_mean hsym, mul_zero]
  obtain ⟨w, hw, hw'⟩ := ha
  set z := √(512 * (K:ℝ)^12 * C) * fee K s d * b with hz
  have hfee : 0 ≤ fee K s d := by unfold fee; positivity
  have hv₁ := spreadOut_variance (double_spread hc) (diff_support hθ hh) (diff_mass hθ hv)
    (diff_sup hθ v) hw.nonneg hw' hC
  have hv₂ : Source.ampForm ν (spreadOut (diff v θ) w).support (spreadOut (diff v θ) w) i j ≤ z ^ 2 := by
    refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) (hv₁.trans (variance_fee hK hs hC))
    rw [mul_sum]
    exact sum_congr rfl fun u _ => mul_assoc _ _ _
  have hΛ₀ : 640 * √(512 * (K:ℝ)^12 * C) ≤ Λ := by
    refine le_of_sq_le_sq ?_ hΛ
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  intro p hp
  refine (reading_moment h (envelope_avg hw) h0 (by positivity) hv₂ (by omega)).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ p
  calc 640 * p * z = p * (fee K s d * (640 * √(512 * (K:ℝ)^12 * C)) * b) := by rw [hz]; ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
