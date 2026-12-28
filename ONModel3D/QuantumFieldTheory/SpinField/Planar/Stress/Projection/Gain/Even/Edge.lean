module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion

/-!
# Reflection comparison through a layer of bonds

Two independent copies of a finite set carry a ferromagnetic interaction
on corresponding sites of an interface. Multiplication by a bond
preserves nonnegativity of every real character coefficient supported
there. Taylor expansion then compares the full reflection pairings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {S T : Finset I} {x y : E → I} {J : E → ℝ}
    {F G W : (I → Circle) → ℝ} {β M : ℝ}

abbrev Pair (I : Type) := (I → Circle) × (I → Circle)

def phase (q : XY.Charge I) (z : Pair I) := XY.re (q z.1 / q z.2)

def seam (T : Finset I) (β : ℝ) (z : Pair I) :=
  β * ∑ i ∈ T, XY.re (z.1 i / z.2 i)

def coupled (T : Finset I) (β : ℝ) (F G : (I → Circle) → ℝ) :=
  ∫ z : Pair I, F z.1 * G z.2 * Real.exp (seam T β z)
    ∂(XY.product I).prod (XY.product I)

omit [Fintype I] [DecidableEq I] in
theorem continuous_phase (q : XY.Charge I) : Continuous (phase q) :=
  XY.continuous_re.comp (((map_continuous q).comp continuous_fst).div'
    ((map_continuous q).comp continuous_snd))

omit [Fintype I] [DecidableEq I] in
theorem continuous_seam (T : Finset I) (β : ℝ) : Continuous (seam T β) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    XY.continuous_re.comp (((continuous_apply i).comp continuous_fst).div'
      ((continuous_apply i).comp continuous_snd)))

omit [Fintype I] [DecidableEq I] in
theorem phase_mul (p q : XY.Charge I) (z : Pair I) :
    phase p z * phase q z = (1/2 : ℝ) * (phase (p*q) z + phase (p/q) z) := by
  change XY.re (p z.1 / p z.2) * XY.re (q z.1 / q z.2) =
    (1/2 : ℝ) * (XY.re ((p z.1 * q z.1) / (p z.2 * q z.2)) +
      XY.re ((p z.1 / q z.1) / (p z.2 / q z.2)))
  rw [← div_mul_div_comm, div_div_div_comm (p z.1) (q z.1)]
  generalize (p z.1 / p z.2) = a
  generalize (q z.1 / q z.2) = b
  rw [XY.real_div, XY.real_mul]
  ring

omit [DecidableEq I] in
theorem phase_positive (hβ : 0 ≤ β)
    {H : Pair I → ℝ} (hH : Continuous H)
    (hu : ∀ p : XY.Charge I, DependsOn p (T : Set I) →
      0 ≤ ∫ z, H z * phase p z ∂(XY.product I).prod (XY.product I)) :
    0 ≤ ∫ z, H z * Real.exp (seam T β z) ∂(XY.product I).prod (XY.product I) := by
  let μ := (XY.product I).prod (XY.product I)
  have hh (k : ℕ) (p : XY.Charge I) (hp : DependsOn p (T : Set I)) :
      0 ≤ ∫ z, H z * phase p z * seam T β z ^ k ∂μ := by
    induction k generalizing p with
    | zero => simpa only [pow_zero, mul_one] using hu p hp
    | succ k ih =>
      let A (q : XY.Charge I) (z : Pair I) := H z * phase q z * seam T β z ^ k
      have hi (q) : Integrable (A q) μ :=
        ((hH.mul (continuous_phase q)).mul ((continuous_seam T β).pow k)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      let U (i : I) := fun z => β * (1/2 : ℝ) *
        (A (p * XY.evaluation i) z + A (p / XY.evaluation i) z)
      have hi' (i) : Integrable (U i) μ := ((hi _).add (hi _)).const_mul _
      have he (z) : H z * phase p z * seam T β z ^ (k+1) = ∑ i ∈ T, U i z := by
        rw [pow_succ, ← mul_assoc]
        conv_lhs => rhs; rw [seam]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ * phase (XY.evaluation i) z = _
        unfold U A
        linear_combination β * H z * seam T β z ^ k * phase_mul p (XY.evaluation i) z
      simp only [he]
      rw [integral_finsetSum _ (fun i _ => hi' i)]
      refine Finset.sum_nonneg fun i hiT => ?_
      unfold U
      rw [integral_const_mul, integral_add (hi _) (hi _)]
      refine mul_nonneg (by positivity) (add_nonneg (ih _ ?_) (ih _ ?_))
      · exact fun _ _ h => congrArg₂ (· * ·) (hp h) (h i hiT)
      · exact fun _ _ h => congrArg₂ (· / ·) (hp h) (h i hiT)
  refine Critical.integral_mul_exp_nonneg hH (continuous_seam T β) fun k => ?_
  have h1 : DependsOn (1 : XY.Charge I) (T : Set I) := fun _ _ _ => rfl
  have hp (z : Pair I) : phase (1 : XY.Charge I) z = 1 := by
    change XY.re (1/1) = 1
    simp [XY.re]
  simpa only [hp, mul_one] using hh k 1 h1

omit [DecidableEq I] in
theorem phase_integral (hF : Continuous F) (p : XY.Charge I) :
    (∫ z : Pair I, F z.1 * F z.2 * phase p z ∂(XY.product I).prod (XY.product I)) =
      (∫ z, F z * XY.re (p z) ∂XY.product I)^2 +
      (∫ z, F z * XY.im (p z) ∂XY.product I)^2 := by
  let R (z) := F z * XY.re (p z)
  let Q (z) := F z * XY.im (p z)
  have hr : Integrable R (XY.product I) :=
    (hF.mul (XY.continuous_re.comp (map_continuous p))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hq : Integrable Q (XY.product I) :=
    (hF.mul (XY.continuous_im.comp (map_continuous p))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (z : Pair I) :
      F z.1 * F z.2 * phase p z = R z.1 * R z.2 + Q z.1 * Q z.2 := by
    rw [phase, XY.real_div]
    unfold R Q
    ring
  simp only [he]
  rw [integral_add (hr.mul_prod hr) (hq.mul_prod hq), integral_prod_mul, integral_prod_mul,
    sq, sq]

omit [DecidableEq I] in
theorem coupled_le (hβ : 0 ≤ β) (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ p : XY.Charge I, DependsOn p (T : Set I) →
      |∫ z, F z * XY.re (p z) ∂XY.product I| ≤ ∫ z, G z * XY.re (p z) ∂XY.product I)
    (hi : ∀ p : XY.Charge I, (∫ z, F z * XY.im (p z) ∂XY.product I) = 0) :
    coupled T β F F ≤ coupled T β G G := by
  let μ := (XY.product I).prod (XY.product I)
  have hJ {U : (I → Circle) → ℝ} (hU : Continuous U) {P : Pair I → ℝ} (hP : Continuous P) :
      Integrable (fun z => U z.1 * U z.2 * P z) μ :=
    (((hU.comp continuous_fst).mul (hU.comp continuous_snd)).mul
      hP).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc := (continuous_seam T β).rexp
  rw [coupled, coupled, ← sub_nonneg, ← integral_sub (hJ hG hc) (hJ hF hc)]
  simp only [← sub_mul]
  refine phase_positive hβ (((hG.comp continuous_fst).mul (hG.comp continuous_snd)).sub
    ((hF.comp continuous_fst).mul (hF.comp continuous_snd))) ?_
  intro p hp
  simp only [sub_mul]
  rw [integral_sub (hJ hG (continuous_phase p)) (hJ hF (continuous_phase p)),
    phase_integral hG, phase_integral hF, hi, zero_pow (by decide : 2 ≠ 0), add_zero]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hd p hp) 2
  rw [sq_abs] at hh
  exact sub_nonneg.mpr (hh.trans (le_add_of_nonneg_right (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
