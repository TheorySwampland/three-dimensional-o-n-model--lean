module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Extra

/-! The integral bound from the one-coordinate tilts is independent of
the number of retained coordinates and of the original site set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T : Type} [DecidableEq T] {S R : Finset T}

def tiltMax (a : ℝ) := Real.exp (|a| + a^2/2)

theorem tiltMax_pos (a : ℝ) : 0 < tiltMax a := Real.exp_pos _

theorem tiltMax_bound (a : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp (a*y + a^2/2) ≤ tiltMax a := by
  have h := (le_abs_self (a*y)).trans_eq (abs_mul a y)
  apply Real.exp_le_exp.mpr
  exact add_le_add_left (h.trans (mul_le_of_le_one_right (abs_nonneg a) hy)) _

theorem integral_twoSigns (h : S ⊆ R) {Y : T → ℝ} {i : R} (hi : (i : T) ∉ S)
    (hy : |Y i| ≤ 1) {f : (S → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x => phi S Y x * f x)) (a : ℝ) :
    Integrable (fun x => phi R Y x * f (project h x) * twoSigns a (x i)) ∧
      (∫ x, phi R Y x * f (project h x) * twoSigns a (x i)) ≤
        2 * tiltMax a * ∫ x, phi S Y x * f x := by
  obtain ⟨hp, ep⟩ := tilted h Y hi hint a
  obtain ⟨hn, en⟩ := tilted h Y hi hint (-a)
  simp only [twoSigns, mul_add]
  refine ⟨hp.add hn, ?_⟩
  rw [integral_add hp hn, ep, en, ← add_mul, two_mul]
  apply mul_le_mul_of_nonneg_right
  · have he : tiltMax (-a) = tiltMax a := by simp [tiltMax]
    exact add_le_add (tiltMax_bound _ hy) ((tiltMax_bound _ hy).trans_eq he)
  · exact integral_nonneg fun _ => mul_nonneg (phi_nonneg _ _ _) (hf _)

theorem integral_majorant (h : S ⊆ R) (hc : (R \ S).card ≤ 2)
    {Y : T → ℝ} (hy : ∀ i, |Y i| ≤ 1) {f : (S → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x => phi S Y x * f x)) (a : ℝ) :
    Integrable (fun x => phi R Y x * f (project h x) *
      (1 + ∑ i ∈ added S R, twoSigns a (x i))) ∧
      (∫ x, phi R Y x * f (project h x) * (1 + ∑ i ∈ added S R, twoSigns a (x i))) ≤
        (1 + 4 * tiltMax a) * ∫ x, phi S Y x * f x := by
  obtain ⟨hi, he⟩ := projected h Y hint
  have hpair (i : R) (hi : i ∈ added S R) :=
    integral_twoSigns h (mem_added.mp hi) (hy i) hf hint a
  have hsum := integrable_finsetSum _ (fun i hi => (hpair i hi).1)
  simp only [mul_add, mul_one, Finset.mul_sum]
  refine ⟨hi.add hsum, ?_⟩
  rw [integral_add hi hsum, he, integral_finsetSum _ (fun i hi => (hpair i hi).1),
    add_mul, one_mul]
  apply add_le_add_right
  refine (sum_le_card_nsmul _ _ _ (fun i hi => (hpair i hi).2)).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  have hc' : ((added S R).card : ℝ) ≤ 2 := by exact_mod_cast (card_added_le S R).trans hc
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hc']) (tiltMax_pos _).le)
    (integral_nonneg fun _ => mul_nonneg (phi_nonneg _ _ _) (hf _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
