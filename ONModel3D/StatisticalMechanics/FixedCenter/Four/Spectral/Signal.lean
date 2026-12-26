module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Channel
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Rows
import Mathlib.Tactic

/-! A new binary probe at inverse block size certifies the high-frequency
part of the posterior second moment matrix for each fixed old record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (Regular defect local_difference)
variable {k R : ℕ} {ν : Measure (DyadicTorus k → Spin N)} [IsProbabilityMeasure ν]
    {F : Spin N → ℝ} {A : Set (Spin N → ℝ)} {C r : ℝ}
local notation "Λ" => DyadicTorus k
local notation "Ω" => (DyadicTorus k → Spin N)

def amp (R : ℕ) : ℝ := (8*(R:ℝ))⁻¹

omit [IsProbabilityMeasure ν] in
theorem amp_bound (hR : 0 < R) (hν : Regular ν A C r) (hF : F ∈ A) (t : Spin N) :
    |amp R * F t| ≤ 1/2 := by
  have hr : (1:ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have h : amp R ≤ 8⁻¹ :=
    inv_anti₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) hr)
  have hp : 0 ≤ amp R := by unfold amp; positivity
  rw [abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul h (hν.bound F hF t) (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The reference for the probe signs is their unconditional joint law. -/
def freshGroup (ν : Measure Ω) [IsProbabilityMeasure ν] (hc : Continuous F)
    (hl : ∀ t, |amp R * F t| ≤ 1/2) : Channel Ω (Λ → Bool) :=
  let E := Expectation.prior ν
  (group E (continuous_signal hc) (fun _ _ => hl _)).rebase E

theorem prob_score (ν : Measure Ω) [IsProbabilityMeasure ν] (hc : Continuous F)
    (hl : ∀ t, |amp R * F t| ≤ 1/2) (y : Λ) (ω : Ω) :
    (∑ j, (freshGroup ν hc hl).prob j ω * score R y j) =
      amp R * local_difference F R y ω := by
  let E := Expectation.prior ν
  let G := group E (continuous_signal hc) (fun _ _ => hl _)
  have hp (x : Λ) : ∑ j, G.prob j ω * direction (j x) = amp R * F (ω x) :=
    prob_direction E (continuous_signal hc) (fun _ _ => hl _) ω x
  change (∑ j, G.prob j ω * score R y j) = _
  simp only [score, Finset.mul_sum]
  rw [Finset.sum_comm, local_difference, ← Record.sum_defect (R := R) (fun x => F (ω x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_left_comm (G.prob _ _) (defect _ _ _), ← Finset.mul_sum, hp]
  ring

theorem lattice_bound (hν : Regular ν A C r) (hC : 0 < C) (hF : F ∈ A)
    (hR : 0 < R) (E : Expectation Ω) :
    let B := freshGroup ν (hν.continuous F hF) (amp_bound hR hν hF)
    Bound (high R (gram E (signal F)))
      (256 * (C+4) * (R:ℝ)^2) (512 * (C+4) * (R:ℝ)^2 * B.entropy E) := by
  intro B I _ Q hQ
  have hc := hν.continuous F hF
  have hl := amp_bound hR hν hF
  have hz := projection_test B E (by positivity : 0 < C + 4) (score R)
    (local_difference F R) (Record.continuous_difference hc R)
    (amp R) (prob_score ν hc hl) (score_exp hν hC hF hR rfl hl) hQ
  have hq (ω : Ω) (i : I) : ∑ x, rows R Q i x * signal F x ω =
      ∑ x, Q i x * local_difference F R x ω :=
    rows_mul R Q (fun x => F (ω x)) i
  rw [high_square R E (continuous_signal hc)]
  simp only [hq]
  have ht := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (8*(R:ℝ))^2)
  rw [← mul_assoc, amp, inv_pow, mul_inv_cancel₀ (by positivity), one_mul] at ht
  exact ht.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
