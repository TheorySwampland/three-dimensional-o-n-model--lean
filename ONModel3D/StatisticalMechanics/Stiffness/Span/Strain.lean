module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Pull
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Dose
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Decay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The bound of the logarithmic derivatives in the window of a site. Its product
with the weight is a stretched exponential of the distance in the mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude covariance height shade swirlAt)
open Local (star profile)
open Mark (Axes)
open Retain (stretch HasPowerTail)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n r : ℕ}
  {Λ : Finset Site} {i k z w : Site}

theorem dist_window (h : z ∈ move i (box r)) : dist i z ≤ r := by
  refine (dist_pi_le_iff (Nat.cast_nonneg r)).mpr fun j => ?_
  have h1 := mem_window.mp h j
  rw [dist_comm, Int.dist_eq]
  exact_mod_cast h1

theorem dist_star (h : w ∈ Local.star k) : dist k w ≤ 1 := by
  have h1 : w ∈ move k (box 1) := by
    rcases Finset.mem_insert.mp h with rfl | h2
    · exact self_mem_window
    · exact adjacent_mem h2 (self_mem_window (r := 0)) le_rfl
  exact_mod_cast dist_window h1

/-- The bound of the logarithmic derivatives in the window of a site. -/
def strain (β : ℝ) (E : Axes N) (n : ℕ) (i k : Site) (η : SpinConfiguration N) : ℝ :=
  (if k ∈ move i (box (reach n)) then 1 else 0) + rigidity β * dose β E n (star k) i η

theorem rigidity_pos (hβ : 0 < β) : 0 < rigidity β :=
  (by positivity : 0 < 6 * β).trans_le (le_rigidity hβ)

theorem strain_nonneg (hβ : 0 < β) (E : Axes N) (n : ℕ) (i k : Site) (η : SpinConfiguration N) :
    0 ≤ strain β E n i k η :=
  add_nonneg (ite_nonneg zero_le_one le_rfl)
    (mul_nonneg (rigidity_pos hβ).le (dose_mem hβ.le E n (star k) i η).1)

/-- The mean of a power of the weight times the bound of the derivatives. -/
theorem exists_strain (hβ : 0 < β) (hn : 1 ≤ n) (hm : HasMoments β E ν n)
    (h : HasDecay β E ν E.p) (h' : HasDecay β E ν E.q) (ht : HasPowerTail β E ν E.p)
    (ht' : HasPowerTail β E ν E.q) : ∃ C c : ℝ, 0 < c ∧ ∀ i k : Site,
      ∫⁻ η, ENNReal.ofReal ((2 * strain β E n i k η * cost β E n i η) ^ (5/4 : ℝ))
        ∂(shade E ν).toMeasure ≤ ENNReal.ofReal (C * stretch c (dist i k)) := by
  obtain ⟨C, c, hC, hc, h0⟩ := exists_dose hβ.le hn hm h h' ht ht' (p := 5/4) (by norm_num)
    (by norm_num)
  obtain ⟨M, hM⟩ := hm (5/4) (by norm_num) (by norm_num)
  have hr := rigidity_pos hβ
  have hc1 (i η) : 0 ≤ cost β E n i η := zero_le_one.trans (one_le_cost hβ.le E n i η)
  have hcp (i η) : 0 ≤ cost β E n i η ^ (5/4 : ℝ) := Real.rpow_nonneg (hc1 i η) _
  have hM0 : 0 ≤ M := (integral_nonneg (hcp 0)).trans (hM 0).2
  let ρ := reach n
  let L := Real.exp (c * ((ρ:ℝ) + 1) ^ (1/4 : ℝ))
  let K₁ := (2 * (1 + rigidity β * (2 * (box ρ).card))) ^ (5/4 : ℝ)
  let K₂ := (2 * rigidity β) ^ (5/4 : ℝ)
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hK₁ : 0 ≤ K₁ := Real.rpow_nonneg (by positivity) _
  have hK₂ : 0 ≤ K₂ := Real.rpow_nonneg (by positivity) _
  have hs (i k : Site) : 0 < stretch c (dist i k) := Retain.stretch_pos _ _
  refine ⟨K₁ * M * L + K₂ * C * L, c, hc, fun i k => ?_⟩
  have hd (η) := dose_mem hβ.le E n (star k) i η
  by_cases hk : k ∈ move i (box ρ)
  · have h1 (η) : (2 * strain β E n i k η * cost β E n i η) ^ (5/4 : ℝ) ≤
        K₁ * cost β E n i η ^ (5/4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (hc1 i η)]
      refine Real.rpow_le_rpow (mul_nonneg (mul_nonneg zero_le_two (strain_nonneg hβ E n i k η))
        (hc1 i η)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          (hc1 i η)) (by norm_num)
      rw [strain]
      exact add_le_add (ite_le_one le_rfl zero_le_one) (mul_le_mul_of_nonneg_left (hd η).2 hr.le)
    have h2 : 1 ≤ L * stretch c (dist i k) := by
      have h3 := Local.profile_shift hc.le (d := dist i k) (d' := 0) (r := (ρ:ℝ) + 1) dist_nonneg
        le_rfl (by positivity) (by linarith only [dist_window hk])
      have h4 : profile c 0 = 1 := Retain.stretch_zero c
      rw [h4] at h3
      exact h3
    calc
      _ ≤ ∫⁻ η, ENNReal.ofReal K₁ * ENNReal.ofReal (cost β E n i η ^ (5/4 : ℝ))
          ∂(shade E ν).toMeasure := by
        refine lintegral_mono fun η => ?_
        rw [← ENNReal.ofReal_mul hK₁]
        exact ENNReal.ofReal_le_ofReal (h1 η)
      _ ≤ ENNReal.ofReal (K₁ * M) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK₁,
          ← ofReal_integral_eq_lintegral_ofReal (hM i).1 (ae_of_all _ (hcp i))]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hM i).2) zero_le
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK₁ hM0)
        have h4 := mul_nonneg (mul_nonneg (mul_nonneg hK₂ hC) hL) (hs i k).le
        linarith only [h3, h4])
  · let l := max (dist i k - ((ρ:ℝ) + 1)) 0
    have h1 (η) : (2 * strain β E n i k η * cost β E n i η) ^ (5/4 : ℝ) =
        K₂ * (cost β E n i η * dose β E n (star k) i η) ^ (5/4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (mul_nonneg (hc1 i η) (hd η).1), strain, ite_eq_right hk]
      exact congrArg (· ^ (5/4 : ℝ)) (by ring)
    have h2 := h0 i l (star k) (le_max_right _ _) fun z hz w hw => by
      refine max_le ?_ dist_nonneg
      have h3 := dist_triangle4 i z w k
      have h4 := dist_window hz
      have h5 := dist_star hw
      rw [dist_comm k w] at h5
      linarith only [h3, h4, h5]
    have h3 : stretch c l ≤ L * stretch c (dist i k) :=
      Local.profile_shift hc.le dist_nonneg (le_max_right _ _) (by positivity) (by
        linarith only [le_max_left (dist i k - ((ρ:ℝ) + 1)) 0])
    simp only [h1, ENNReal.ofReal_mul hK₂]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left h2 zero_le).trans ?_
    rw [← ENNReal.ofReal_mul hK₂]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hK₂ hC)
    have h5 := mul_nonneg (mul_nonneg (mul_nonneg hK₁ hM0) hL) (hs i k).le
    linarith only [h4, h5]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
