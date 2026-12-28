module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Growing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Envelope
import Mathlib.Data.PNat.Interval

/-!
# A common prediction bound for all integer widths

Large widths use uniform subtraction and the Potter bound. Fixed probes at
the finitely many remaining widths are treated with their own power savings.
No comparison constant depends on the width after this step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibration

private theorem pnat_one_le (R : ℕ+) : 1 ≤ R := (PNat.coe_le_coe _ _).mp R.pos

/-- A fixed finite initial segment of widths only changes the common
multiplicative constant and the lower threshold for the observation radius. -/
theorem extend_width_bound {f : ℕ+ → ℕ → ℝ}
    (hfixed : ∀ R, ∃ G : ℝ, 0 < G ∧ ∀ᶠ n in atTop, f R n ≤ G)
    (hwide : ∃ K : ℕ, 0 < K ∧ ∃ F : ℝ, 0 < F ∧ ∀ᶠ R : ℕ+ in atTop,
      ∀ n, K * R.val ≤ n → f R n ≤ F) :
    ∃ J : ℕ, 0 < J ∧ ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ+, ∀ n, J * R.val ≤ n → f R n ≤ A := by
  obtain ⟨K, hK, F, hF, hwide'⟩ := hwide
  obtain ⟨N, hN⟩ := eventually_atTop.1 hwide'
  choose G hG using hfixed
  choose P hP using fun R => eventually_atTop.1 (hG R).2
  have hs := Set.finite_Icc (1 : ℕ+) N
  obtain ⟨A, hA⟩ := (hs.image G).bddAbove
  obtain ⟨J, hJ⟩ := (hs.image P).bddAbove
  refine ⟨max K J, hK.trans_le (le_max_left _ _),
    max F A, hF.trans_le (le_max_left _ _), fun R n hn => ?_⟩
  rcases le_total N R with hr | hr
  · exact (hN R hr n ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hn)).trans
      (le_max_left _ _)
  · have hm : R ∈ Set.Icc (1 : ℕ+) N := ⟨pnat_one_le R, hr⟩
    have hj : P R ≤ J := hJ (Set.mem_image_of_mem P hm)
    have ha : G R ≤ A := hA (Set.mem_image_of_mem G hm)
    have hkn := (Nat.le_mul_of_pos_right (max K J) R.pos).trans hn
    exact (hP R n (hj.trans ((le_max_right _ _).trans hkn))).trans
      (ha.trans (le_max_right _ _))

theorem pnat_abs_bound {g : ℕ+ → ℝ} (hg : Tendsto g atTop (𝓝 1)) :
    ∃ F : ℝ, 0 < F ∧ ∀ R, |g R| ≤ F := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hg.abs.eventually_le_const (by norm_num : |(1 : ℝ)| < 2))
  obtain ⟨A, hA⟩ := ((Set.finite_Icc (1 : ℕ+) N).image (fun i => |g i|)).bddAbove
  refine ⟨max 2 A, lt_max_of_lt_left zero_lt_two, fun R => ?_⟩
  rcases le_total N R with hr | hr
  · exact (hN R hr).trans (le_max_left _ _)
  · exact (hA (Set.mem_image_of_mem _ (show R ∈ Set.Icc (1 : ℕ+) N from
      ⟨pnat_one_le R, hr⟩))).trans (le_max_right _ _)

end Calibration

open Scaling Construction

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C M ρ : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part}
    {a : ℕ → Spacing} {p : ℕ → ℕ} {X : Observable}

local notation "U" => fun R => template Δ B z R (polarization c)
local notation "V" => template Δ B z (D.base c) (polarization c)
local notation "w" => D.factor c
local notation "L" => D.coefficient c

private theorem prediction_le_residual {Y : Observable} (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (b : ℝ) (n : ℕ) :
    prediction X n ≤ prediction (X - b • Y) n + |b| * prediction Y n := by
  have hh := prediction_add_le (hX.sub (hY.smul b)) (hY.smul b) n
  rwa [sub_add_cancel, prediction_smul] at hh

theorem probe_bound (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hX : Admissible c X) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 * prediction X n / w n ≤ A := by
  obtain ⟨F, hF, href⟩ := h.reference_bound hε hf
  have hu := (h.probe_error hX).eventually_le_const zero_lt_one
  obtain ⟨_, _, hcal⟩ := h
  refine ⟨1 + |L X| * F, by positivity, ?_⟩
  filter_upwards [hu, href] with n hn hr
  have hv := prediction_le_residual (.of_admissible hX) (template_bounded Δ B z (D.base c) (polarization c)) (L X) n
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ (n : ℝ) ^ 3)) ((hcal c).1 n).le).trans ?_
  rw [mul_add, add_div, mul_left_comm _ |L X|, mul_div_assoc |L X|]
  exact add_le_add hn (mul_le_mul_of_nonneg_left hr (abs_nonneg _))

/-- The scale at which the prediction is read need only exceed a fixed
multiple of the original template radius. -/
theorem uniform_template (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M) :
    ∃ J : ℕ, 0 < J ∧ ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ+, ∀ n, J * R.val ≤ n →
      (n : ℝ) ^ 3 * prediction (w R.val • U R) n / w n ≤ A := by
  refine Calibration.extend_width_bound
    (f := fun R n => (n : ℝ) ^ 3 * prediction (w R.val • U R) n / w n)
    (fun R => h.probe_bound hε hf ((admissible_template Δ B z R c).smul (w R.val))) ?_
  obtain ⟨J, hJ, A, hA, hdec⟩ := h.template_decay hε hf hs
  obtain ⟨F, hF, href⟩ := h.reference_bound hε hf
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨hw, _, hslow, _, _, hunit, _⟩ := hcal c
  obtain ⟨G, hG, hg⟩ := Calibration.pnat_abs_bound hunit
  let η := ε / 2
  have hη := half_pos hε
  have hpot := tendsto_PNat_val_atTop_atTop.eventually (hslow.weighted_upper hw hη)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 href
  refine ⟨J, hJ, A * 2 ^ η + G * F, by positivity, ?_⟩
  filter_upwards [hdec, hpot, tendsto_PNat_val_atTop_atTop.eventually
    (eventually_ge_atTop n₀)] with R hR hp hr n hn
  have hle : R.val ≤ n := (Nat.le_mul_of_pos_left R.val hJ).trans hn
  have hn' := hn₀ n (hr.trans hle)
  have hz := prediction_le_residual (template_bounded Δ B z R (polarization c))
    (template_bounded Δ B z (D.base c) (polarization c)) (L (U R)) n
  have hwR := hw R.val
  have hwn := hw n
  rw [prediction_smul, abs_of_pos hwR, div_le_iff₀ hwn]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz hwR.le) (by positivity : 0 ≤ (n : ℝ) ^ 3)).trans ?_
  rw [mul_add, mul_add, add_mul]
  apply add_le_add
  · rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (hR n hn) hwR.le).trans ?_
    have hv := mul_le_mul_of_nonneg_left (hp n hle) hA.le
    unfold η
    rw [mul_assoc, mul_left_comm (w R.val), mul_comm (w R.val) _]
    exact hv
  · have h₁ : |L (U R)| * w R.val ≤ G := by
      simpa only [abs_mul, abs_of_pos hwR] using hg R
    have hv := mul_le_mul h₁ ((div_le_iff₀ hwn).mp hn')
      (mul_nonneg (by positivity) (prediction_nonneg _ _)) hG.le
    exact (le_of_eq (by ring)).trans (hv.trans (le_of_eq (by ring)))

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
