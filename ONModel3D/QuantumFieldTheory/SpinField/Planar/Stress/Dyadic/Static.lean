module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed probes of the same cubic type

For a nonzero absolute amplitude one can use the probe itself in
the constant-normalized response estimate. A zero amplitude instead
gives a strict power improvement for the prediction of the probe.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory Real
open scoped Topology

variable {p : Part} {Y : ℕ → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Δ B ε C : ℝ} {z : Spacing → Spacing} {D : Calibration}

/-- All probes with zero leading coefficient gain the same positive power. -/
theorem zero_coefficient_bound (hcal : Calibrated ν Δ B z D) :
    ∃ η : ℝ, 0 < η ∧ ∀ p X, Admissible p X → D.coefficient p X = 0 →
      ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop, prediction X n ≤ E * (n : ℝ) ^ (-(3 + η)) := by
  obtain ⟨η, hη, H⟩ := hcal
  refine ⟨η, hη, ?_⟩
  intro p X hX hz
  obtain ⟨_, _, _, _, _, _, _, h⟩ := H p
  obtain ⟨E, hE, he⟩ := (h X hX 0).mp hz.symm
  refine ⟨E, hE, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn'
  rw [zero_smul, sub_zero] at hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  refine ((le_add_of_nonneg_right (abs_nonneg _)).trans hn).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_natCast _ 3, ← Real.rpow_add hp]
  norm_num

private theorem floor_power {X : Observable} {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ 3 * prediction X k ≤ K * (k : ℝ) ^ (-η)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 3 * prediction X ⌊ρ * n⌋₊ ≤ K * (n : ℝ) ^ (-η) := by
  obtain ⟨C, hC, hc⟩ := h
  let K := (2 / ρ) ^ 3 * C * (ρ / 2) ^ (-η)
  refine ⟨K, by unfold K; positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => ρ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually hc, ht.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n hn hn' hn₀
  have hfloor : ρ / 2 * n ≤ (⌊ρ * n⌋₊ : ℝ) := by
    linarith only [Nat.div_two_lt_floor hn']
  have hratio : (n : ℝ) ≤ 2 / ρ * (⌊ρ * n⌋₊ : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith only [hfloor]
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hfloor (neg_nonpos.mpr hη.le)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
  calc
    _ ≤ (2 / ρ * (⌊ρ * n⌋₊ : ℝ)) ^ 3 * prediction X ⌊ρ * n⌋₊ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hratio 3)
        (prediction_nonneg _ _)
    _ ≤ (2 / ρ) ^ 3 * (C * ((ρ / 2) ^ (-η) * (n : ℝ) ^ (-η))) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hn.trans (mul_le_mul_of_nonneg_left hpow hC.le)) (by positivity)
    _ = _ := by unfold K; ring

private theorem common_decay {a δ η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      stretchedError a δ n ≤ stretchedError (min a η) (min δ 1) n ∧
      (n : ℝ) ^ (-η) ≤ stretchedError (min a η) (min δ 1) n := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hn hn'
  have hn₁ : 1 ≤ Real.log (n : ℝ) := hn
  have hm : 0 < min a η := by positivity
  constructor
  · refine (stretchedError_antitone (min_le_left a η) hn').trans ?_
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (min_le_left δ 1)) hm.le))
  · have he : (n : ℝ) ^ (-η) = stretchedError η 1 n := by
      rw [Real.rpow_def_of_pos (by positivity), stretchedError, Real.rpow_one]
      ring_nf
    refine he.trans_le ((stretchedError_antitone (min_le_right a η) hn').trans ?_)
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn₁ (min_le_right δ 1)) hm.le))

private theorem replace_probe {X U Q : Observable} {c l : ℝ}
    (hQ : Measurable Q) (hU : IsBoundedObservable U) (hX : IsBoundedObservable X)
    (hc : c ≠ 0) (n r : ℕ) :
    prediction (Q + ((n : ℝ) ^ 3 / (c * l)) • X) r ≤
      prediction (Q + ((n : ℝ) ^ 3 / l) • U) r +
        |c * l|⁻¹ * ((n : ℝ) ^ 3 * prediction (X - c • U) r) := by
  have he : Q + ((n : ℝ) ^ 3 / (c * l)) • X =
      (Q + ((n : ℝ) ^ 3 / l) • U) + ((n : ℝ) ^ 3 / (c * l)) • (X - c • U) := by
    rw [smul_sub, smul_smul, show (n : ℝ) ^ 3 / (c * l) * c = (n : ℝ) ^ 3 / l by
      rw [div_mul_eq_div_div, div_right_comm, div_mul_cancel₀ _ hc]]
    abel
  rw [he]
  refine (prediction_add_le_of_measurable (hQ.add (hU.1.const_smul _))
    ((hX.sub (hU.smul c)).smul _) r).trans_eq ?_
  rw [prediction_smul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3),
    div_eq_mul_inv]
  ring

/-- Every fixed admissible probe with nonzero physical coefficient can
replace the reference. The decay exponents are common to all such probes
and all positive macroscopic separations. -/
theorem Response.Rate.fixed {l : ℝ} (h : Response.Rate Δ B z D p Y l)
    (hcal : Calibrated ν Δ B z D) (hY : ∀ᶠ n in atTop, Measurable (Y n)) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧
      ∀ X, Admissible p X → D.coefficient p X * l ≠ 0 →
        ∀ ρ : ℝ, 0 < ρ → ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop,
          prediction (Y n + ((n : ℝ) ^ 3 / (D.coefficient p X * l)) • X)
            ⌊ρ * n⌋₊ ≤ E * stretchedError a δ n := by
  obtain ⟨a, δ, ha, hδ, _, href⟩ := h
  obtain ⟨η, hη, H⟩ := hcal
  refine ⟨min a η, min δ 1, by positivity, by positivity, ?_⟩
  intro X hX hz ρ hρ
  let U := template Δ B z (D.base p) (polarization p)
  let c := D.coefficient p X
  have hc : c ≠ 0 := left_ne_zero_of_mul hz
  obtain ⟨_, _, _, _, _, _, _, hsave⟩ := H p
  obtain ⟨A, hA, hlocal⟩ := (hsave X hX c).mp rfl
  obtain ⟨K, hK, hk⟩ := floor_power (X := X - c • U) hη hρ
    ⟨A, hA, hlocal.mono fun _ hn => (le_add_of_nonneg_right (abs_nonneg _)).trans hn⟩
  obtain ⟨F, hF, hf⟩ := href ρ hρ
  have hp : 0 < |c * l| := abs_pos.mpr hz
  refine ⟨F + |c * l|⁻¹ * K, by positivity, ?_⟩
  filter_upwards [hY, hf, hk, common_decay ha hη (δ := δ)] with n hn hr hu hd
  apply (replace_probe hn (template_bounded ..) (.of_admissible hX) hc _ _).trans
  rw [add_mul, mul_assoc |c * l|⁻¹]
  exact add_le_add (hr.trans (mul_le_mul_of_nonneg_left hd.1 hF.le))
    (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hd.2 hK.le))
      (inv_nonneg.mpr hp.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
