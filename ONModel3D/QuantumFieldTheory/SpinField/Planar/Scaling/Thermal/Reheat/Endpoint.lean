module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Choice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial

/-! Passing from scale invariance at one zoom endpoint to its
two-point power and dimension interval. Different endpoints may
have different exponents. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Stress (position)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

open Infrared (zoom cluster Extracts)
open Collision (pair)
open Critical.Interaction (Scales)
open Critical.Rotation (probes probes_bump)

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {s : ℕ → ℝ} {η Δ t : ℝ}

/-- At an endpoint the common finite-radius approximation passes to
every shrinking family of probability windows. -/
theorem Tests.pair_limit (h : Tests P G) (hs : ∀ᶠ i in atTop, 0 < s i)
    (hl : HasFieldLimit atTop (fun i => zoom P G (s i)) Q) (ht : 0 < t)
    {r : ℕ → ℝ} {f : ℕ → Fin 2 → RealTest}
    (hr : Tendsto r atTop (𝓝 0)) (hf : ∀ j i, IsUnitBumpAt (f j i) (![0, Pi.single 0 t] i) (r j)) :
    Tendsto (fun j => pair Q (f j 0) (f j 1)) atTop (𝓝 (profile Q t)) := by
  have hg := (h.ratio_limit hs hl ht).div_const 2
  have hw : Tendsto (fun j => RealWord Q (fun _ => 0) (f j)) atTop (𝓝 (profile Q t / 2)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hb⟩ := h _ ht _ (half_pos hε)
    filter_upwards [hr.eventually_le_const hδ] with j hj
    have hm : Tendsto (fun i => RealWord (zoom P G (s i)) (fun _ => 0) (f j))
        atTop (𝓝 (RealWord Q (fun _ => 0) (f j))) :=
      (hl.2 2 (fun i => componentTest 0 (f j i))).2.2
    rw [dist_comm]
    refine lt_of_le_of_lt (le_of_tendsto (hg.dist hm) ?_) (half_lt_self hε)
    exact hs.mono fun i hi => hb _ hi _ fun k => (hf j k).mono hj
  simpa only [RealWord, mixedMoment, Fin.prod_univ_two, pair, windowPair,
    mul_div_cancel₀ (profile Q t) two_ne_zero] using! hw.const_mul 2

/-- The exponent at this endpoint can be used only after taking its
own fixed-scale limit. -/
theorem Tests.profile_scale (h : Tests P G) (hs : ∀ᶠ i in atTop, 0 < s i)
    (hl : HasFieldLimit atTop (fun i => zoom P G (s i)) Q) (h₁ : profile Q 1 = 1)
    (hQ : Scales Q Δ) (ht : 0 < t) : profile Q t = t ^ (-2 * Δ) := by
  let a : Spacing := ⟨t, ht⟩
  let x : Config 2 2 := ![0, Pi.single 0 t]
  let y : Config 2 2 := ![0, Pi.single 0 1]
  have hxy (i : Fin 2) : a.val • y i = x i := by
    fin_cases i
    · exact smul_zero _
    · change t • (Pi.single 0 1 : Point 2) = Pi.single 0 t
      funext j
      by_cases hj : j = 0 <;> simp [hj]
  let f (j : ℕ) := probes x j
  let g (j : ℕ) := Collision.Radial.density a ∘ f j
  have hr : Tendsto (fun j => a.val⁻¹ * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul a.val⁻¹
  have hg (j : ℕ) (i : Fin 2) : IsUnitBumpAt (g j i) (y i) (a.val⁻¹ * Rotation.radius j) :=
    Collision.Radial.density_bump a ((hxy i).symm ▸ probes_bump x j i)
  have hu := h.pair_limit hs hl zero_lt_one hr (f := g) hg
  have hv := (h.pair_limit hs hl ht Rotation.radius_tendsto (f := f)
    (probes_bump x)).const_mul (t ^ (2 * Δ))
  have he : profile Q 1 = t ^ (2 * Δ) * profile Q t :=
    tendsto_nhds_unique_of_eventuallyEq hu hv
      (Eventually.of_forall fun j => Collision.Radial.pair_density hQ a (f j 0) (f j 1))
  rw [h₁] at he
  rw [neg_mul, Real.rpow_neg ht.le, ← one_div, eq_div_iff (Real.rpow_pos_of_pos ht _).ne',
    mul_comm, ← he]

theorem Strict.dimension (h : Strict G η) (hG : ∀ t : ℝ, 0 < t → G t = t ^ (-2 * Δ)) :
    1 / 2 < Δ ∧ Δ < 3 / 4 := by
  obtain ⟨d, D, hd, _, hb⟩ := h.ratio
  let R (j : ℕ) := (2 : ℝ) ^ j
  have ht : Tendsto R atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have he (j : ℕ) : d * R j ^ (1 + η) ≤ R j ^ (2 * Δ) ∧
      R j ^ (2 * Δ) ≤ D * R j ^ (3 / 2 - η) := by
    have hR : 1 ≤ R j := one_le_pow₀ one_le_two
    have hp := zero_lt_one.trans_le hR
    have h' := hb _ _ zero_lt_one hR
    rw [hG 1 zero_lt_one, hG _ hp, Real.one_rpow, div_one, one_div, neg_mul,
      Real.rpow_neg hp.le, inv_inv] at h'
    exact h'
  have hlo : 1 + η ≤ 2 * Δ := by
    by_contra! hlt
    exact incompatible_powers (cov := fun j => R j ^ (2 * Δ)) (C := 1) ht hlt hd
      (Eventually.of_forall fun j => ⟨(he j).1, (one_mul _).ge⟩).frequently
  have hup : 2 * Δ ≤ 3 / 2 - η := by
    by_contra! hlt
    exact incompatible_powers (cov := fun j => R j ^ (2 * Δ)) (C := D) ht hlt zero_lt_one
      (Eventually.of_forall fun j => ⟨(one_mul _).le, (he j).2⟩).frequently
  constructor <;> linarith only [h.gap, hlo, hup]

/-- Attach the two-point exponent of each individual infrared cluster
law to the common subsequence of its mixed moments. -/
theorem Orbit.extracts (h : Orbit P G η)
    (hf : ∀ Q ∈ cluster P G, ∃ Δ : ℝ, Scales Q Δ) : Extracts P G := by
  intro R hR
  obtain ⟨k, Q, hk, hl, _, h₁, _, hr⟩ := h.extract (hR.eventually_gt_atTop 0)
  have ht := hR.comp hk.tendsto_atTop
  obtain ⟨Δ, hQ⟩ := hf Q ⟨R ∘ k, ht, hl.1⟩
  refine ⟨k, Q, Δ, hk, hl, hQ, fun t ht' => ?_⟩
  rw [← h.tests.profile_scale (ht.eventually_gt_atTop 0) hl h₁ hQ ht']
  exact hr _ ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
