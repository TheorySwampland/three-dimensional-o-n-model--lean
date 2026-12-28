module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spectrum
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Choose

/-! Pointwise positive dipole overlaps suffice once lower spectral
states are known to persist. The coefficient product is then lower
semicontinuous, so its minimum on the compact cluster set is positive.
The two individual overlaps can vary independently with the law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical.Interaction Filter
open scoped Topology

/-- Each overlap is positive and bounded by the common norm estimate
for the two dipoles. No uniform positive lower bound is specified. -/
def Overlap (P : FieldLaw 2) (G : ℝ → ℝ) (E : FieldLaw 2 → ℝ)
    (H A : Dipole) (α : ℝ) : Prop :=
  ∃ D > (0 : ℝ), ∀ Y ∈ cluster P G, ∃ x y, 0 < x ∧ x ≤ D ∧ 0 < y ∧ y ≤ D ∧
    ∀ Δ : ℝ, Scales Y Δ → Radial Y H A Δ (E Y) α x y D

private theorem product_lower {K : Set (FieldLaw 2)} {E p : FieldLaw 2 → ℝ}
    {F : ℕ → FieldLaw 2 → ℝ} {D α : ℝ} (hα : 0 < α)
    (he : LowerSemicontinuousOn E K) (hp : ∀ Y ∈ K, 0 < p Y) (hf : ∀ k, ContinuousOn (F k) K)
    (hr : ∀ k : ℕ, ∀ Y ∈ K,
      |((2:ℝ)^k)^(E Y) * F k Y - p Y| ≤ ((2:ℝ)^k)^(-(4*α))*D) :
    LowerSemicontinuousOn p K := by
  intro Y hY b hb
  have hε := half_pos (sub_pos.mpr (max_lt (hp Y hY) hb))
  let ε := (p Y - max 0 b)/2
  have ht := ((tendsto_rpow_neg_atTop (show 0 < 4*α by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).mul_const D
  rw [zero_mul] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hε).exists
  have ha : max 0 b + ε < ((2:ℝ)^k)^(E Y) * F k Y := by
    unfold ε
    linarith only [(abs_lt.mp ((hr k _ hY).trans_lt hk)).1]
  have hc : Continuous (fun a : ℝ => ((2:ℝ)^k)^a * F k Y) :=
    (Real.continuous_const_rpow (by positivity)).mul continuous_const
  have hu : ∀ᶠ a in 𝓝[<] (E Y), max 0 b + ε < ((2:ℝ)^k)^a * F k Y :=
    (hc.continuousWithinAt.tendsto).eventually_const_lt ha
  obtain ⟨a, ha', hla⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hu).exists
  filter_upwards [self_mem_nhdsWithin, he Y hY a ha',
    ((hf k Y hY).tendsto.const_mul _).eventually_const_lt hla] with Z hZ hz hZ'
  have hpos : 0 < F k Z := pos_of_mul_pos_right
    ((add_pos_of_nonneg_of_pos (le_max_left _ _) hε).trans hZ') (by positivity)
  have hm := hZ'.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hz.le) hpos.le)
  have hn := (abs_lt.mp ((hr k _ hZ).trans_lt hk)).2
  exact (le_max_right 0 b).trans_lt (by unfold ε at hm; linarith only [hm, hn])

variable {P : FieldLaw 2} {G : ℝ → ℝ} {E : FieldLaw 2 → ℝ} {H A : Dipole} {α η : ℝ}

/-- The loss-of-states obstruction is isolated in lower semicontinuity
of the energy. Neither its continuity nor a common positive lower
coupling needs to be supplied. -/
theorem Overlap.spectrum (h : Overlap P G E H A α) (hα : 0 < α)
    (ho : Reheat.Orbit P G η) (hs : ∀ Y ∈ cluster P G, ∃ Δ : ℝ, Scales Y Δ)
    (he : LowerSemicontinuousOn E (cluster P G)) : Spectrum P G E H A α := by
  obtain ⟨D, hD, hh⟩ := h
  choose! x y hxy using hh
  let F (k : ℕ) (Y : FieldLaw 2) := covariance Y (Reheat.profile Y) H A 1 (2^k)
  have hx := ho.extracts hs
  have hf (k : ℕ) : ContinuousOn (F k) (cluster P G) :=
    ho.continuousOn_covariance hx H A zero_lt_one (by positivity)
  have hp (Y) (hY : Y ∈ cluster P G) : 0 < x Y * y Y :=
    mul_pos (hxy _ hY).1 (hxy _ hY).2.2.1
  have hprod : LowerSemicontinuousOn (fun Y => x Y * y Y) (cluster P G) := by
    refine product_lower (D := D) hα he hp hf fun k Y hY => ?_
    obtain ⟨Δ, hΔ⟩ := hs Y hY
    have heq : F k Y = covariance Y (fun t => t^(-2*Δ)) H A 1 (2^k) := by
      unfold F covariance
      rw [ho.power hY hΔ _ zero_lt_one, ho.power hY hΔ _ (show (0 : ℝ) < 2^k by positivity)]
    rw [heq]
    exact ((hxy _ hY).2.2.2.2 Δ hΔ).error k
  obtain ⟨Y, hY, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hx.trajectory.nonempty hx.isCompact hprod
  refine ⟨x Y * y Y / D, div_pos (hp Y hY) hD, D, fun Z hZ Δ hΔ => ?_⟩
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hr⟩ := hxy Z hZ
  refine ⟨x Z, y Z, (div_le_iff₀ hD).mpr ?_, (div_le_iff₀ hD).mpr ?_, hr Δ hΔ⟩
  · exact (hmin hZ).trans (mul_le_mul_of_nonneg_left hy₁ hx₀.le)
  · rw [mul_comm (y Z)]
    exact (hmin hZ).trans (mul_le_mul_of_nonneg_right hx₁ hy₀.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
