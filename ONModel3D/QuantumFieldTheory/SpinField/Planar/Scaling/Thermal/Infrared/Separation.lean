module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Cut

/-! First take the outer-volume limit at a fixed temperature and mesh.
The following passage to a heated law is made at a fixed physical
radius. The pinning constant is independent of both limits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {G : ℝ → ℝ} {A H : Dipole} {R : Row} {s C D : ℝ}

theorem Row.separated (hβ : 0 ≤ R.β) (hs : 1 ≤ s) (hG : 0 < G s) (hA : A.Admissible)
    (hd : A.Distant) (hC : 0 < C) (hc : Pinning R.β (R.radius s) C)
    (hm : second R.field (resize A.1 s) + second R.field (resize A.2 s) ≤ D * G s) :
    R.Separated G A s (max C (C*C*D)) := by
  intro F hF
  have hx : DependsOn F (box (R.radius s) : Set Site) :=
    hF.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hn := R.radius_pos hs
  have hp := zero_lt_one.trans_le hs
  have hi : 0 ≤ ∫ σ, |F σ| ∂(R.cube s).toMeasure := integral_nonneg fun _ => abs_nonneg _
  constructor
  · have hk := R.radius_mono (le_mul_of_one_le_left hp.le one_le_two)
    exact (hc.cubes hβ hC hn hk hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hi)
  let U : Observable :=
    ⟨fun σ => |F σ| * |R.test G A s σ|, F.continuous.abs.mul (R.test G A s).continuous.abs⟩
  have hlim := ((ProbabilityMeasure.continuous_integral_continuousMap U).tendsto _).comp
    (XY.tendsto_freeLaw hβ eventually_subset_box)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (8 * R.radius s), Row.outer_free hβ hA hd hp hG hm]
    with k hk hu
  refine (hc.product hβ hC hn hk hx hu.1).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.2 hi)
    (mul_self_nonneg C)).trans ?_
  rw [← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hi

theorem Row.Separated.mono (h : R.Separated G A s C) (hle : C ≤ D) :
    R.Separated G A s D := by
  intro F hF
  have h' := h F hF
  have hi : 0 ≤ ∫ σ, |F σ| ∂(R.cube s).toMeasure := integral_nonneg fun _ => abs_nonneg _
  exact ⟨h'.1.trans (mul_le_mul_of_nonneg_right hle hi),
    h'.2.trans (mul_le_mul_of_nonneg_right hle hi)⟩

variable {P : FieldLaw 2} {η : ℝ} {L : ℕ → Row}

/-- A uniform bound on the two partition ratios and the moment
estimate on the zoom orbit give the separated comparison at any
fixed radius, eventually on the original mesh sequence. -/
theorem separated_of_pinning (h : Reheat.Orbit P G η)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (hβ : ∀ᶠ i in atTop, 0 ≤ (L i).β) (hA : A.Admissible) (hd : A.Distant)
    (hC : 0 < C)
    (hp : ∀ s : ℝ, 1 ≤ s → ∀ᶠ i in atTop, Pinning (L i).β ((L i).radius s) C) :
    ∃ D : ℝ, ∀ s : ℝ, 1 ≤ s → ∀ᶠ i in atTop, (L i).Separated G A s D := by
  obtain ⟨_, U, hu⟩ := h.bound
  let b (f : RealTest) :=
    2 * (U * (2 * (4 * Real.exp 1) * (envelopeConstant * testSize f) ^ 2))
  let D := b A.1 + b A.2 + 1
  refine ⟨max C (C*C*D), fun s hs => ?_⟩
  have hs₀ := zero_lt_one.trans_le hs
  have hg := h.strict.positive s hs₀
  have hf (f : RealTest) : second P (resize f s) ≤ b f * G s := by
    rw [← div_le_iff₀ hg, ← second_zoom P hs₀ hg]
    exact second_upper (hu _ hs₀).2 f
  have hh := add_le_add (hf A.1) (hf A.2)
  rw [← add_mul] at hh
  have ht := ((tendsto_second hl _).add (tendsto_second hl _)).eventually_le_const
    (hh.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) hg))
  filter_upwards [hβ, hp s hs, ht] with i hi hi' hi''
  exact Row.separated hi hs hg hA hd hC hi' hi''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
