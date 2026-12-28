module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! The initial wall bound follows from the second moments on the actual
orbit. There is no additional uniform integrability hypothesis on the
inner probes or on their conditional means. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Collision Filter Infrared

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q : ℝ}
  {u : ℕ → ℕ} {Q P : FieldLaw 2} {G : ℝ → ℝ} {η : ℝ} {H : Dipole}

theorem Reheat.Orbit.initial (h : Reheat.Orbit P G η) (hH : H.Admissible) (hi : H.Inside)
    {L : ℕ → Row} (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (hβ : ∀ᶠ i in atTop, 0 ≤ (L i).β) :
    ∃ D : ℝ, 1 ≤ D ∧ Initial L G H D := by
  obtain ⟨_, D, hbound⟩ := h.bound
  let b (f : RealTest) :=
    2 * (D * (2 * (4 * Real.exp 1) * (envelopeConstant * testSize f) ^ 2))
  let c (γ : Cubic) := b (H.rotate γ).1 + b (H.rotate γ).2
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  let M := max 1 B + 1
  have hM := (le_max_left (1:ℝ) B).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨2*M, by linarith only [show 1 ≤ M from hM], fun r hr s hs => ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  have hg := h.strict.positive r hr₀
  have hu (γ : Cubic) : ∀ᶠ i in atTop,
      second (L i).field (resize (H.rotate γ).1 r) +
        second (L i).field (resize (H.rotate γ).2 r) ≤ M * G r := by
    have hf (f : RealTest) : second P (resize f r) ≤ b f * G r := by
      rw [← div_le_iff₀ hg, ← second_zoom P hr₀ hg]
      exact second_upper (hbound _ hr₀).2 f
    have hm : c γ < M := ((hB (Set.mem_range_self γ)).trans (le_max_right ..)).trans_lt
      (lt_add_one _)
    have hk := add_le_add (hf (H.rotate γ).1) (hf (H.rotate γ).2)
    rw [← add_mul] at hk
    exact ((tendsto_second hl _).add (tendsto_second hl _)).eventually_le_const
      (hk.trans_lt (mul_lt_mul_of_pos_right hm hg))
  filter_upwards [hβ, eventually_all.mpr hu] with i hiβ hu'
  exact Row.probe_bound hiβ hH hi hr hs hg hu'

/-- One uniform first moment constant for the original heated rows,
regardless of the two fixed physical radii. -/
theorem HeatedLimit.initial (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S)
    (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hH : H.Admissible) (hi : H.Inside) (ho : Reheat.Orbit P G η) :
    ∃ D : ℝ, 1 ≤ D ∧ Initial (h.lattice hS) G H D := by
  refine ho.initial hH hi h.heated ?_
  filter_upwards [h.strict.tendsto_atTop.eventually
    (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq)] with i hiβ
  exact hiβ.1.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
