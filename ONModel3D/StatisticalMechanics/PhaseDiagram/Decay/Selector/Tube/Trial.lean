module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Bound
import Mathlib.Tactic

/-! The energy of the trial function of a thin tube, plateau/tube.md, (6). The tube has the
width `δ` and the length `√δ`; the transverse cutoff ends at the radius `√δ / log (1 / δ)`,
and the energy is that of a line of charge up to a factor which tends to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {S : ℝ → ℝ} {κ δ l r η d : ℝ} {x y z : Space}

/-- The energy of the trial function at given radii. -/
theorem energy_le (h : IsStep S κ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) (hl : 0 < l)
    (hr : 3 * δ < r) (hrl : r ≤ l) (hη : 0 < η) (hηl : η ≤ l) (hdl : 10 * l ≤ d)
    (hy : d ≤ ‖y - z‖) : ∫ x, ‖fderiv ℝ (trial S δ l r η d z y) x‖ ^ 2 ≤
      ((1 + κ) * ((‖y - z‖ - 5 * l)⁻¹ * ((1 + κ) / (Real.log r - Real.log (3 * δ)))) ^ 2 *
        (2 * Real.pi * Real.log (r / (2 * δ))) +
          (1 + κ⁻¹) * (4 * (‖y - z‖ - 5 * l)⁻¹ / η + 4 / d ^ 2) ^ 2 * (2 * r) ^ 2) * (l + 4 * η) := by
  have hr0 : 0 < r := by linarith
  let c₁ := (1 + κ) * ((‖y - z‖ - 5 * l)⁻¹ * ((1 + κ) / (Real.log r - Real.log (3 * δ)))) ^ 2
  let c₂ := (1 + κ⁻¹) * (4 * (‖y - z‖ - 5 * l)⁻¹ / η + 4 / d ^ 2) ^ 2
  let F (p : ℝ × ℝ) : ℝ := c₁ * ring (2 * δ) r p + c₂ * block r p
  let I := Icc (z 2 - l / 2 - 2 * η) (z 2 + l / 2 + 2 * η)
  let G : ℝ → ℝ := I.indicator fun _ => 1
  have iR := integrable_ring (α := 2 * δ) (β := r) (by positivity) hr0.le
  have iF : Integrable F := (iR.const_mul c₁).add ((integrable_block r).const_mul c₂)
  have iG : Integrable G := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have iF' : Integrable fun p => F (p - (z 0, z 1)) := iF.comp_sub_right _
  have e1 : ∫ p, F p = c₁ * (2 * Real.pi * Real.log (r / (2 * δ))) + c₂ * (2 * r) ^ 2 := by
    have h1 : ∫ p, F p = (∫ p, c₁ * ring (2 * δ) r p) + ∫ p, c₂ * block r p :=
      integral_add (iR.const_mul c₁) ((integrable_block r).const_mul c₂)
    rw [h1, integral_const_mul, integral_const_mul, integral_ring (by positivity) (by linarith),
      integral_block hr0.le]
  have e2 : ∫ t, G t = l + 4 * η := by
    simp only [G, I]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  have h2 := integral_split iF' iG
  rw [integral_sub_right_eq_self F (z 0, z 1), e1, e2] at h2
  rw [← h2]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (integrable_split iF' iG)
    (ae_of_all _ fun x => ?_)
  exact gradient_le h hκ hκ1 hδ hl hr hrl hη hηl hdl hy x

/-- The trial function belongs to the class of the capacity bound. -/
theorem trial_admissible (h : IsStep S κ) (hδ : 0 < δ) (hl : 0 < l)
    (hr : 3 * δ < r) (hrl : r ≤ l) (hη : 0 < η) (hηl : η ≤ l) (hdl : 10 * l ≤ d)
    (hy : d ≤ ‖y - z‖) : ∃ O : Set Space, IsOpen O ∧
      {x : Space | |x 0 - z 0| ≤ δ / 2 ∧ |x 1 - z 1| ≤ δ / 2 ∧ |x 2 - z 2| ≤ l / 2} ⊆ O ∧
        ContDiff ℝ 2 (trial S δ l r η d z y) ∧ HasCompactSupport (trial S δ l r η d z y) ∧
          y ∉ closure O ∧ ∀ x ∈ O, trial S δ l r η d z y x = ‖x - y‖⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hd : 0 < d := by linarith
  have hΛ0 : 0 < Real.log r - Real.log (3 * δ) := sub_pos.mpr (Real.log_lt_log (by positivity) hr)
  have cw := (contDiff_width z).continuous
  have c2 : Continuous fun x : Space => x 2 := (proj 2).continuous
  let O : Set Space := {x | width z x < 8 * δ ^ 2 ∧ z 2 - l / 2 - η < x 2 ∧ x 2 < z 2 + l / 2 + η}
  let C : Set Space := {x | width z x ≤ 8 * δ ^ 2 ∧ z 2 - l / 2 - η ≤ x 2 ∧ x 2 ≤ z 2 + l / 2 + η}
  have hO : IsOpen O := (isOpen_lt cw continuous_const).inter
    ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const))
  have hC : IsClosed C := (isClosed_le cw continuous_const).inter
    ((isClosed_le continuous_const c2).inter (isClosed_le c2 continuous_const))
  have hOC : closure O ⊆ C := closure_minimal (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) hC
  have hin (x : Space) (hx : x ∈ C) : d / 2 ≤ ‖x - y‖ :=
    (near_tube (δ := δ) hl hηl hrl hr0 hdl hy (by nlinarith [hx.1])
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩).2.2
  refine ⟨O, hO, fun x hx => ⟨?_, ?_, ?_⟩, contDiff_trial h hδ hd, ?_, fun hyO => ?_, fun x hx => ?_⟩
  · have h1 := sq_le_sq' (neg_le_of_abs_le hx.1) (le_of_abs_le hx.1)
    have h2 := sq_le_sq' (neg_le_of_abs_le hx.2.1) (le_of_abs_le hx.2.1)
    have h3 : width z x = (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 := rfl
    nlinarith
  · linarith [neg_le_of_abs_le hx.2.2]
  · linarith [le_of_abs_le hx.2.2]
  · refine .of_support_subset_isCompact (isCompact_closedBall z (5 * l)) fun x hx => ?_
    rw [mem_closedBall_iff_norm]
    refine (near_tube (δ := δ) (y := y) hl hηl hrl hr0 hdl hy ?_ ?_).1
    · by_contra h1
      refine hx ?_
      rw [trial, across_out h hr0 hΛ0 (not_lt.mp h1), zero_mul, zero_mul]
    · by_contra h1
      refine hx ?_
      rw [trial, (along_out h hη h1).1, mul_zero, zero_mul]
  · have h1 := hin y (hOC hyO)
    rw [sub_self, norm_zero] at h1
    linarith
  · have h1 := hin x (hOC (subset_closure hx))
    rw [trial, across_in h hδ hΛ0 rfl hx.1.le, along_in h hη (by linarith [hx.2.1])
      (by linarith [hx.2.2]), one_mul, one_mul, (norm_source_le hd h1).1]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Trial
end
