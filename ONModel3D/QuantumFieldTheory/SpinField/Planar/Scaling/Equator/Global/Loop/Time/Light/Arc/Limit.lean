module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # Uniform convergence away from the ends of a semicircle -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter MeasureTheory Set Real
open scoped Topology

private theorem piece {g : ℝ → ℂ} {a b D : ℝ}
    (hab : a ≤ b) (hf : ∀ s ∈ Icc a b, ‖g s‖ ≤ D) :
    ‖∫ s in a..b, g s‖ ≤ D*(b-a) := by
  rw [intervalIntegral.integral_of_le hab]
  exact (norm_setIntegral_le_of_norm_le_const (C := D) measure_Ioc_lt_top
    (fun s hs => hf s (Ioc_subset_Icc_self hs))).trans_eq
    (by rw [Real.volume_real_Ioc_of_le hab])

theorem integrate {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℂ} {G : ℝ → ℂ} {C : ℝ}
    (hF : ∀ i, Continuous (F i)) (hG : ContinuousOn G (Icc 0 π)) (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in l, ∀ θ ∈ Icc 0 π, ‖F i θ‖ ≤ C)
    (hlim : ∀ a b : ℝ, 0 < a → b < π → a ≤ b → TendstoUniformlyOn F G l (Icc a b)) :
    Tendsto (fun i => ∫ θ in (0:ℝ)..π, F i θ) l (𝓝 (∫ θ in (0:ℝ)..π, G θ)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  let D := C+|M|+1
  have hD : 0 < D := by unfold D; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := min (π/3) (ε/(4*D))
  have hl : 0 < d := by unfold d; positivity
  have hd : d ≤ π/3 := min_le_left ..
  have hd' : d ≤ ε/(4*D) := min_le_right ..
  have hi : d ≤ π-d := by linarith only [hd,pi_pos]
  have hr : π-d < π := sub_lt_self _ hl
  have hh := hlim d (π-d) hl hr hi
  have hv : 0 < ε/(4*π) := by positivity
  filter_upwards [hbound,Metric.tendstoUniformlyOn_iff.mp hh _ hv] with i hi' hc
  let g := fun θ => F i θ - G θ
  have hg : ContinuousOn g (Icc 0 π) := (hF i).continuousOn.sub hG
  have hj (u v : ℝ) (hu : 0 ≤ u) (hv' : v ≤ π) (huv : u ≤ v) :
      IntervalIntegrable g volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      ((hg.integrableOn_compact isCompact_Icc).mono_set fun _ h => ⟨hu.trans h.1.le,h.2.trans hv'⟩)
  have hb (θ : ℝ) (hθ : θ ∈ Icc 0 π) : ‖g θ‖ ≤ D :=
    (norm_sub_le ..).trans ((add_le_add (hi' θ hθ) ((hM θ hθ).trans (le_abs_self _))).trans
      (le_add_of_nonneg_right zero_le_one))
  have hp : D*d ≤ ε/4 := by
    linarith only [(le_div_iff₀ (show 0 < 4*D by positivity)).mp hd']
  have h₁ : ‖∫ s in (0:ℝ)..d, g s‖ ≤ ε/4 := by
    refine (piece hl.le (D := D) (fun s hs => hb s ⟨hs.1,hs.2.trans (hi.trans hr.le)⟩)).trans ?_
    rwa [sub_zero]
  have h₂ : ‖∫ s in d..(π-d), g s‖ ≤ ε/4 := by
    refine (piece hi (D := ε/(4*π)) (fun s hs => ?_)).trans ?_
    · have he := hc s hs
      rw [dist_comm,dist_eq_norm] at he
      exact he.le
    refine (mul_le_mul_of_nonneg_left (show π-d-d ≤ π by linarith) hv.le).trans_eq ?_
    field_simp
  have h₃ : ‖∫ s in (π-d)..π, g s‖ ≤ ε/4 := by
    refine (piece hr.le (D := D) (fun s hs => hb s ⟨(hl.le.trans hi).trans hs.1,hs.2⟩)).trans ?_
    rwa [sub_sub_cancel]
  change dist (∫ θ in (0:ℝ)..π, F i θ) _ < ε
  have hG' : IntervalIntegrable G volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mpr
      ((hG.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  rw [dist_eq_norm,← intervalIntegral.integral_sub ((hF i).intervalIntegrable ..) hG']
  change ‖∫ θ in (0:ℝ)..π, g θ‖ < ε
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hj 0 d le_rfl (hi.trans hr.le) hl.le) (hj d π hl.le le_rfl (hi.trans hr.le)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hj d (π-d) hl.le hr.le hi) (hj (π-d) π (hl.le.trans hi) le_rfl hr.le)]
  refine (norm_add_le ..).trans_lt ?_
  refine (add_le_add h₁ ((norm_add_le ..).trans (add_le_add h₂ h₃))).trans_lt ?_
  linarith only [hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
