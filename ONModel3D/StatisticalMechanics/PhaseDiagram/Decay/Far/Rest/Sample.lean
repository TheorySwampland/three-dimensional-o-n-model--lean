module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Clear

/-! The sampled inner windows: their total weight, their defects against a nonnegative outer
window, and their response to an outer window with response near one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window windowed two unit)
open Ratio (defect defectForm defectForm_apply defect_comm two_sum)
open Ratio.Far (seed)
open Ratio.Trace (slide)
open Chain (sample sample_apply)
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {φ : Space → ℝ} {L : ℕ}

/-- The total weight of a sampled window. -/
theorem sample_total (hφ : Continuous φ) (hs : tsupport φ ⊆ Metric.ball 0 L) {H : ℝ}
    (hH : ∀ x, |φ x| ≤ H) :
    Tendsto (fun R : ℕ => ∑ x ∈ box (L * R), sample R L φ x) atTop (𝓝 (∫ x, φ x)) := by
  have hz (x : Space) (hx : (L:ℝ) ≤ ‖x‖) : φ x = 0 := by
    by_contra h0
    exact absurd (mem_ball_zero_iff.mp (hs (subset_closure h0))) (not_lt.mpr hx)
  have h1 := Tensor.tendsto_corner (F := fun _ x => φ x) (hφ.comp continuous_snd)
    (fun _ x => hH x) (fun _ x hx => hz x hx) 0
  have h2 : Tendsto (fun R : ℕ => ((R, 0) : ℕ × Space)) atTop (atTop ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine (h1.comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have h3 := Tensor.sum_eq_integral hR (f := fun z => φ (point R z)) (B := box (L * R)) fun z hz' => by
    by_contra h0
    refine hz' ?_
    have h4 : ‖point R z‖ < L := mem_ball_zero_iff.mp (hs (subset_closure h0))
    rw [Radial.mem_box_iff]
    refine Finset.sup_le fun k _ => ?_
    have h5 := (PiLp.norm_apply_le (point R z) k).trans h4.le
    rw [Tensor.point, Real.norm_eq_abs, abs_div, abs_of_pos hR', div_le_iff₀ hR'] at h5
    have h6 : (((z k).natAbs : ℕ) : ℝ) ≤ ((L * R : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs]; push_cast; exact h5
    exact_mod_cast h6
  rw [Function.comp_apply, sum_congr rfl fun x hx => (sample_apply R L φ x).trans (ite_eq_left hx),
    ← sum_div, h3]
  field_simp

/-- The defect of a signed bounded window against a nonnegative outer window. -/
theorem defect_signed (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {w f : Window} (hw : 0 ≤ w)
    {r A L : ℕ} (hA : L + r ≤ A) (hs : f.support ⊆ box L) {H K : ℝ} (hK : 0 ≤ K)
    (hfH : ∀ x, |f x| ≤ H) (hq : ∀ y ∈ box A, defect i j ν (slide y (seed r)) w w ≤ K) :
    defect i j ν f w w ≤ 4 * (H * (2 * A + 1) ^ 3) ^ 2 * K := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (hfH 0)
  set f₁ : Window := f.mapRange (fun a => max a 0) (max_self 0)
  set f₂ : Window := f.mapRange (fun a => max (-a) 0) (by simp)
  have hf : f = f₁ - f₂ := by
    ext x
    rw [Finsupp.sub_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply]
    rcases le_total 0 (f x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have b1 := defect_bounded h hij hw (f := f₁) (fun x => le_max_right _ _) hA
    (Finsupp.support_mapRange.trans hs) hH hK
    (fun x => max_le ((le_abs_self _).trans (hfH x)) hH) hq
  have b2 := defect_bounded h hij hw (f := f₂) (fun x => le_max_right _ _) hA
    (Finsupp.support_mapRange.trans hs) hH hK
    (fun x => max_le ((neg_le_abs _).trans (hfH x)) hH) hq
  have hp := positive h hij w (f₁ + f₂) hw
  have he : defectForm i j ν w (f₁ - f₂) (f₁ - f₂) + defectForm i j ν w (f₁ + f₂) (f₁ + f₂) =
      2 * defectForm i j ν w f₁ f₁ + 2 * defectForm i j ν w f₂ f₂ := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    ring
  simp only [defectForm_apply] at he
  rw [defect_swap] at b1 b2 ⊢
  rw [hf]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
