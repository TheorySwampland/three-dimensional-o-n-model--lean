module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Events
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing one-sided absolute continuity through a common realization.
The ambient norm is taken under the sum of the two sampling laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open MeasureTheory Filter Set Transport
open scoped Topology

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    {ρ τ : Measure Ξ} [IsFiniteMeasure ρ] [IsFiniteMeasure τ]

private theorem threshold (h : ρ ≤ τ)
    {g : Ξ → ℝ} {s : Set Ξ} (hg : MemLp g 2 τ) (hs : MeasurableSet s)
    (hm : Measurable g) :
    |ρ.real {ξ | 1/2 ≤ g ξ} - ρ.real s| ≤
      4 * ∫ ξ, (g ξ - s.indicator (fun _ => (1:ℝ)) ξ)^2 ∂τ := by
  let t := {ξ | 1/2 ≤ g ξ}
  let X := s.indicator (fun _ => (1:ℝ))
  let Y := t.indicator (fun _ => (1:ℝ))
  have ht : MeasurableSet t := measurableSet_le measurable_const hm
  have hxi : MemLp X 2 τ := (memLp_const (1:ℝ)).indicator hs.nullMeasurableSet
  have hX : Integrable X ρ := (integrable_const (1:ℝ)).indicator hs
  have hY : Integrable Y ρ := (integrable_const (1:ℝ)).indicator ht
  have he : (∫ ξ, Y ξ - X ξ ∂ρ) = ρ.real t - ρ.real s := by
    rw [integral_sub hY hX]
    simp [X,Y,integral_indicator hs,integral_indicator ht]
  change |ρ.real t - ρ.real s| ≤ 4 * ∫ ξ, (g ξ - X ξ)^2 ∂τ
  rw [← he,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  have hi : Integrable (fun ξ => 4 * (g ξ - X ξ)^2) τ :=
    (hg.sub hxi).integrable_sq.const_mul 4
  refine (integral_mono (hY.sub hX).abs (hi.mono_measure h) ?_).trans
    (integral_mono_measure h (Eventually.of_forall fun ξ => mul_nonneg (by norm_num)
      (sq_nonneg _)) hi)

  intro ξ
  by_cases h₁ : ξ ∈ s <;> by_cases h₂ : 1/2 ≤ g ξ <;>
    norm_num [X,Y,t,h₁,h₂] <;> nlinarith [sq_nonneg (g ξ - 1/2)]

theorem pass_null {D : ℕ → MeasurableSpace Ξ} (hd : ∀ n, D n ≤ mΞ)
    {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ᶠ n in atTop, ∀ T > (0:ℝ), ∀ A : Set Ξ, MeasurableSet[D n] A →
      τ.real A ≤ T^2 * ρ.real A + C / T)
    {s : Set Ξ} (hs : MeasurableSet s) (hz : ρ s = 0)
    (hv : event (ρ+τ) hs ∈ attainable (embed (MeasurePreserving.id (ρ+τ)))
      (fun n => record (ρ+τ) (hd n))) :
    τ s = 0 := by
  obtain ⟨u,hu,ht⟩ := hv
  choose g hg he using fun n => mem_lpMeas_iff_aestronglyMeasurable.mp (hu n)
  have hu' : Tendsto u atTop (𝓝 (event (ρ+τ) hs)) := by
    have heq : embed (MeasurePreserving.id (ρ+τ)) (event (ρ+τ) hs) = event (ρ+τ) hs :=
      Lp.ext (Lp.coeFn_compMeasurePreserving _ (MeasurePreserving.id (ρ+τ)))
    rw [← heq]
    exact ht
  have hl := (Transport.tendsto_iff he
    (show ⇑(event (ρ+τ) hs) =ᵐ[ρ+τ] s.indicator (fun _ => (1:ℝ)) from
      indicatorConstLp_coeFn)).mp hu'
  let e n := 4 * ∫ ξ, (g n ξ - s.indicator (fun _ => (1:ℝ)) ξ)^2 ∂(ρ+τ)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.limit.const_mul (4:ℝ)
  have hu₀ : ρ.real s = 0 := by simp [measureReal_def,hz]

  have hb (T : ℝ) (hT : 0 < T) : τ.real s ≤ C / T := by
    have ht' : Tendsto (fun n => T^2 * e n + C/T + e n) atTop (𝓝 (C/T)) := by
      simpa only [mul_zero,zero_add,add_zero] using
        ((he0.const_mul (T^2)).add_const (C/T)).add he0
    refine ge_of_tendsto ht' ?_
    filter_upwards [h] with n hn
    let A := {ξ | 1/2 ≤ g n ξ}
    have hm : MeasurableSet[D n] A := measurableSet_le measurable_const (hg n).measurable
    have hg' := ((hg n).mono (hd n)).measurable
    have h₁ : |ρ.real A - ρ.real s| ≤ e n :=
      threshold (Measure.le_add_right le_rfl) (hl.varying n) hs hg'
    have h₂ : |τ.real A - τ.real s| ≤ e n :=
      threshold (Measure.le_add_left le_rfl) (hl.varying n) hs hg'
    rw [hu₀,sub_zero] at h₁
    have h₃ := (hn T hT A hm).trans
      (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₁) (sq_nonneg T)) le_rfl)
    linarith only [h₃,(abs_le.mp h₂).1]
  by_contra hne
  have hp : 0 < τ.real s := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hx : 0 < (C+1) / τ.real s := div_pos (by linarith only [hc]) hp
  have ht' := (le_div_iff₀ hx).mp (hb _ hx)
  rw [mul_div_cancel₀ _ hp.ne'] at ht'
  linarith only [ht']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
