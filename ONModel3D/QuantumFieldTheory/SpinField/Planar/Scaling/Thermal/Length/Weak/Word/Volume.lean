module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Pin

/-! Keep the pin strength fixed while enlarging the free graph. Edge monotonicity and weak convergence give an infinite-volume upper bound for the hard identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory Filter StatisticalMechanics PhaseDiagram NonGaussian Bridge.Arm
open Ring.Lattice.Certificate renaming phase → spinPhase
open Ring.Lattice.Certificate (continuous_phase)
open Ring.Patch (inclusion field)
open Exterior (mass mass_pos pin pin_in continuous_pin edges)
open scoped Topology

namespace Word

variable {Λ Ω : Finset Site} {p : XY.Charge ↥Λ} {β t : ℝ}

theorem ratio_mono (hβ : 0 ≤ β) (hΛ : Λ ⊆ Ω) (S : Finset ↥Λ) (hp : Neutral p)
    (ht : 0 ≤ t) :
    ratio (Bridge.freeGraph hβ Λ) S p t ≤
      ratio (Bridge.freeGraph hβ Ω) (S.map (inclusion hΛ)) (relabel (inclusion hΛ) p) t := by
  rw [ratio_eq _ _ hp ht,ratio_eq _ _ (hp.reindex _) ht]
  let ι := inclusion hΛ
  let κ := inclusion (XY.Current.internal_mono hΛ)
  refine edges _ _ (Option.map ι) (κ.sumMap ι) ?_ ?_ ?_ _ _ (fun _ => rfl)
  · rintro (e|j) <;> rfl
  · rintro (e|j) <;> rfl
  · rintro (e|j)
    · exact le_rfl
    · change field S t j ≤ field (S.map ι) t (ι j)
      by_cases h : j ∈ S
      · rw [Ring.Patch.field,Ring.Patch.field,ite_eq_left h,
          ite_eq_left (Finset.mem_map_of_mem ι h)]
      rw [Ring.Patch.field,ite_eq_right h]
      exact ite_nonneg ht le_rfl

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site)
    (r : XY.Charge Site) (t : ℝ) :=
  (∫ σ, test r (spinPhase σ) * pin A t σ ∂ν.toMeasure) / mass ν A t

theorem finite_reading (hβ : 0 ≤ β) (S : Finset ↥Λ) (p : XY.Charge ↥Λ) (t : ℝ) :
    reading (XY.freeLaw β Λ) (S.image Subtype.val) (relabel Subtype.val p) t =
      ratio (Bridge.freeGraph hβ Λ) S p t := by
  have hm := continuous_pin (S.image Subtype.val) t
  have hc : Continuous (fun σ => test (relabel Subtype.val p) (spinPhase σ) *
      pin (S.image Subtype.val) t σ) :=
    ((continuous_test _).comp continuous_phase).fun_mul hm
  have hp := (XY.partition_pos (Bridge.freeGraph hβ Λ).charge (fun _ => β) 1).ne'
  have he (z : ↥Λ → Circle) :
      test (relabel Subtype.val p) (spinPhase (Ring.Endpoint.spin Λ z)) = test p z := by
    have he' : spinPhase (Ring.Endpoint.spin Λ z) ∘ (Subtype.val : ↥Λ → Site) = z :=
      funext fun x => Ring.Star.phase_in z x.property
    rw [test,relabel_apply,he']
    rfl
  rw [reading,mass,Ring.Star.free_average hβ Λ hc,Ring.Star.free_average hβ Λ hm,
    XY.angleAverage,XY.angleAverage,div_div_div_cancel_right₀ hp,ratio]
  simp only [Function.comp_def,pin_in,tilt_eq,he]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact (mul_assoc _ _ _).trans (congrArg (_ * ·) (mul_comm _ _))
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact mul_comm ..

theorem limit_reading (hβ : 0 ≤ β) (A : Finset Site) (r : XY.Charge Site) (t : ℝ) :
    Tendsto (fun Ω => reading (XY.freeLaw β Ω) A r t) atTop
      (𝓝 (reading (XY.freeState β) A r t)) := by
  have ht := XY.tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S)
  have hm := continuous_pin A t
  have hc := ((continuous_test r).comp continuous_phase).fun_mul hm
  exact (((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hc⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht).div
    (((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hm⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht) (mass_pos _ _ _).ne'

theorem ratio_le (hβ : 0 ≤ β) (S : Finset ↥Λ) (hp : Neutral p) (ht : 0 ≤ t) :
    ratio (Bridge.freeGraph hβ Λ) S p t ≤
      reading (XY.freeState β) (S.image Subtype.val) (relabel Subtype.val p) t := by
  refine ge_of_tendsto (limit_reading hβ _ _ t) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω hΩ
  refine (ratio_mono hβ hΩ S hp ht).trans_eq ?_
  have he : (S.map (inclusion hΩ)).image Subtype.val = S.image Subtype.val := by
    rw [Finset.map_eq_image,Finset.image_image]
    rfl
  rw [← finite_reading,he]
  rfl

theorem hard_le (hβ : 0 ≤ β) (S : Finset ↥Λ) (hp : Neutral p) {D : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t →
      reading (XY.freeState β) (S.image Subtype.val) (relabel Subtype.val p) t ≤ D) :
    hard (Bridge.freeGraph hβ Λ) S p ≤ D :=
  le_of_tendsto (limit _ _ hp)
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (ratio_le hβ S hp ht).trans (h t ht))

end Word
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
